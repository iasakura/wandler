package wandler

import (
	"fmt"
	"runtime"
	"strings"
	"testing"
	"time"
)

const post = "POST /a HTTP/1.1\r\nHost: x\r\nContent-Length: 3\r\n\r\nabc"
const get = "GET /b HTTP/1.1\r\nHost: x\r\n\r\n"
const chunkedHead = "POST /c HTTP/1.1\r\nHost: x\r\nTransfer-Encoding: chunked\r\n\r\n"
const chunks = chunkedHead + "3\r\nabc\r\n0A\r\n0123456789\r\n00\r\n\r\n"

// A reader gives the same requests wherever the stream is cut.
func TestReaderPieces(t *testing.T) {
	const stream = post + get + chunks + post + chunks + get
	read := func(size int) string {
		in := newReader(Config{}.withDefaults())
		var got strings.Builder
		for i := 0; i < len(stream); i += size {
			in.add(stream[i:min(i+size, len(stream))])
			for {
				verdict, r := in.next()
				if verdict == refused {
					t.Fatalf("pieces of %d bytes: refused", size)
				}
				if verdict == needMore {
					break
				}
				got.WriteString(r.Method + " " + r.Target + " " + r.Body + ";")
			}
			if atEnd := strings.HasSuffix(stream[:min(i+size, len(stream))], get) ||
				strings.HasSuffix(stream[:min(i+size, len(stream))], post) ||
				strings.HasSuffix(stream[:min(i+size, len(stream))], chunks); in.isEmpty() != atEnd {
				t.Errorf("pieces of %d bytes: after %d bytes isEmpty is %t", size, i+size, in.isEmpty())
			}
		}
		return got.String()
	}
	for size := 1; size <= len(stream); size++ {
		if got := read(size); got != "POST /a abc;GET /b ;POST /c abc0123456789;"+
			"POST /a abc;POST /c abc0123456789;GET /b ;" {
			t.Errorf("pieces of %d bytes: %q", size, got)
		}
	}
}

// The work of a reader is proportional to the number of bytes, however they are cut. The test looks
// at how much memory it allocates, and which bytes it has to look at again.
func TestReaderIsLinear(t *testing.T) {
	head := "POST /a HTTP/1.1\r\nHost: x\r\nContent-Length: 1000000\r\nX: " + strings.Repeat("x", 60_000) + "\r\n\r\n"
	stream := head + strings.Repeat("x", 1_000_000)
	const size = 100
	var before, after runtime.MemStats
	runtime.ReadMemStats(&before)
	in := newReader(Config{}.withDefaults())
	for i := 0; i < len(stream); i += size {
		in.add(stream[i:min(i+size, len(stream))])
		verdict, r := in.next()
		if arrived := i + size; arrived >= len(stream) {
			if verdict != complete || len(r.Body) != 1_000_000 {
				t.Fatalf("verdict %d at the end", verdict)
			}
		} else if verdict != needMore {
			t.Fatalf("verdict %d after %d bytes", verdict, arrived)
		} else if arrived < len(head) && in.searched != uint64(arrived-3) {
			t.Fatalf("after %d bytes, %d are searched", arrived, in.searched)
		} else if arrived >= len(head) && in.request == nil {
			t.Fatalf("after %d bytes, the head is not read", arrived)
		}
	}
	runtime.ReadMemStats(&after)
	if n := after.TotalAlloc - before.TotalAlloc; n > 10*uint64(len(stream)) {
		t.Errorf("%d bytes allocated for a request of %d", n, len(stream))
	}
	if in.buf != nil {
		t.Errorf("the reader keeps %d bytes of memory", cap(in.buf))
	}
}

// chunkedRequest is a request whose body has size bytes, in chunks of chunk bytes.
func chunkedRequest(size, chunk int) string {
	one := fmt.Sprintf("%x\r\n%s\r\n", chunk, strings.Repeat("x", chunk))
	return chunkedHead + strings.Repeat(one, size/chunk) + "0\r\n\r\n"
}

// The same for a chunked body: a chunk that has been read leaves buf, and no chunk is copied again
// when others arrive.
func TestChunkedReaderIsLinear(t *testing.T) {
	const size, piece = 1 << 20, 100
	for _, chunk := range []int{1, 1 << 10, size} {
		stream := chunkedRequest(size, chunk)
		var before, after runtime.MemStats
		runtime.ReadMemStats(&before)
		in := newReader(Config{}.withDefaults())
		for i := 0; i < len(stream); i += piece {
			in.add(stream[i:min(i+piece, len(stream))])
			verdict, r := in.next()
			if arrived := i + piece; arrived >= len(stream) {
				if verdict != complete || len(r.Body) != size {
					t.Fatalf("chunks of %d bytes: verdict %d at the end", chunk, verdict)
				}
			} else if verdict != needMore {
				t.Fatalf("chunks of %d bytes: verdict %d after %d bytes", chunk, verdict, arrived)
			} else if arrived >= len(chunkedHead) && len(in.buf) >= chunk+20 {
				t.Fatalf("chunks of %d bytes: after %d bytes, %d are not read", chunk, arrived, len(in.buf))
			}
		}
		runtime.ReadMemStats(&after)
		if n := after.TotalAlloc - before.TotalAlloc; n > 10*uint64(len(stream)) {
			t.Errorf("chunks of %d bytes: %d bytes allocated for a request of %d", chunk, n, len(stream))
		}
		if in.buf != nil || in.body != nil {
			t.Errorf("the reader keeps %d bytes of memory", cap(in.buf)+cap(in.body))
		}
	}
}

// The time to read a chunked body is proportional to its length, whether it has many chunks or
// arrives in many pieces. For 128 times the length, time that grows with the square of the length is
// 128 times what is proportional. The limit is 10 times that, as caches make short bodies faster.
func TestChunkedReaderTime(t *testing.T) {
	const size, factor = 1 << 13, 128
	// The least time of five, or the first that is over the limit.
	read := func(stream string, piece int, limit time.Duration) time.Duration {
		best := time.Hour
		for range 5 {
			start := time.Now()
			in := newReader(Config{}.withDefaults())
			var verdict uint64
			for i := 0; i < len(stream); i += piece {
				in.add(stream[i:min(i+piece, len(stream))])
				verdict, _ = in.next()
				if took := time.Since(start); took > limit {
					return took
				}
			}
			best = min(best, time.Since(start))
			if verdict != complete {
				t.Fatalf("verdict %d", verdict)
			}
		}
		return best
	}
	for _, c := range []struct {
		name               string
		short, long, piece int // the bytes of a chunk, in the short and in the long body, and of a piece
	}{
		{"chunks of a byte, at once", 1, 1, 1 << 30},
		{"chunks of a byte, in pieces", 1, 1, 100},
		{"one chunk, in pieces", size, factor * size, 100},
	} {
		short := read(chunkedRequest(size, c.short), c.piece, time.Hour)
		limit := 10 * factor * short
		long := read(chunkedRequest(factor*size, c.long), c.piece, limit)
		t.Logf("%s: %v for %d bytes, %v for %d times as many", c.name, short, size, long, factor)
		if long > limit {
			t.Errorf("%s: more than %v", c.name, limit)
		}
	}
}
