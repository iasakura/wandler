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
const chunks = chunkedHead + "3\r\nabc\r\n0A;a=\"b;\"\r\n0123456789\r\n00 ;c\r\nX: y\r\nZ:\r\n\r\n"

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
				if verdict != needMore && verdict != complete {
					t.Fatalf("pieces of %d bytes: refused with %d", size, verdict)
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
	const piece = 100
	for _, c := range [][2]int{{1 << 17, 1}, {1 << 20, 1 << 10}, {1 << 20, 1 << 20}} {
		size, chunk := c[0], c[1]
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

// The time to read a chunked body is proportional to its length, whether the length is that of its
// data, of a chunk extension or of trailer fields, and whether it arrives at once or in many pieces.
// For 128 times the length, time that grows with the square of the length is 128 times what is
// proportional. The limit is 10 times that, as caches make short bodies faster.
func TestChunkedReaderTime(t *testing.T) {
	const factor = 128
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
	long := func(n int) string { return strings.Repeat("x", n) }
	for _, c := range []struct {
		name   string
		size   int // what the function gets for the short body
		piece  int
		stream func(n int) string
	}{
		{"chunks of a byte, at once", 1 << 10, 1 << 30, func(n int) string { return chunkedRequest(n, 1) }},
		{"chunks of a byte, in pieces", 1 << 10, 100, func(n int) string { return chunkedRequest(n, 1) }},
		{"one chunk, in pieces", 1 << 13, 100, func(n int) string { return chunkedRequest(n, n) }},
		{"a chunk extension, in pieces", 1 << 12, 100, func(n int) string {
			return chunkedHead + "1;" + long(n) + "\r\nx\r\n0\r\n\r\n"
		}},
		{"a chunk with a long extension, in pieces", 1 << 12, 100, func(n int) string {
			return chunkedHead + fmt.Sprintf("%x;", n) + long(n) + "\r\n" + long(n) + "\r\n0\r\n\r\n"
		}},
		{"a trailer field, in pieces", 1 << 12, 100, func(n int) string {
			return chunkedHead + "0\r\nx: " + long(n) + "\r\n\r\n"
		}},
		{"trailer fields, in pieces", 1 << 10, 100, func(n int) string {
			return chunkedHead + "0\r\n" + strings.Repeat("x:\r\n", n) + "\r\n"
		}},
	} {
		short := read(c.stream(c.size), c.piece, time.Hour)
		limit := 10 * factor * short
		took := read(c.stream(factor*c.size), c.piece, limit)
		t.Logf("%s: %v, and %v for %d times the length", c.name, short, took, factor)
		if took > limit {
			t.Errorf("%s: more than %v", c.name, limit)
		}
	}
}
