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

// The time to read a request is proportional to its length, whether the length is that of its head, its
// body, a chunk extension or trailer fields, and whether it arrives at once or in many pieces. The
// other tests do not see every byte that is looked at again.
//
// The test compares a long request with so many short ones that they have the same length together. If
// the time grew with the square of the length, the long one would take factor times as long as all the
// short ones. Only CPU time counts, so it does not matter how busy the computer is. Caches and the
// garbage collector still make a difference: a factor of 5 was seen. Readers that were changed to look
// at bytes again, or to copy them again, reached a factor of about 60 or more.
func TestReaderTime(t *testing.T) {
	const factor, most = 128, 20
	config := Config{MaxHead: 1 << 20}.withDefaults()
	// The CPU time for reading stream so many times, or some time over the limit.
	read := func(stream string, piece int, times int, limit time.Duration) time.Duration {
		start := cpuTime(t)
		for range times {
			in := newReader(config)
			var verdict uint64
			for i, pieces := 0, 1; i < len(stream); i, pieces = i+piece, pieces+1 {
				in.add(stream[i:min(i+piece, len(stream))])
				verdict, _ = in.next()
				if pieces%1000 == 0 { // now and then, as cpuTime takes longer than next
					if took := cpuTime(t) - start; took > limit {
						return took
					}
				}
			}
			if verdict != complete {
				t.Fatalf("verdict %d", verdict)
			}
		}
		return cpuTime(t) - start
	}
	long := func(n int) string { return strings.Repeat("x", n) }
	for _, c := range []struct {
		name   string
		size   int // what the function gets for the short body
		piece  int
		stream func(n int) string
	}{
		{"a head, in pieces", 1 << 12, 100, func(n int) string {
			return "GET / HTTP/1.1\r\nHost: x\r\nX: " + long(n) + "\r\n\r\n"
		}},
		{"a body, in pieces", 1 << 13, 100, func(n int) string { return postRequest(0, long(n)) }},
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
		var shorts, one time.Duration
		for range 2 { // again if it is too long: a virtual machine may count a pause as CPU time
			shorts = read(c.stream(c.size), c.piece, factor, time.Hour)
			one = read(c.stream(factor*c.size), c.piece, 1, most*shorts)
			if one <= most*shorts {
				break
			}
		}
		t.Logf("%s: %v for %d short requests, %v for a long one", c.name, shorts, factor, one)
		if one > most*shorts {
			t.Errorf("%s: a long request takes more than %d times as long as %d short ones", c.name, most, factor)
		}
	}
}
