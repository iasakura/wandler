package wandler

import (
	"fmt"
	"runtime"
	"strconv"
	"strings"
	"testing"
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

// A body of which the end arrives in one piece, as from tcp.ReadFull, and pieces that are longer or shorter
// than what is missing.
func TestReaderEndOfBody(t *testing.T) {
	head := func(n int) string {
		return "POST / HTTP/1.1\r\nHost: a\r\nContent-Length: " + strconv.Itoa(n) + "\r\n\r\n"
	}
	body := strings.Repeat("0123456789", 3000)
	for _, arrived := range []int{0, 1, 29_999} { // how much of the body comes with the head
		for _, pieces := range [][]int{{30_000}, {100, 30_000}, {30_000 - arrived - 1, 1}, {1, 1, 30_000}} {
			in := newReader(Config{}.withDefaults())
			if in.missing() != 0 {
				t.Fatal("missing before the head")
			}
			in.add(head(len(body)) + body[:arrived])
			n := arrived
			for _, piece := range pieces {
				if n == len(body) {
					break
				}
				verdict, _ := in.next()
				if got := in.missing(); verdict != needMore || got != uint64(len(body)-n) {
					t.Fatalf("after %d bytes: verdict %d, %d bytes missing", n, verdict, got)
				}
				piece = min(piece, len(body)-n)
				in.add(body[n : n+piece])
				n += piece
			}
			if verdict, r := in.next(); verdict != complete || r.Body != body {
				t.Fatalf("%d bytes and then %d: verdict %d, or not the body", arrived, pieces, verdict)
			}
		}
	}
	// What follows the body is the next request, whether it comes with the end of the body or later.
	for _, late := range []bool{false, true} {
		in := newReader(Config{}.withDefaults())
		in.add(head(len(body)) + body[:10])
		if verdict, _ := in.next(); verdict != needMore {
			t.Fatalf("verdict %d", verdict)
		}
		if late {
			in.add(body[10:])
			in.add(head(1) + "x")
		} else {
			in.add(body[10:] + head(1) + "x")
		}
		for _, want := range []string{body, "x"} {
			if verdict, r := in.next(); verdict != complete || r.Body != want {
				t.Fatalf("late %t: verdict %d for a body of %d bytes", late, verdict, len(want))
			}
		}
		if in.missing() != 0 || !in.isEmpty() {
			t.Errorf("late %t: something is left", late)
		}
	}
}
