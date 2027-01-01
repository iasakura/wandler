package wandler

import (
	"runtime"
	"strings"
	"testing"
)

const post = "POST /a HTTP/1.1\r\nHost: x\r\nContent-Length: 3\r\n\r\nabc"
const get = "GET /b HTTP/1.1\r\nHost: x\r\n\r\n"

// A reader gives the same requests wherever the stream is cut.
func TestReaderPieces(t *testing.T) {
	const stream = post + get + post + get
	read := func(size int) string {
		in := &requestReader{}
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
				strings.HasSuffix(stream[:min(i+size, len(stream))], post); in.isEmpty() != atEnd {
				t.Errorf("pieces of %d bytes: after %d bytes isEmpty is %t", size, i+size, in.isEmpty())
			}
		}
		return got.String()
	}
	for size := 1; size <= len(stream); size++ {
		if got := read(size); got != "POST /a abc;GET /b ;POST /a abc;GET /b ;" {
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
	in := &requestReader{}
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
