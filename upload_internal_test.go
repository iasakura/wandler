package wandler

import (
	"strings"
	"testing"
)

// readParts reads the requests of stream with head and part, as it arrives in pieces of size bytes.
// It returns each request with its body, and the verdict that ended it.
func readParts(t *testing.T, config Config, stream string, size int) (string, uint64) {
	t.Helper()
	in := newReader(config)
	var got strings.Builder
	var r *Request
	for i := 0; i < len(stream); i += size {
		data := stream[i:min(i+size, len(stream))]
		if r != nil && in.passes(data) {
			r.Body += data
		} else {
			in.add(data)
		}
		for {
			if r == nil {
				verdict, next := in.head()
				if verdict == needMore {
					break
				}
				if verdict != complete {
					return got.String(), verdict
				}
				r = next
			}
			verdict, part := in.part()
			r.Body += part
			if part != "" {
				if verdict != needMore {
					t.Fatalf("verdict %d with a part", verdict)
				}
				continue
			}
			if verdict == needMore {
				if n := len(in.buf); uint64(n) > in.size+1 && in.size != 0 || !in.chunked && n != 0 {
					t.Fatalf("the reader keeps %d bytes that have arrived", n)
				}
				break
			}
			if verdict != complete {
				return got.String(), verdict
			}
			in.end(config.MaxBody)
			got.WriteString(r.Method + " " + r.Target + " " + r.Body + ";")
			r = nil
		}
	}
	return got.String(), needMore
}

// However a stream is cut, the parts of a body are what next returns at once, and the verdict is the same.
func TestPartsAreTheBody(t *testing.T) {
	small := Config{MaxBody: 13, MaxOverhead: 50}.withDefaults()
	for _, stream := range []string{
		post + get + chunks + post + chunks + get,
		get + get,
		"POST / HTTP/1.1\r\nHost: x\r\nContent-Length: 13\r\n\r\n0123456789abc" + get,
		"POST / HTTP/1.1\r\nHost: x\r\nContent-Length: 14\r\n\r\n0123456789abcd",
		chunkedHead + "1\r\na\r\n1\r\nb\r\n2\r\ncd\r\n0\r\n\r\n" + get,
		chunkedHead + "3\r\nabc\r\nB\r\n",
		chunkedHead + "3\r\nabcd\r\n",
		chunkedHead + "3\r\nabc\rx",
		chunkedHead + "3\r\nabc\r\nx",
		chunkedHead + "3\r\nabc\r\n0\r\nx\r\n\r\n",
		chunkedHead + "3\r\nabc\r\n0\r\nX: " + strings.Repeat("y", 50),
		chunkedHead + "1;" + strings.Repeat("x", 44) + "\r\na\r\n",
		chunkedHead + "1;" + strings.Repeat("x", 45) + "\r\na\r\n",
		chunkedHead + "1;" + strings.Repeat("x", 46) + "\r\na\r\n",
		"x\r\n\r\n",
	} {
		for size := 1; size <= len(stream); size++ {
			in := newReader(small)
			in.add(stream)
			want, wantVerdict := "", needMore
			for {
				verdict, r := in.next()
				if verdict != complete {
					wantVerdict = verdict
					break
				}
				want += r.Method + " " + r.Target + " " + r.Body + ";"
			}
			if got, verdict := readParts(t, small, stream, size); got != want || verdict != wantVerdict {
				t.Errorf("%q in pieces of %d bytes: %q, %d, not %q, %d", stream, size, got, verdict, want, wantVerdict)
			}
		}
	}
}
