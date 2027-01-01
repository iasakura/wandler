package text

import (
	"errors"
	"io"
	"math"
	"math/rand"
	"net"
	"runtime"
	"strings"
	"testing"
)

// pieces is a connection on which these pieces arrive.
type pieces struct {
	net.Conn
	rest [][]byte
}

func (p *pieces) Read(buf []byte) (int, error) {
	if len(p.rest) == 0 {
		return 0, io.EOF
	}
	n := copy(buf, p.rest[0])
	if p.rest[0] = p.rest[0][n:]; len(p.rest[0]) == 0 {
		p.rest = p.rest[1:]
	}
	return n, nil
}

// What Read returned stays the same while the buffer is used again and gets larger, and together it is
// what arrived.
func TestStringsStay(t *testing.T) {
	rng := rand.New(rand.NewSource(1))
	for range 10 {
		var arrives [][]byte
		var all strings.Builder
		for range 50 {
			piece := make([]byte, rng.Intn(3*smallest))
			if rng.Intn(5) == 0 {
				piece = make([]byte, rng.Intn(3*largest))
			}
			rng.Read(piece)
			arrives = append(arrives, piece) // an empty one is a Read that returns 0 and no error
			all.Write(piece)
		}
		c := NewConn(&pieces{rest: arrives})
		var got []string // not copied: they must not change
		for {
			max := uint64(1 + rng.Intn(2*largest))
			if rng.Intn(3) == 0 {
				max = math.MaxUint64
			}
			data, err := c.Read(max)
			if err != nil {
				break
			}
			if data == "" || uint64(len(data)) > max || len(data) > largest {
				t.Fatalf("Read(%d) returned %d bytes", max, len(data))
			}
			got = append(got, data)
		}
		if strings.Join(got, "") != all.String() {
			t.Fatal("not what arrived")
		}
	}
}

// Calls of Read, Wait and ReadFull return together what arrived, also if a ReadFull fails at its end.
func TestReadFull(t *testing.T) {
	rng := rand.New(rand.NewSource(2))
	for range 30 {
		var arrives [][]byte
		var all strings.Builder
		for range 20 {
			piece := make([]byte, rng.Intn(3*firstPart))
			rng.Read(piece)
			arrives = append(arrives, piece)
			all.Write(piece)
		}
		c := NewConn(&pieces{rest: arrives})
		var got []string // not copied: they must not change
		for {
			n := uint64(1 + rng.Intn(2*firstPart))
			if rng.Intn(3) == 0 {
				n = uint64(1 + rng.Intn(2*all.Len()))
			}
			if rng.Intn(2) == 0 {
				c.Wait(n)
			}
			if rng.Intn(2) == 0 {
				data, err := c.ReadFull(n)
				if err == nil && uint64(len(data)) != n || err != nil && data != "" {
					t.Fatalf("ReadFull(%d) returned %d bytes, %v", n, len(data), err)
				}
				got = append(got, data)
				continue // after an error, Read returns what has come
			}
			data, err := c.Read(n)
			if err != nil {
				break
			}
			if uint64(len(data)) > n || len(data) > largest {
				t.Fatalf("Read(%d) returned %d bytes", n, len(data))
			}
			got = append(got, data)
		}
		if strings.Join(got, "") != all.String() {
			t.Fatal("not what arrived")
		}
	}
}

// A client that says that it sends much, and does not, does not get much memory. One that does costs not
// much more than what it sends.
func TestReadFullMemory(t *testing.T) {
	allocated := func(arrives int, n uint64) uint64 {
		c := NewConn(&pieces{rest: [][]byte{make([]byte, arrives)}})
		var before, after runtime.MemStats
		runtime.ReadMemStats(&before)
		c.ReadFull(n)
		runtime.ReadMemStats(&after)
		return after.TotalAlloc - before.TotalAlloc
	}
	const most, some = math.MaxUint64, 1000
	if got := allocated(1, most); got > firstPart+some {
		t.Errorf("%d bytes for a client that has sent 1", got)
	}
	if got := allocated(4*firstPart-1, most); got > 5*firstPart+some {
		t.Errorf("%d bytes for a client that has sent less than %d", got, 4*firstPart)
	}
	if got := allocated(1_000_000, 1_000_000); got > 1_400_000 {
		t.Errorf("%d bytes for a body of 1000000", got)
	}
}

// The buffer grows for a connection that sends much, and only for one.
func TestBufferSize(t *testing.T) {
	for _, test := range []struct{ arrives, want int }{
		{100, smallest}, {smallest - 1, smallest}, {smallest, 2 * smallest}, {100 * largest, largest},
	} {
		c := NewConn(&pieces{rest: [][]byte{make([]byte, test.arrives)}})
		for err := error(nil); err == nil; {
			_, err = c.Read(math.MaxUint64)
		}
		if len(c.buf) != test.want {
			t.Errorf("after %d bytes the buffer has %d, not %d", test.arrives, len(c.buf), test.want)
		}
	}
}

// failing is a connection whose first Read returns data and the error, and the others the error only.
type failing struct {
	net.Conn
	data string
	err  error
}

func (f *failing) Read(buf []byte) (int, error) {
	n := copy(buf, f.data)
	f.data = f.data[n:]
	return n, f.err
}

// Data that comes with an error is not lost.
func TestDataWithError(t *testing.T) {
	failure := errors.New("failure")
	c := NewConn(&failing{data: "last", err: failure})
	if data, err := c.Read(100); data != "last" || err != nil {
		t.Errorf("Read = %q, %v", data, err)
	}
	if data, err := c.Read(100); data != "" || err != failure {
		t.Errorf("Read = %q, %v", data, err)
	}
}
