package text

import (
	"errors"
	"io"
	"math"
	"math/rand"
	"net"
	"strings"
	"testing"
	"time"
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

// Ended is for the end of what the other side sends, and not for other errors.
func TestEnded(t *testing.T) {
	for _, test := range []struct {
		err  error
		want bool
	}{{io.EOF, true}, {io.ErrUnexpectedEOF, false}, {net.ErrClosed, false}} {
		c := NewConn(&failing{data: "last", err: test.err})
		if c.Read(100); c.Ended() {
			t.Errorf("%v: Ended before the error", test.err)
		}
		if c.Read(100); c.Ended() != test.want {
			t.Errorf("%v: Ended = %v", test.err, !test.want)
		}
	}
}

// Within is never later than SetEnd, if that was called.
func TestWithin(t *testing.T) {
	c, now := NewConn(nil), time.Now()
	if d := c.Within(time.Minute).Sub(now); d < time.Minute || d > 2*time.Minute {
		t.Errorf("Within(a minute) is in %v", d)
	}
	end := now.Add(time.Hour)
	c.SetEnd(end)
	if !c.Within(time.Minute).Before(end) || c.Within(2*time.Hour) != end {
		t.Error("not the earlier time")
	}
}
