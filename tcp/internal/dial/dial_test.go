//go:build unix

package dial

import (
	"errors"
	"io"
	"net"
	"os"
	"strings"
	"sync"
	"syscall"
	"testing"
	"testing/synctest"
	"time"

	"github.com/iasakura/wandler/tcp/internal/text"
)

// lends returns a loan of a new line to addr, and the other end of the line.
func lends(t *testing.T, addr string, tls bool) (*Conn, net.Conn) {
	t.Helper()
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	defer l.Close()
	ours, err := net.Dial("tcp", l.Addr().String())
	if err != nil {
		t.Fatal(err)
	}
	theirs, err := l.Accept()
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { ours.Close(); theirs.Close() })
	return lend(ours, ours, addr, tls), theirs
}

// isClosed says whether our end of the line is closed.
func isClosed(l line) bool {
	err := l.SetDeadline(time.Time{})
	return errors.Is(err, net.ErrClosed) || errors.Is(err, io.ErrClosedPipe)
}

// arrival waits until data, the end or a reset has arrived on l, and leaves it there.
func arrival(t *testing.T, l line) {
	t.Helper()
	l.SetReadDeadline(time.Now().Add(time.Minute))
	raw, err := l.tcp.SyscallConn()
	if err != nil {
		t.Fatal(err)
	}
	err = raw.Read(func(fd uintptr) bool {
		_, _, err := syscall.Recvfrom(int(fd), make([]byte, 1), syscall.MSG_PEEK)
		return err != syscall.EAGAIN
	})
	if err != nil {
		t.Fatal(err)
	}
}

// A line that is kept is lent again. The loan before it can do nothing more with it.
func TestKeep(t *testing.T) {
	var pool Pool
	first, server := lends(t, "a", false)
	go io.Copy(server, server)
	for c, i := first, 0; i < 3; i++ {
		if err := c.Write("xy", time.Minute); err != nil {
			t.Fatal(err)
		}
		if data, err := c.Read(9, time.Minute); data != "xy" || err != nil {
			t.Fatalf("Read = %q, %v", data, err)
		}
		c.Keep(&pool)
		next := pool.Take("a", false)
		if next == nil || next.line != first.line {
			t.Fatal("not lent again")
		}
		if pool.Take("a", false) != nil {
			t.Fatal("lent twice")
		}
		if data, err := c.Read(1, time.Minute); err == nil {
			t.Errorf("Read = %q after Keep", data)
		}
		if c.Write("z", time.Minute) == nil || c.Lost() {
			t.Error("the first loan goes on after Keep")
		}
		c.Close()
		c.Keep(&pool)
		if isClosed(first.line) || len(pool.lines) != 0 {
			t.Error("the first loan ends the second")
		}
		c = next
	}
}

// A line is not kept if a Read or a Write has failed, or still goes on, or if it was not opened here.
func TestKeepRefuses(t *testing.T) {
	more := strings.Repeat("x", 100<<20) // than the buffers of a connection take
	waits := func(c *Conn, mu *sync.Mutex, f func()) {
		go f()
		for mu.TryLock() {
			mu.Unlock()
			time.Sleep(time.Millisecond)
		}
	}
	for name, before := range map[string]func(c *Conn){
		"late Read":  func(c *Conn) { c.Read(1, time.Millisecond) },
		"late Write": func(c *Conn) { c.Write(more, time.Millisecond) },
		"Read":       func(c *Conn) { waits(c, &c.reading, func() { c.Read(1, time.Minute) }) },
		"Write":      func(c *Conn) { waits(c, &c.writing, func() { c.Write(more, time.Minute) }) },
		"On":         func(c *Conn) { c.line = On(c.line.Conn.Conn).line },
		"Close":      (*Conn).Close,
	} {
		var pool Pool
		c, _ := lends(t, "a", false)
		before(c)
		c.Keep(&pool)
		if len(pool.lines) != 0 || !isClosed(c.line) {
			t.Errorf("%s: the line is kept", name)
		}
	}
}

// A line on which something has arrived is not lent, whether that was before Keep or after it.
func TestTakeLooks(t *testing.T) {
	for name, arrives := range map[string]func(net.Conn){
		"data":  func(server net.Conn) { io.WriteString(server, "HTTP/1.1 408 Request Timeout\r\n\r\n") },
		"end":   func(server net.Conn) { server.Close() },
		"reset": func(server net.Conn) { server.(*net.TCPConn).SetLinger(0); server.Close() },
	} {
		for _, before := range []bool{false, true} {
			var pool Pool
			c, server := lends(t, "a", false)
			if before {
				arrives(server)
				arrival(t, c.line)
			}
			c.Keep(&pool)
			if !before {
				arrives(server)
				arrival(t, c.line)
			}
			if pool.Take("a", false) != nil || !isClosed(c.line) {
				t.Errorf("%s: the line is lent, before = %v", name, before)
			}
		}
	}
}

// What package crypto/tls has read and not returned counts too.
func TestKeepLooks(t *testing.T) {
	var pool Pool
	c, _ := lends(t, "a", true)
	c.line.Conn = text.NewConn(buffered{c.line.Conn.Conn})
	c.Keep(&pool)
	if len(pool.lines) != 0 || !isClosed(c.line) {
		t.Error("the line is kept")
	}
}

// buffered has data that was read from the connection below.
type buffered struct{ net.Conn }

func (buffered) Read(p []byte) (int, error) { return copy(p, "x"), nil }

// A line is closed after the time rest, also if nobody wants one.
func TestRest(t *testing.T) {
	synctest.Test(t, func(t *testing.T) {
		var pool Pool
		first, _ := lends(t, "a", false)
		first.Keep(&pool)
		time.Sleep(rest - time.Nanosecond)
		second, _ := lends(t, "a", false)
		second.Keep(&pool)
		if isClosed(first.line) {
			t.Errorf("closed after less than %v", rest)
		}
		time.Sleep(time.Nanosecond)
		synctest.Wait()
		if !isClosed(first.line) || isClosed(second.line) || len(pool.lines) != 1 {
			t.Errorf("after %v: %d lines", rest, len(pool.lines))
		}
		c := pool.Take("a", false)
		time.Sleep(2 * rest)
		if c == nil || isClosed(c.line) {
			t.Error("closed while it was lent")
		}
	})
}

// Lines to other addresses, and those with and without TLS, are kept apart. The last one is lent first.
func TestPlaces(t *testing.T) {
	var pool Pool
	type place struct {
		addr string
		tls  bool
	}
	kept := map[place][]line{}
	for range 3 {
		for _, p := range []place{{"a", false}, {"a", true}, {"b", false}, {"A", true}} {
			c, _ := lends(t, p.addr, p.tls)
			kept[p] = append(kept[p], c.line)
			c.Keep(&pool)
		}
	}
	if pool.Take("b", true) != nil || pool.Take("", false) != nil {
		t.Error("lent a line to another server")
	}
	for p, lines := range kept {
		for i := range lines {
			if c := pool.Take(p.addr, p.tls); c == nil || c.line != lines[len(lines)-1-i] {
				t.Errorf("%v: not the last one", p)
			}
		}
		if pool.Take(p.addr, p.tls) != nil {
			t.Errorf("%v: one too many", p)
		}
	}
}

// When there are too many lines, the oldest one is closed: of the same server, or of all.
func TestTooMany(t *testing.T) {
	var pool Pool
	lines := map[string][]line{}
	keep := func(addr string) {
		ours, _ := net.Pipe()
		l := line{text.NewConn(ours), nil, addr, false} // it is never taken
		lines[addr] = append(lines[addr], l)
		pool.add(l)
	}
	closed := func(addr string) (n int) {
		for n < len(lines[addr]) && isClosed(lines[addr][n]) {
			n++
		}
		for _, l := range lines[addr][n:] {
			if isClosed(l) {
				t.Errorf("%s: not the oldest ones", addr)
			}
		}
		return n
	}
	for _, addr := range []string{"a", "b", "c", "d"} {
		for range mostEach + 2 {
			keep(addr)
		}
		if n := closed(addr); n != 2 {
			t.Errorf("%s: %d closed", addr, n)
		}
	}
	if len(pool.lines) != most {
		t.Errorf("%d lines", len(pool.lines))
	}
	keep("e")
	keep("e")
	if closed("a") != 4 || closed("b") != 2 || closed("e") != 0 || len(pool.lines) != most {
		t.Error("not the oldest ones of all")
	}
}

// Goroutines borrow from one pool at the same time. Each line is lent to one at a time, and no more lines
// are opened than there are goroutines.
func TestTogether(t *testing.T) {
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	defer l.Close()
	go func() {
		for {
			server, err := l.Accept()
			if err != nil {
				return
			}
			go func() { defer server.Close(); io.Copy(server, server) }()
		}
	}()
	var pool Pool
	const goroutines, times = 32, 200
	var all sync.WaitGroup
	var mu sync.Mutex
	opened := 0
	for i := range goroutines {
		message := strings.Repeat(string(rune('A'+i)), 100)
		all.Go(func() {
			for range times {
				c := pool.Take(l.Addr().String(), false)
				if c == nil {
					var err error
					if c, err = TCP(l.Addr().String(), time.Minute); err != nil {
						t.Error(err)
						return
					}
					mu.Lock()
					opened++
					mu.Unlock()
				}
				if err := c.Write(message, time.Minute); err != nil {
					t.Errorf("Write: %v", err)
				}
				for got := ""; got != message; {
					data, err := c.Read(1000, time.Minute)
					got += data
					if err != nil || !strings.HasPrefix(message, got) {
						t.Errorf("got %q back for %q: %v", got, message, err)
						break
					}
				}
				c.Keep(&pool)
			}
		})
	}
	all.Wait()
	if opened > goroutines {
		t.Errorf("%d lines for %d goroutines", opened, goroutines)
	}
	for pool.Take(l.Addr().String(), false) != nil {
		opened--
	}
	if opened != 0 {
		t.Errorf("%d lines are not in the pool", opened)
	}
}

// failing gives data and then err.
type failing struct {
	net.Conn
	data string
	err  error
}

func (f *failing) Read(p []byte) (int, error) {
	n := copy(p, f.data)
	f.data = f.data[n:]
	if n == 0 {
		return 0, f.err
	}
	return n, nil
}

func (f *failing) Write(p []byte) (int, error)      { return 0, f.err }
func (f *failing) SetReadDeadline(time.Time) error  { return nil }
func (f *failing) SetWriteDeadline(time.Time) error { return nil }

// Ended is for the end of what the other side sends, and Lost for a connection that is gone before
// anything has arrived.
func TestHowItFails(t *testing.T) {
	late := &net.OpError{Op: "read", Err: os.ErrDeadlineExceeded}
	for _, test := range []struct {
		err         error
		ended, lost bool
	}{{io.EOF, true, true}, {errCut, false, true}, {errors.New("reset"), false, true}, {late, false, false}} {
		for _, data := range []string{"", "x"} {
			c := On(&failing{data: data, err: test.err})
			if data != "" {
				c.Read(1, time.Minute)
			}
			if c.Ended() || c.Lost() {
				t.Errorf("%v: Ended or Lost before the error", test.err)
			}
			c.Read(1, time.Minute)
			if c.Ended() != test.ended || c.Lost() != (test.lost && data == "") {
				t.Errorf("%v after %q: Ended = %v, Lost = %v", test.err, data, c.Ended(), c.Lost())
			}
			c = On(&failing{err: test.err})
			c.Write("x", time.Minute)
			if c.Lost() != test.lost {
				t.Errorf("%v: Lost = %v after Write", test.err, c.Lost())
			}
		}
	}
	c, _ := lends(t, "a", false)
	c.Close()
	if c.Read(1, time.Minute); c.Lost() || c.Ended() {
		t.Error("Lost or Ended after Close")
	}
}

// Read and Write do not wait longer than they are asked to, nor after SetEnd.
func TestWithin(t *testing.T) {
	c, now := On(nil), time.Now()
	if d := c.within(time.Minute).Sub(now); d < time.Minute || d > 2*time.Minute {
		t.Errorf("within(a minute) is in %v", d)
	}
	end := now.Add(time.Hour)
	c.SetEnd(end)
	if !c.within(time.Minute).Before(end) || c.within(2*time.Hour) != end {
		t.Error("not the earlier time")
	}
}
