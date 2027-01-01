package tcp_test

import (
	"errors"
	"io"
	"net"
	"sync/atomic"
	"syscall"
	"testing"
	"testing/synctest"
	"time"

	"github.com/iasakura/wandler/tcp"
)

// failing is a listener whose first calls of Accept fail with errs, one after the other.
type failing struct {
	net.Listener
	errs  []error
	calls atomic.Int64
}

func (l *failing) Accept() (net.Conn, error) {
	if i := l.calls.Add(1) - 1; i < int64(len(l.errs)) {
		return nil, l.errs[i]
	}
	return l.Listener.Accept()
}

func listen(t *testing.T) net.Listener {
	t.Helper()
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { l.Close() })
	return l
}

// Accept returns the next connection after errors that pass.
func TestAcceptTriesAgain(t *testing.T) {
	l := listen(t)
	tooMany := &net.OpError{Op: "accept", Net: "tcp", Err: syscall.EMFILE}
	n := tcp.AddListener(&failing{Listener: l, errs: []error{tooMany, errors.New("some error"), tooMany}})
	client, err := net.Dial("tcp", l.Addr().String())
	if err != nil {
		t.Fatal(err)
	}
	defer client.Close()
	accepted := make(chan uint64, 1)
	go func() {
		c, ok := tcp.Accept(n, 1)
		if !ok {
			t.Error("Accept returned false")
		}
		accepted <- c
	}()
	select {
	case c := <-accepted:
		defer tcp.Close(c)
		if !tcp.Write(c, "hello") {
			t.Error("cannot write on the connection")
		}
		got := make([]byte, 5)
		if _, err := io.ReadFull(client, got); err != nil || string(got) != "hello" {
			t.Errorf("read %q, %v", got, err)
		}
	case <-time.After(10 * time.Second):
		t.Fatal("Accept did not return")
	}
}

// Accept returns false when the listener is closed, by CloseListener or by its owner, and does not
// try again.
func TestAcceptClosed(t *testing.T) {
	for _, byOwner := range []bool{false, true} {
		l := &failing{Listener: listen(t)}
		n := tcp.AddListener(l)
		accepted := make(chan bool, 1)
		go func() { _, ok := tcp.Accept(n, 1); accepted <- ok }()
		for l.calls.Load() == 0 {
			time.Sleep(time.Millisecond)
		}
		if byOwner {
			l.Close()
		} else {
			tcp.CloseListener(n)
		}
		select {
		case ok := <-accepted:
			if ok {
				t.Error("Accept returned a connection")
			}
		case <-time.After(10 * time.Second):
			t.Fatal("Accept did not return")
		}
		if calls := l.calls.Load(); calls > 1 {
			t.Errorf("Accept called the listener %d times", calls)
		}
		tcp.CloseListener(n)
		if _, ok := tcp.Accept(n, 1); ok {
			t.Error("Accept returned a connection of a closed listener")
		}
	}
}

// pipes is a listener for connections in memory: each call of dial is a client. Made inside
// synctest.Test, it has the time of the test, which passes only while every goroutine waits.
type pipes struct {
	accept chan net.Conn
	closed chan struct{}
}

func newPipes() *pipes {
	return &pipes{make(chan net.Conn), make(chan struct{})}
}

func (p *pipes) Accept() (net.Conn, error) {
	select {
	case c := <-p.accept:
		return c, nil
	case <-p.closed:
		return nil, net.ErrClosed
	}
}

func (p *pipes) Close() error   { close(p.closed); return nil }
func (p *pipes) Addr() net.Addr { return nil }

// dial returns when the connection is accepted.
func (p *pipes) dial() net.Conn {
	client, server := net.Pipe()
	p.accept <- server
	return client
}

// Accept waits while as many connections are open as it was told, and no longer.
func TestAcceptLimit(t *testing.T) {
	synctest.Test(t, func(t *testing.T) {
		const max = 3
		p := newPipes()
		n := tcp.AddListener(p)
		var accepted []uint64
		go func() {
			for {
				c, ok := tcp.Accept(n, max)
				if !ok {
					return
				}
				accepted = append(accepted, c)
			}
		}()
		dialled := 0
		go func() {
			for range max + 2 {
				p.dial()
				dialled++
			}
		}()
		expect := func(want int) {
			t.Helper()
			synctest.Wait()
			if len(accepted) != want || dialled != want {
				t.Fatalf("%d connections accepted and %d dialled, not %d", len(accepted), dialled, want)
			}
		}
		expect(max)
		tcp.Close(accepted[0])
		expect(max + 1)
		tcp.Close(accepted[0]) // closing it again makes no room
		expect(max + 1)
		tcp.Close(accepted[2])
		expect(max + 2)
		tcp.CloseListener(n)
		synctest.Wait()
		for _, c := range accepted {
			tcp.Close(c)
		}
	})
}

// Calls of Accept that wait for a connection to end return when the listener is closed.
func TestCloseListenerWhileFull(t *testing.T) {
	synctest.Test(t, func(t *testing.T) {
		p := newPipes()
		n := tcp.AddListener(p)
		go p.dial()
		c, _ := tcp.Accept(n, 1)
		var returned atomic.Int64
		for range 2 {
			go func() {
				if _, ok := tcp.Accept(n, 1); ok {
					t.Error("Accept returned a connection")
				}
				returned.Add(1)
			}()
		}
		synctest.Wait()
		if returned.Load() != 0 {
			t.Error("Accept did not wait")
		}
		tcp.CloseListener(n)
		synctest.Wait()
		if n := returned.Load(); n != 2 {
			t.Errorf("%d of 2 calls of Accept returned", n)
		}
		tcp.Close(c)
	})
}

// A client that sends a byte now and then has until the deadline. A new deadline replaces it.
func TestSetReadDeadline(t *testing.T) {
	synctest.Test(t, func(t *testing.T) {
		p := newPipes()
		n := tcp.AddListener(p)
		done := make(chan struct{})
		go func() {
			defer close(done)
			client := p.dial()
			for {
				if _, err := client.Write([]byte("x")); err != nil {
					return
				}
				time.Sleep(7 * time.Second)
			}
		}()
		c, _ := tcp.Accept(n, 1)
		for _, seconds := range []uint64{100, 200, 0} {
			start := time.Now()
			tcp.SetReadDeadline(c, seconds)
			for ok := true; ok; {
				_, ok = tcp.Read(c, 100)
			}
			if d := time.Since(start); d != time.Duration(seconds)*time.Second {
				t.Errorf("Read failed after %v, not %d seconds", d, seconds)
			}
		}
		// more than time.Duration holds
		tcp.SetReadDeadline(c, 1<<64-1)
		if _, ok := tcp.Read(c, 100); !ok {
			t.Error("Read failed long before the deadline")
		}
		tcp.Close(c)
		tcp.SetReadDeadline(c, 1) // does nothing
		tcp.CloseListener(n)
		<-done
	})
}
