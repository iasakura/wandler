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

// halves is one end of a connection in memory whose two directions end separately, as in TCP.
type halves struct {
	net.Conn          // to read
	out      net.Conn // to write
}

func (c halves) Write(p []byte) (int, error)        { return c.out.Write(p) }
func (c halves) SetWriteDeadline(t time.Time) error { return c.out.SetWriteDeadline(t) }
func (c halves) CloseWrite() error                  { return c.out.Close() }
func (c halves) Close() error                       { c.out.Close(); return c.Conn.Close() }

// dialHalves is dial for a connection that the server can close for writing only.
func (p *pipes) dialHalves() halves {
	toServer, atServer := net.Pipe()
	fromServer, ofServer := net.Pipe()
	p.accept <- halves{atServer, ofServer}
	return halves{fromServer, toServer}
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

// Read fails when the client sends nothing for the time that SetIdleTimeout gave it. A call while
// another goroutine waits in Read counts from then. The deadline of SetReadDeadline holds as well.
func TestSetIdleTimeout(t *testing.T) {
	type call struct {
		after time.Duration // since Read began
		set   func(c uint64, seconds uint64)
		to    uint64
	}
	const noLimit = 1<<64 - 1
	idle, deadline := tcp.SetIdleTimeout, tcp.SetReadDeadline
	for _, test := range []struct {
		name  string
		calls []call
		fails time.Duration
	}{
		{"default", nil, time.Minute},
		{"before Read", []call{{0, idle, 5}}, 5 * time.Second},
		{"longer", []call{{59 * time.Second, idle, 3600}}, 3659 * time.Second},
		{"shorter", []call{{10 * time.Second, idle, 20}}, 30 * time.Second},
		{"handler", []call{{0, idle, noLimit}, {10 * time.Hour, idle, 60}}, 10*time.Hour + time.Minute},
		{"earlier deadline", []call{{0, deadline, 100}, {0, idle, noLimit}}, 100 * time.Second},
		{"later deadline", []call{{0, idle, noLimit}, {time.Hour, deadline, 100}, {time.Hour, idle, 60}},
			time.Hour + time.Minute},
		{"deadline while waiting", []call{{0, idle, noLimit}, {time.Hour, deadline, 10}},
			time.Hour + 10*time.Second},
	} {
		t.Run(test.name, func(t *testing.T) {
			synctest.Test(t, func(t *testing.T) {
				p := newPipes()
				n := tcp.AddListener(p)
				dialled := make(chan net.Conn, 1)
				go func() { dialled <- p.dial() }()
				c, _ := tcp.Accept(n, 1)
				client := <-dialled
				start := time.Now()
				set := func(calls []call) {
					for _, call := range calls {
						time.Sleep(call.after - time.Since(start))
						call.set(c, call.to)
					}
				}
				// Those at the start come before Read.
				first := 0
				for first < len(test.calls) && test.calls[first].after == 0 {
					first++
				}
				set(test.calls[:first])
				go set(test.calls[first:])
				if _, ok := tcp.Read(c, 100); ok {
					t.Error("Read returned data")
				}
				if d := time.Since(start); d != test.fails {
					t.Errorf("Read failed after %v, not %v", d, test.fails)
				}
				// The limit is for each Read: a client that sends something in time stays.
				tcp.SetReadDeadline(c, noLimit)
				tcp.SetIdleTimeout(c, 10)
				go func() {
					for range 5 {
						time.Sleep(9 * time.Second)
						client.Write([]byte("x"))
					}
				}()
				for range 5 {
					if _, ok := tcp.Read(c, 100); !ok {
						t.Error("Read failed though the client sent something in time")
					}
				}
				tcp.Close(c)
				tcp.SetIdleTimeout(c, 1) // does nothing
				tcp.CloseListener(n)
			})
		})
	}
}

// Close waits for a client that may still be sending, but not longer than half a second. The client has
// the whole answer and the end of the connection before that. The connection counts for Accept until
// Close returns.
func TestClose(t *testing.T) {
	const atMost = time.Second / 2
	answer := func(c uint64) { tcp.Write(c, "answer") }
	idle := func(c uint64) { tcp.SetReadDeadline(c, 0); tcp.Read(c, 100) }
	for _, test := range []struct {
		name   string
		before []func(c uint64)
		client time.Duration // how long it goes on sending after that, before it closes
		waits  time.Duration
	}{
		{"client closes at once", []func(uint64){answer}, 0, 0},
		{"client sends", []func(uint64){answer}, atMost / 2, atMost / 2},
		{"client sends for ever", []func(uint64){answer}, time.Hour, atMost},
		{"nothing written", nil, time.Hour, 0},
		{"Read has failed", []func(uint64){answer, idle}, time.Hour, 0},
		{"answer after Read has failed", []func(uint64){idle, answer}, time.Hour, atMost},
		{"deadline", []func(uint64){answer, func(c uint64) { tcp.SetReadDeadline(c, 1<<40); tcp.SetIdleTimeout(c, 1<<40) }},
			time.Hour, atMost},
	} {
		t.Run(test.name, func(t *testing.T) {
			synctest.Test(t, func(t *testing.T) {
				p := newPipes()
				n := tcp.AddListener(p)
				dialled := make(chan halves, 1)
				go func() { dialled <- p.dialHalves() }()
				c, _ := tcp.Accept(n, 1)
				client := <-dialled
				var got []byte
				received := make(chan struct{})
				go func() {
					defer close(received)
					var err error
					if got, err = io.ReadAll(client); err != nil {
						t.Error(err)
					}
				}()
				want := ""
				for _, step := range test.before {
					step(c)
				}
				if len(test.before) > 0 {
					want = "answer"
				}
				stopped := make(chan struct{})
				go func() {
					defer close(stopped)
					defer func() { <-received; client.Close() }()
					for end := time.Now().Add(test.client); time.Now().Before(end); {
						if _, err := client.Write([]byte("more")); err != nil {
							return
						}
						time.Sleep(atMost / 50)
					}
				}()
				synctest.Wait()
				start := time.Now()
				closed := make(chan struct{})
				go func() { tcp.Close(c); close(closed) }()
				<-received
				if string(got) != want || time.Since(start) != 0 {
					t.Errorf("the client received %q after %v", got, time.Since(start))
				}
				if _, ok := tcp.Read(c, 100); ok || tcp.Write(c, "x") {
					t.Error("the connection is open after Close was called")
				}
				go p.dial()
				other, _ := tcp.Accept(n, 1)
				if d := time.Since(start); d != test.waits {
					t.Errorf("Accept had room after %v, not %v", d, test.waits)
				}
				<-closed
				if d := time.Since(start); d != test.waits {
					t.Errorf("Close returned after %v, not %v", d, test.waits)
				}
				<-stopped
				tcp.Close(other)
				tcp.CloseListener(n)
			})
		})
	}
}

// Close ends a Read of another goroutine at once, and a deadline does too.
func TestCloseWhileReading(t *testing.T) {
	synctest.Test(t, func(t *testing.T) {
		p := newPipes()
		n := tcp.AddListener(p)
		for _, end := range []func(c uint64){tcp.Close, func(c uint64) { tcp.SetReadDeadline(c, 0) }} {
			dialled := make(chan halves, 1)
			go func() { dialled <- p.dialHalves() }()
			c, _ := tcp.Accept(n, 1)
			client := <-dialled
			go io.Copy(io.Discard, client)
			tcp.Write(c, "answer")
			read := make(chan bool)
			go func() {
				_, ok := tcp.Read(c, 100)
				tcp.Close(c)
				read <- ok
			}()
			synctest.Wait()
			start := time.Now()
			end(c)
			if <-read {
				t.Error("Read returned data")
			}
			if d := time.Since(start); d != 0 {
				t.Errorf("it took %v", d)
			}
			client.Close()
		}
		tcp.CloseListener(n)
	})
}

// After Wait, Read does not wait: it returns what has come, in the order in which it came and at most
// as much as it was asked for, or it fails. Wait has the limits of Read.
func TestWait(t *testing.T) {
	synctest.Test(t, func(t *testing.T) {
		p := newPipes()
		n := tcp.AddListener(p)
		dialled := make(chan net.Conn, 1)
		go func() { dialled <- p.dial() }()
		c, _ := tcp.Accept(n, 1)
		client := <-dialled
		go func() {
			time.Sleep(10 * time.Second)
			client.Write([]byte("hello"))
		}()
		start := time.Now()
		tcp.Wait(c, 100)
		if d := time.Since(start); d != 10*time.Second {
			t.Errorf("Wait returned after %v, not when the data came", d)
		}
		tcp.Wait(c, 100) // returns at once: Read would not wait
		var got string
		for _, max := range []uint64{2, 100} {
			data, ok := tcp.Read(c, max)
			if !ok || uint64(len(data)) > max {
				t.Errorf("Read(%d) returned %q, %v", max, data, ok)
			}
			got += data
		}
		if got != "hello" || time.Since(start) != 10*time.Second {
			t.Errorf("Read returned %q after %v", got, time.Since(start))
		}

		// a client that is silent for too long
		start = time.Now()
		tcp.SetReadDeadline(c, 30)
		tcp.Wait(c, 100)
		if d := time.Since(start); d != 30*time.Second {
			t.Errorf("Wait returned after %v, not at the deadline", d)
		}
		tcp.SetReadDeadline(c, 1000)
		if data, ok := tcp.Read(c, 100); ok {
			t.Errorf("Read returned %q after Wait had found the deadline", data)
		}

		// The connection goes on with a new deadline, as after a Read that failed.
		go client.Write([]byte("again"))
		tcp.Wait(c, 3)
		first, _ := tcp.Read(c, 100)
		rest, ok := tcp.Read(c, 100)
		if first+rest != "again" || !ok {
			t.Errorf("Read returned %q and %q, %v", first, rest, ok)
		}

		// Close ends a Wait of another goroutine, and then Read fails.
		waited := make(chan struct{})
		go func() {
			tcp.Wait(c, 100)
			close(waited)
		}()
		synctest.Wait()
		tcp.Close(c)
		<-waited
		if _, ok := tcp.Read(c, 100); ok {
			t.Error("Read returned data of a closed connection")
		}
		tcp.Wait(c, 100) // does nothing
		client.Close()
		tcp.CloseListener(n)
	})
}
