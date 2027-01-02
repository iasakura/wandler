package wandler_test

import (
	"net"
	"slices"
	"strconv"
	"strings"
	"sync"
	"testing"

	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/h2"
	"github.com/iasakura/wandler/tcp"
)

// A writesListener keeps the sizes of the writes on its connections.
type writesListener struct {
	net.Listener
	mu    sync.Mutex
	sizes []int
}

type writesConn struct {
	net.Conn
	l *writesListener
}

func (l *writesListener) Accept() (net.Conn, error) {
	c, err := l.Listener.Accept()
	return &writesConn{Conn: c, l: l}, err
}

func (c *writesConn) Write(b []byte) (int, error) {
	c.l.mu.Lock()
	c.l.sizes = append(c.l.sizes, len(b))
	c.l.mu.Unlock()
	return c.Conn.Write(b)
}

// take returns the sizes of the writes since it was last called, without those of nothing.
func (l *writesListener) take() []int {
	l.mu.Lock()
	defer l.mu.Unlock()
	sizes := slices.DeleteFunc(l.sizes, func(size int) bool { return size == 0 })
	l.sizes = nil
	return sizes
}

// TestHTTP2OneWrite checks that the header section of a response leaves in one write with the first of
// its content: as much as fits into one frame and as the windows allow. tcp.WriteParts does not join what is
// before a large content with it, so there are two writes here, as writesConn is no TCP connection. On one,
// the operating system gets both in one call.
func TestHTTP2OneWrite(t *testing.T) {
	inner, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	l := &writesListener{Listener: inner}
	number := tcp.AddListener(l)
	go wandler.ServeAll(number, wandler.HandlerFunc(func(w *wandler.ResponseWriter, r *wandler.Request) {
		size, _ := strconv.Atoi(r.Target[1:])
		w.Write(strings.Repeat("a", size))
	}), wandler.Config{})
	defer tcp.CloseListener(number)
	ping := h2.Encode(h2.Frame{Type: h2.PingFrame, Data: "12345678"})
	p := dialH2(t, inner.Addr().String(), settings, ping)
	until := func(end string) {
		t.Helper()
		for {
			got := p.next()
			if strings.HasPrefix(got, "goaway") || got == "closed" || got == "timeout" {
				t.Fatal(got)
			}
			if strings.HasSuffix(got, end) {
				return
			}
		}
	}
	until("ping true 12345678")
	l.take()
	stream := uint64(1)
	const header = 9 // octets of a frame before its payload
	for _, c := range []struct {
		target string
		writes []int // at least so many octets
	}{
		{"/0", []int{header}},
		{"/10", []int{header + header + 10}},
		{"/4096", []int{header + header + 4096}},
		{"/16384", []int{header + header, 16384}},
		{"/20000", []int{header + header, 16384, header + 3616}},
	} {
		stream += 2
		p.send(headers(stream, true, "GET", c.target))
		until(" end")
		sizes := l.take()
		if len(sizes) != len(c.writes) {
			t.Errorf("%s: writes of %v octets", c.target, sizes)
			continue
		}
		for i, least := range c.writes {
			if sizes[i] < least || sizes[i] > least+200 {
				t.Errorf("%s: writes of %v octets", c.target, sizes)
			}
		}
	}
}

// TestHTTP2SlowLog checks that the other requests of a connection do not wait for Config.Log.
func TestHTTP2SlowLog(t *testing.T) {
	calls, release := make(chan string, 10), make(chan bool)
	addr := serveAllWith(t, func(w *wandler.ResponseWriter, r *wandler.Request) { w.Write("fine") },
		wandler.Config{Log: func(e wandler.LogEntry) {
			calls <- e.Path
			if e.Path == "/slow" {
				<-release
			}
		}})
	p := dialH2(t, addr, settings, headers(1, true, "GET", "/slow"))
	if got := <-calls; got != "/slow" {
		t.Fatal(got)
	}
	// Log has not returned.
	p.send(headers(3, true, "GET", "/other"))
	if got := <-calls; got != "/other" {
		t.Fatal(got)
	}
	for p.next() != "data 3 \"fine\" end" {
	}
	// The connection does not end before Log has returned.
	p.conn.Close()
	release <- true
}

// TestHTTP2LogLimit checks that a request whose response the client has does not count for the limit on the
// requests at a time, also if Config.Log has not returned.
func TestHTTP2LogLimit(t *testing.T) {
	release := make(chan bool)
	addr := serveAllWith(t, func(w *wandler.ResponseWriter, r *wandler.Request) { w.Write("fine") },
		wandler.Config{Log: func(wandler.LogEntry) { <-release }})
	p := dialH2(t, addr, settings)
	for i := 0; i < 150; i++ {
		if i == 101 {
			// 100 handlers wait for Log without the lock of the connection, and one with it.
			close(release)
		}
		stream := uint64(2*i + 1)
		p.send(headers(stream, true, "GET", "/"))
		want := "data " + strconv.FormatUint(stream, 10) + " \"fine\" end"
		for got := p.next(); got != want; got = p.next() {
			if strings.HasPrefix(got, "data") || strings.HasPrefix(got, "reset") || strings.HasPrefix(got, "goaway") ||
				got == "closed" || got == "timeout" {
				t.Fatalf("request %d: %s", i, got)
			}
		}
	}
}
