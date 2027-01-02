package wandler_test

import (
	"fmt"
	"net"
	"sync"
	"sync/atomic"
	"testing"
	"time"

	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/h2"
	"github.com/iasakura/wandler/tcp"
)

// gate is a handler that answers "/wait/..." only when the test lets it, and anything else at once.
type gate struct {
	entered chan string   // gets the target of each request that waits
	leave   chan struct{} // lets one of them go on
	running atomic.Int64
	most    atomic.Int64 // the most handlers that have run at a time
}

func newGate() *gate {
	return &gate{entered: make(chan string, 1000), leave: make(chan struct{})}
}

func (g *gate) handle(w *wandler.ResponseWriter, r *wandler.Request) {
	running := g.running.Add(1)
	defer g.running.Add(-1)
	for {
		most := g.most.Load()
		if running <= most || g.most.CompareAndSwap(most, running) {
			break
		}
	}
	if len(r.Target) >= 5 && r.Target[:5] == "/wait" {
		g.entered <- r.Target
		<-g.leave
	}
	if len(r.Body) > 100 {
		w.Write(fmt.Sprint(r.Method, " ", r.Target, " ", len(r.Body))) // fits in any window
		return
	}
	w.Write(r.Method + " " + r.Target + " " + r.Body)
}

// A handler that takes long does not keep the other requests of its connection waiting: they are
// answered while it runs, and so are the other frames of the client.
func TestHTTP2SlowHandler(t *testing.T) {
	g := newGate()
	addr := serveAllWith(t, g.handle, wandler.Config{})
	ping := h2.Encode(h2.Frame{Type: h2.PingFrame, Data: "12345678"})
	p := dialH2(t, addr, settings, headers(1, true, "GET", "/wait/a"))
	p.expect(hello, "settings ack")
	<-g.entered
	p.send(headers(3, true, "GET", "/b"))
	p.expect("head 3 200", `data 3 "GET /b " end`)
	p.send(ping)
	p.expect("ping true 12345678")
	p.send(headers(5, false, "POST", "/c"), data(5, true, "x"))
	p.expect("head 5 200", `data 5 "POST /c x" end`)
	g.leave <- struct{}{}
	p.expect("head 1 200", `data 1 "GET /wait/a " end`)
}

// The requests of one connection are handled at the same time, as many as the server lets the client
// have open.
func TestHTTP2Parallel(t *testing.T) {
	g := newGate()
	addr := serveAllWith(t, g.handle, wandler.Config{})
	p := dialH2(t, addr, settings)
	p.expect(hello, "settings ack")
	for i := range uint64(100) {
		p.send(headers(2*i+1, true, "GET", fmt.Sprint("/wait/", i)))
	}
	for range 100 {
		<-g.entered // all of them run before any of them returns
	}
	if most := g.most.Load(); most != 100 {
		t.Errorf("%d handlers have run at a time", most)
	}
	// One more is one too many.
	p.send(headers(201, true, "GET", "/"))
	p.expect("reset 201 7")
	answered := map[string]bool{}
	for range 100 {
		g.leave <- struct{}{}
		answered[p.next()] = true
		answered[p.next()] = true
	}
	for i := range uint64(100) {
		if !answered[fmt.Sprintf("head %d 200", 2*i+1)] ||
			!answered[fmt.Sprintf(`data %d "GET /wait/%d " end`, 2*i+1, i)] {
			t.Errorf("no response on stream %d", 2*i+1)
		}
	}
}

// The client of the standard library has its requests answered in the time of one, on one connection.
func TestHTTP2ParallelClient(t *testing.T) {
	const pause = 200 * time.Millisecond
	var remotes sync.Map
	addr := serveAllWith(t, func(w *wandler.ResponseWriter, r *wandler.Request) {
		remotes.Store(r.RemoteAddr, true)
		time.Sleep(pause)
		w.Write(r.Target)
	}, wandler.Config{})
	client := h2Client(t)
	response, err := client.Get("http://" + addr + "/first") // opens the connection
	bodyOf(t, response, err)
	start := time.Now()
	var group sync.WaitGroup
	for i := range 50 {
		group.Go(func() {
			target := fmt.Sprint("/", i)
			response, err := client.Get("http://" + addr + target)
			if err != nil {
				t.Error(err)
				return
			}
			if got := bodyOf(t, response, err); got != target {
				t.Errorf("the client received %q for %s", got, target)
			}
		})
	}
	group.Wait()
	if took := time.Since(start); took > 10*pause {
		t.Errorf("50 requests took %v, and one takes %v", took, pause)
	}
	connections := 0
	remotes.Range(func(any, any) bool { connections++; return true })
	if connections != 1 {
		t.Errorf("the client has used %d connections", connections)
	}
}

// When the client resets a stream whose handler runs, the handler goes on, its response is not sent,
// and the connection goes on. Such a handler still counts: a client cannot have more handlers run by
// opening streams and resetting them.
func TestHTTP2ResetWhileHandling(t *testing.T) {
	g := newGate()
	addr := serveAllWith(t, g.handle, wandler.Config{})
	ping := h2.Encode(h2.Frame{Type: h2.PingFrame, Data: "12345678"})
	p := dialH2(t, addr, settings)
	p.expect(hello, "settings ack")
	for i := range uint64(100) {
		p.send(headers(2*i+1, true, "GET", "/wait/"), rst(2*i+1))
	}
	for range 100 {
		<-g.entered
	}
	p.send(headers(201, true, "GET", "/"), ping)
	p.expect("reset 201 7", "ping true 12345678")
	for range 100 {
		g.leave <- struct{}{}
	}
	// The handlers have returned, and none of them is answered.
	for g.running.Load() > 0 {
		time.Sleep(time.Millisecond)
	}
	p.send(ping)
	p.expect("ping true 12345678")
	p.send(headers(203, true, "GET", "/d"))
	p.expect("head 203 200", `data 203 "GET /d " end`)
	if most := g.most.Load(); most > 100 {
		t.Errorf("%d handlers have run at a time", most)
	}
}

// What a client sends on a stream whose request a handler has, ends the stream, and the response is
// not sent.
func TestHTTP2DataWhileHandling(t *testing.T) {
	g := newGate()
	addr := serveAllWith(t, g.handle, wandler.Config{})
	p := dialH2(t, addr, settings, headers(1, true, "GET", "/wait/a"))
	p.expect(hello, "settings ack")
	<-g.entered
	p.send(data(1, true, "x"))
	p.expect("reset 1 5")
	g.leave <- struct{}{}
	p.send(headers(3, true, "GET", "/b"))
	p.expect("head 3 200", `data 3 "GET /b " end`)
}

// When the server stops, it waits for the handlers that run, sends their responses, and then ends
// the connection. ServeAll returns only when they have returned.
func TestHTTP2StopWhileHandling(t *testing.T) {
	g := newGate()
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	number := tcp.AddListener(l)
	returned := make(chan struct{})
	go func() {
		wandler.ServeAll(number, wandler.HandlerFunc(g.handle), wandler.Config{})
		close(returned)
	}()
	p := dialH2(t, l.Addr().String(), settings, headers(1, true, "GET", "/wait/a"))
	p.expect(hello, "settings ack")
	<-g.entered
	tcp.CloseListener(number)
	select {
	case <-returned:
		t.Fatal("ServeAll has returned while a handler runs")
	case <-time.After(50 * time.Millisecond):
	}
	g.leave <- struct{}{}
	p.expect("head 1 200", `data 1 "GET /wait/a " end`, "goaway 1 0", "closed")
	<-returned
}

// When the client is gone, ServeAll still returns only when the handlers have returned.
func TestHTTP2GoneWhileHandling(t *testing.T) {
	g := newGate()
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	number := tcp.AddListener(l)
	returned := make(chan struct{})
	go func() {
		wandler.ServeAll(number, wandler.HandlerFunc(g.handle), wandler.Config{})
		close(returned)
	}()
	p := dialH2(t, l.Addr().String(), settings, headers(1, true, "GET", "/wait/a"))
	p.expect(hello, "settings ack")
	<-g.entered
	p.conn.Close()
	tcp.CloseListener(number)
	select {
	case <-returned:
		t.Fatal("ServeAll has returned while a handler runs")
	case <-time.After(50 * time.Millisecond):
	}
	g.leave <- struct{}{}
	<-returned
}

// A handler that takes long does not keep the client from sending a large body of another request. But
// of large bodies the server takes Config.MaxLarge at a time, here one: while a handler has one, the
// client cannot send more of the next than its first window, and gets what it has used of that when the
// handler returns.
func TestHTTP2WindowsWhileHandling(t *testing.T) {
	g := newGate()
	addr := serveAllWith(t, g.handle, wandler.Config{MaxLarge: 1})
	part := string(make([]byte, 16384))
	half := func(stream uint64) string { return data(stream, false, part) + data(stream, false, part) }
	ping := h2.Encode(h2.Frame{Type: h2.PingFrame, Data: "12345678"})
	p := dialH2(t, addr, settings, headers(1, true, "GET", "/wait/a"))
	p.expect(hello, "settings ack")
	<-g.entered

	// The handler of stream 1 has a request without a body: stream 3 gets more window.
	p.send(headers(3, false, "POST", "/wait/b"), half(3))
	p.expect("window 0 32768", "window 3 32768")
	p.send(half(3))
	p.expect("window 0 32768", "window 3 32768")
	p.send(data(3, true, "x"))
	<-g.entered

	// The handler of stream 3 has a large body: stream 5 has its first window only.
	p.send(headers(5, false, "POST", "/c"), half(5))
	p.expect("window 0 32769") // with the last octet of stream 3
	p.send(data(5, false, part), ping)
	p.expect("ping true 12345678") // the server has read it all
	g.leave <- struct{}{}
	g.leave <- struct{}{}
	// The responses, in any order, and the window of stream 5 after that on stream 3.
	wanted := map[string]bool{"head 1 200": true, `data 1 "GET /wait/a " end`: true, "head 3 200": true,
		`data 3 "POST /wait/b 65537" end`: true, "window 5 49152": true}
	for range 5 {
		delete(wanted, p.next())
	}
	for frame := range wanted {
		t.Errorf("the server has not sent %s", frame)
	}
}
