package wandler_test

import (
	"bytes"
	"fmt"
	"io"
	"log"
	"net"
	"net/http"
	"os"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/h2"
	"github.com/iasakura/wandler/tcp"
)

// parts is a handler that sends what the test says. Requests for other targets than /parts are
// answered at once.
type parts struct {
	next chan string // what the handler writes and flushes; it returns when next is closed
	sent chan bool   // what Flush has returned
}

func newParts() *parts { return &parts{make(chan string), make(chan bool, 100)} }

func (p *parts) handle(w *wandler.ResponseWriter, r *wandler.Request) {
	if r.Target != "/parts" {
		w.Write("fine")
		return
	}
	for part := range p.next {
		if part == "panic" {
			panic("on purpose")
		}
		w.Write(part)
		p.sent <- w.Flush()
	}
}

func (p *parts) expect(t *testing.T, want bool) {
	t.Helper()
	select {
	case got := <-p.sent:
		if got != want {
			t.Fatalf("Flush has returned %v", got)
		}
	case <-time.After(8 * time.Second):
		t.Fatal("Flush does not return")
	}
}

// waits checks that Flush has not returned.
func (p *parts) waits(t *testing.T) {
	t.Helper()
	select {
	case got := <-p.sent:
		t.Fatalf("Flush has returned %v, and the part has not left", got)
	case <-time.After(50 * time.Millisecond):
	}
}

const ping8 = "ping true 12345678"

func pingFrame() string { return h2.Encode(h2.Frame{Type: h2.PingFrame, Data: "12345678"}) }

// The client has a part as soon as Flush has returned, and the response ends when the handler returns.
func TestHTTP2Flush(t *testing.T) {
	h := newParts()
	p := dialH2(t, serveAllWith(t, h.handle, wandler.Config{}), settings, headers(1, true, "GET", "/parts"))
	p.expect(hello, grown, "settings ack")
	h.next <- "" // the head alone
	h.expect(t, true)
	p.expect("head 1 200")
	h.next <- "one"
	h.expect(t, true)
	p.expect(`data 1 "one"`)
	h.next <- "" // nothing
	h.expect(t, true)
	h.next <- "two"
	h.expect(t, true)
	p.expect(`data 1 "two"`)
	// The other streams go on meanwhile.
	p.send(headers(3, true, "GET", "/"))
	p.expect("head 3 200", `data 3 "fine" end`)
	close(h.next)
	p.expect(`data 1 "" end`)
	p.send(pingFrame())
	p.expect(ping8)
}

// What the handler has written after the last Flush ends the response.
func TestHTTP2FlushRest(t *testing.T) {
	addr := serveAllWith(t, func(w *wandler.ResponseWriter, r *wandler.Request) {
		w.WriteHeader(201)
		w.Write("one")
		w.Flush()
		w.Write("two")
	}, wandler.Config{})
	p := dialH2(t, addr, settings, headers(1, true, "GET", "/"), headers(3, true, "HEAD", "/"))
	p.expect(hello, grown, "settings ack")
	got := []string{p.next(), p.next(), p.next(), p.next()}
	all := strings.Join(got, ", ")
	// a HEAD request is answered when the handler returns
	all = strings.Replace(strings.TrimPrefix(all, "head 3 201 end, "), ", head 3 201 end", "", 1)
	if all != `head 1 201, data 1 "one", data 1 "two" end` {
		t.Errorf("the server has sent %s", all)
	}
}

// Flush waits while the windows of the client are too small, and the connection goes on meanwhile.
func TestHTTP2FlushWindow(t *testing.T) {
	h := newParts()
	p := dialH2(t, serveAllWith(t, h.handle, wandler.Config{}), setting(4, 3),
		headers(1, true, "GET", "/parts"))
	p.expect(hello, grown, "settings ack")
	h.next <- "abcdefgh"
	p.expect("head 1 200", `data 1 "abc"`)
	h.waits(t)
	p.send(headers(3, true, "GET", "/"))
	p.expect("head 3 200", `data 3 "fin"`)
	p.send(window(3, 1))
	p.expect(`data 3 "e" end`)
	h.waits(t)
	p.send(window(1, 2))
	p.expect(`data 1 "de"`)
	h.waits(t)
	p.send(setting(4, 100)) // the windows of all streams grow
	p.expect("settings ack", `data 1 "fgh"`)
	h.expect(t, true)
	// The client makes the window smaller than what was sent. Then the response can still end.
	p.send(setting(4, 0))
	p.expect("settings ack")
	close(h.next)
	p.expect(`data 1 "" end`)
}

// Flush returns false when the client has reset the stream, and the connection goes on.
func TestHTTP2FlushReset(t *testing.T) {
	h := newParts()
	p := dialH2(t, serveAllWith(t, h.handle, wandler.Config{}), setting(4, 3),
		headers(1, true, "GET", "/parts"))
	p.expect(hello, grown, "settings ack")
	h.next <- "abcd"
	p.expect("head 1 200", `data 1 "abc"`)
	h.waits(t)
	p.send(rst(1))
	h.expect(t, false)
	h.next <- "more"
	h.expect(t, false)
	close(h.next)
	p.send(setting(4, 100), headers(3, true, "GET", "/"))
	p.expect("settings ack", "head 3 200", `data 3 "fine" end`)
}

// Flush returns false when the client is gone, also if it waits.
func TestHTTP2FlushGone(t *testing.T) {
	h := newParts()
	p := dialH2(t, serveAllWith(t, h.handle, wandler.Config{}), setting(4, 3),
		headers(1, true, "GET", "/parts"))
	p.expect(hello, grown, "settings ack")
	h.next <- "abcd"
	p.expect("head 1 200", `data 1 "abc"`)
	h.waits(t)
	p.conn.Close()
	h.expect(t, false)
	h.next <- "more"
	h.expect(t, false)
	close(h.next)
}

// A client that lets nothing leave cannot keep ServeAll from returning when the server stops.
func TestHTTP2FlushStop(t *testing.T) {
	t.Parallel()
	h := newParts()
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	number := tcp.AddListener(l)
	returned := make(chan struct{})
	go func() {
		wandler.ServeAll(number, wandler.HandlerFunc(h.handle), wandler.Config{RequestSeconds: 1})
		close(returned)
	}()
	p := dialH2(t, l.Addr().String(), setting(4, 3), headers(1, true, "GET", "/parts"))
	p.expect(hello, grown, "settings ack")
	h.next <- "abcd"
	p.expect("head 1 200", `data 1 "abc"`)
	tcp.CloseListener(number)
	h.expect(t, false)
	p.expect("reset 1 2")
	close(h.next)
	select {
	case <-returned:
	case <-time.After(8 * time.Second):
		t.Fatal("ServeAll does not return")
	}
}

// A client that lets nothing leave cannot hold a handler for ever, whatever else it sends. One that
// is slow can take its time.
func TestHTTP2FlushStalled(t *testing.T) {
	t.Parallel()
	h := newParts()
	p := dialH2(t, serveAllWith(t, h.handle, wandler.Config{}), setting(4, 0),
		headers(1, true, "GET", "/parts"))
	p.expect(hello, grown, "settings ack")
	h.next <- "abcdef"
	p.expect("head 1 200")
	for _, part := range []string{"a", "b", "c", "d", "e"} {
		time.Sleep(700 * time.Millisecond) // together longer than the limit
		p.send(pingFrame(), window(1, 1))
		p.expect(ping8, fmt.Sprintf("data 1 %q", part))
	}
	h.waits(t)
	last := ""
	for begin := time.Now(); last != "reset 1 2"; last = p.next() {
		if time.Since(begin) > 6*time.Second {
			t.Fatal("the server does not end the stream")
		}
		p.send(pingFrame())
		time.Sleep(20 * time.Millisecond)
	}
	h.expect(t, false)
	h.next <- "more"
	h.expect(t, false)
	close(h.next)
	p.send(setting(4, 100), headers(3, true, "GET", "/"))
	for got := p.next(); got != `data 3 "fine" end`; got = p.next() {
		if got == "closed" || got == "timeout" || strings.HasPrefix(got, "goaway") {
			t.Fatalf("the connection has ended: %s", got)
		}
	}
}

// A handler that panics after a part: the client sees that the response is not complete, and the
// connection goes on.
func TestHTTP2FlushThenPanic(t *testing.T) {
	log.SetOutput(io.Discard)
	t.Cleanup(func() { log.SetOutput(os.Stderr) })
	h := newParts()
	p := dialH2(t, serveAllWith(t, h.handle, wandler.Config{}), settings, headers(1, true, "GET", "/parts"))
	p.expect(hello, grown, "settings ack")
	h.next <- "part"
	h.expect(t, true)
	p.expect("head 1 200", `data 1 "part"`)
	h.next <- "panic"
	p.expect("reset 1 2")
	p.send(headers(3, true, "GET", "/"))
	p.expect("head 3 200", `data 3 "fine" end`)
}

// A client of the standard library reads long responses on many streams at a time.
func TestHTTP2FlushClient(t *testing.T) {
	part := strings.Repeat("0123456789", 7000) // more than a window
	addr := serveAllWith(t, func(w *wandler.ResponseWriter, r *wandler.Request) {
		for i := range 10 {
			w.Write(fmt.Sprint(r.Target, i, part))
			if !w.Flush() {
				t.Errorf("%s: Flush returned false", r.Target)
			}
		}
		w.Write("end")
	}, wandler.Config{})
	client := h2Client(t)
	var group sync.WaitGroup
	for stream := range 20 {
		group.Go(func() {
			path := fmt.Sprint("/", stream)
			response, err := client.Get("http://" + addr + path)
			if err != nil {
				t.Error(err)
				return
			}
			defer response.Body.Close()
			var want bytes.Buffer
			for i := range 10 {
				fmt.Fprint(&want, path, i, part)
			}
			want.WriteString("end")
			got, err := io.ReadAll(response.Body)
			if err != nil || !bytes.Equal(got, want.Bytes()) || response.ContentLength != -1 {
				t.Errorf("%s: %d of %d bytes, %v, length %d", path, len(got), want.Len(), err,
					response.ContentLength)
			}
		})
	}
	group.Wait()
}

// BenchmarkHTTP2Flush sends a body of 1 MB in parts of 1000 bytes, and compares with net/http.
func BenchmarkHTTP2Flush(b *testing.B) {
	part := strings.Repeat("x", 1000)
	run := func(b *testing.B, addr string) {
		var protocols http.Protocols
		protocols.SetUnencryptedHTTP2(true)
		transport := &http.Transport{Protocols: &protocols}
		defer transport.CloseIdleConnections()
		client := &http.Client{Transport: transport}
		b.SetBytes(1_000_000)
		for b.Loop() {
			response, err := client.Get("http://" + addr + "/")
			if err != nil {
				b.Fatal(err)
			}
			n, err := io.Copy(io.Discard, response.Body)
			if err != nil || n != 1_000_000 {
				b.Fatalf("%d bytes, %v", n, err)
			}
			response.Body.Close()
		}
	}
	b.Run("wandler", func(b *testing.B) {
		l, err := net.Listen("tcp", "127.0.0.1:0")
		if err != nil {
			b.Fatal(err)
		}
		number := tcp.AddListener(l)
		defer tcp.CloseListener(number)
		go wandler.ServeAll(number, wandler.HandlerFunc(func(w *wandler.ResponseWriter, r *wandler.Request) {
			for range 1000 {
				w.Write(part)
				w.Flush()
			}
		}), wandler.Config{})
		run(b, l.Addr().String())
	})
	b.Run("net/http", func(b *testing.B) {
		l, err := net.Listen("tcp", "127.0.0.1:0")
		if err != nil {
			b.Fatal(err)
		}
		var protocols http.Protocols
		protocols.SetUnencryptedHTTP2(true)
		server := &http.Server{Protocols: &protocols,
			Handler: http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
				for range 1000 {
					io.WriteString(w, part)
					w.(http.Flusher).Flush()
				}
			})}
		defer server.Close()
		go server.Serve(l)
		run(b, l.Addr().String())
	})
}
