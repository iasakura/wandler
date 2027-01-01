package wandler_test

import (
	"io"
	"net"
	"net/http"
	"runtime"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"

	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/tcp"
)

// stoppable starts a server for h. It returns its address, a function that closes the listener, and a
// channel that is closed when Serve returns.
func stoppable(t *testing.T, h wandler.HandlerFunc) (addr string, stop func(), returned chan struct{}) {
	t.Helper()
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	n := tcp.AddListener(l)
	returned = make(chan struct{})
	go func() { wandler.Serve(n, h, wandler.Config{}); close(returned) }()
	return l.Addr().String(), func() { tcp.CloseListener(n) }, returned
}

// client is one end of a connection. Its operations fail the test after a while.
type client struct {
	t *testing.T
	net.Conn
}

func connect(t *testing.T, addr string) client {
	t.Helper()
	c, err := net.Dial("tcp", addr)
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { c.Close() })
	c.SetDeadline(time.Now().Add(10 * time.Second))
	return client{t, c}
}

func (c client) send(s string) {
	c.t.Helper()
	if _, err := io.WriteString(c, s); err != nil {
		c.t.Fatal(err)
	}
}

// expect reads want with a date in each response, and then the end of the connection if last is true.
func (c client) expect(want string, last bool) {
	c.t.Helper()
	const date = "\r\nDate: Sun, 06 Nov 1994 08:49:37 GMT"
	got := make([]byte, len(want)+strings.Count(want, "HTTP/1.1 ")*len(date))
	if n, err := io.ReadFull(c, got); err != nil || undated(c.t, string(got)) != want {
		c.t.Fatalf("got %q, %v, not %q", got[:n], err, want)
	}
	if last {
		if rest, err := io.ReadAll(c); err != nil || len(rest) > 0 {
			c.t.Fatalf("after %q: %q, %v", want, rest, err)
		}
	}
}

func isDone(done chan struct{}, wait time.Duration) bool {
	select {
	case <-done:
		return true
	case <-time.After(wait):
		return false
	}
}

const (
	closing = "HTTP/1.1 200 \r\nContent-Length: 7\r\n" + textType + "Connection: close\r\n\r\n"
	open    = "HTTP/1.1 200 \r\nContent-Length: 7\r\n" + textType + "\r\n"
)

// Serve closes the connections that wait for a request at once, answers the requests that have
// arrived in part or in full, and then returns.
func TestStop(t *testing.T) {
	var calls atomic.Int32
	release := make(chan struct{})
	addr, stop, returned := stoppable(t, func(w *wandler.ResponseWriter, r *wandler.Request) {
		calls.Add(1)
		if strings.HasPrefix(r.Target, "/w") {
			<-release
		}
		echo(w, r)
	})

	silent := connect(t, addr)
	idle := connect(t, addr)
	idle.send("GET /1 HTTP/1.1\r\nHost: x\r\n\r\n")
	idle.expect(open+"GET /1 ", false)
	partial := connect(t, addr)
	partial.send("GET /1 HTTP/1.1\r\nHost: x\r\n\r\nGET /2 HTTP/1.1\r\nHo")
	partial.expect(open+"GET /1 ", false)
	handled := connect(t, addr)
	handled.send("GET /w HTTP/1.1\r\nHost: x\r\n\r\n")
	pipelined := connect(t, addr)
	pipelined.send("GET /w HTTP/1.1\r\nHost: x\r\n\r\nGET /3 HTTP/1.1\r\nHost: x\r\n\r\n")
	for calls.Load() < 4 {
		time.Sleep(time.Millisecond)
	}
	time.Sleep(20 * time.Millisecond) // the server waits for the rest of the partial request

	stop()
	silent.expect("", true)
	idle.expect("", true)
	if c, err := net.Dial("tcp", addr); err == nil {
		c.Close()
		t.Error("the server accepts a connection after the listener was closed")
	}
	if isDone(returned, 50*time.Millisecond) {
		t.Fatal("Serve returned before the requests were answered")
	}
	partial.send("st: x\r\n\r\n")
	partial.expect(closing+"GET /2 ", true)
	if isDone(returned, 50*time.Millisecond) {
		t.Fatal("Serve returned while a handler runs")
	}
	close(release)
	handled.expect(closing+"GET /w ", true)
	pipelined.expect(closing+"GET /w ", true)
	if !isDone(returned, 10*time.Second) {
		t.Fatal("Serve did not return")
	}
	if n := calls.Load(); n != 5 {
		t.Errorf("%d calls of the handler", n)
	}
}

// A connection leaves the server when its handler panics or ends the goroutine, so Serve returns.
func TestStopAfterHandlerFails(t *testing.T) {
	addr, stop, returned := stoppable(t, func(w *wandler.ResponseWriter, r *wandler.Request) {
		runtime.Goexit()
	})
	c := connect(t, addr)
	c.send(last)
	c.expect("", true)
	stop()
	if !isDone(returned, 10*time.Second) {
		t.Fatal("Serve did not return")
	}
}

// If the server stops while clients send requests, each request that a handler gets is answered, and
// no handler is called after Serve returns.
func TestStopUnderLoad(t *testing.T) {
	for range 20 {
		var calls, answers atomic.Int32
		var stopped atomic.Bool
		addr, stop, returned := stoppable(t, func(w *wandler.ResponseWriter, r *wandler.Request) {
			if stopped.Load() {
				t.Error("a handler was called after Serve returned")
			}
			calls.Add(1)
			echo(w, r)
		})
		transport := &http.Transport{MaxIdleConnsPerHost: 16}
		client := &http.Client{Transport: transport, Timeout: 10 * time.Second}
		var wg sync.WaitGroup
		for range 16 {
			wg.Go(func() {
				for {
					// The client does not send a POST again.
					resp, err := client.Post("http://"+addr+"/", "text/plain", strings.NewReader("hello"))
					if err != nil {
						return
					}
					body, err := io.ReadAll(resp.Body)
					resp.Body.Close()
					if err != nil || string(body) != "POST / hello" {
						t.Errorf("%q, %v", body, err)
					}
					answers.Add(1)
				}
			})
		}
		for calls.Load() < 200 {
			time.Sleep(100 * time.Microsecond)
		}
		stop()
		if !isDone(returned, 10*time.Second) {
			t.Fatal("Serve did not return")
		}
		stopped.Store(true)
		wg.Wait()
		transport.CloseIdleConnections()
		if calls.Load() != answers.Load() {
			t.Errorf("%d calls of the handler, but %d answers", calls.Load(), answers.Load())
		}
	}
}
