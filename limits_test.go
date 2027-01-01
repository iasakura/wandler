package wandler

import (
	"fmt"
	"io"
	"net"
	"strings"
	"testing"
	"testing/synctest"
	"time"

	"github.com/iasakura/wandler/tcp"
)

// pipes is a listener for connections in memory. The tests here run inside synctest.Test, where the
// time is that of the test and passes only while every goroutine waits.
type pipes struct {
	accept chan net.Conn
	closed chan struct{}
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

// serve starts a server for h with this Config. It returns its listener, a function that closes the
// listener, and a channel that is closed when Serve returns.
func serve(config Config, h HandlerFunc) (p *pipes, stop func(), returned chan struct{}) {
	p = &pipes{make(chan net.Conn), make(chan struct{})}
	n := tcp.AddListener(p)
	returned = make(chan struct{})
	go func() { Serve(n, h, config); close(returned) }()
	return p, func() { tcp.CloseListener(n) }, returned
}

// Servers with the default limits, and with others.
var configs = []Config{{}, {MaxConns: 10, RequestSeconds: 7}}

// requestTime is how long a client with this Config may take to send a request.
func requestTime(config Config) time.Duration {
	return time.Duration(config.withDefaults().RequestSeconds) * time.Second
}

// forEachConfig runs a test for each of the configs, with a time of its own.
func forEachConfig(t *testing.T, test func(t *testing.T, config Config)) {
	for _, config := range configs {
		t.Run(fmt.Sprintf("%+v", config), func(t *testing.T) {
			synctest.Test(t, func(t *testing.T) { test(t, config) })
		})
	}
}

const request = "GET / HTTP/1.1\r\nHost: a\r\n\r\n"

// sendSlowly sends data one byte after another, for this long.
func sendSlowly(c net.Conn, data string, takes time.Duration) error {
	for i := range len(data) {
		if _, err := c.Write([]byte{data[i]}); err != nil {
			return err
		}
		time.Sleep(takes / time.Duration(len(data)))
	}
	return nil
}

// A client that sends a byte now and then, and never a whole request, is disconnected.
func TestRequestDeadline(t *testing.T) {
	forEachConfig(t, func(t *testing.T, config Config) {
		limit := requestTime(config)
		p, stop, returned := serve(config, func(w *ResponseWriter, r *Request) { t.Error("the handler was called") })
		start := time.Now()
		c := p.dial()
		sent := make(chan error)
		go func() { sent <- sendSlowly(c, "GET / HTTP/1.1\r\nX: "+strings.Repeat("a", 1000), time.Hour) }()
		if got, err := io.ReadAll(c); len(got) != 0 || err != nil {
			t.Errorf("the client received %q, %v", got, err)
		}
		if d := time.Since(start); d != limit {
			t.Errorf("disconnected after %v, not %v", d, limit)
		}
		if err := <-sent; err == nil {
			t.Error("the server took the whole request")
		}
		stop()
		<-returned
	})
}

// Each request has its own time, which does not pass while a handler runs.
func TestRequestDeadlineStartsAgain(t *testing.T) {
	forEachConfig(t, func(t *testing.T, config Config) {
		limit := requestTime(config)
		p, stop, returned := serve(config, func(w *ResponseWriter, r *Request) {
			time.Sleep(2 * limit)
			w.Write("ok")
		})
		c := p.dial()
		head, body := renderResponse(200, nil, "ok", false, false, dateLine(0))
		answer := make([]byte, len(head)+len(body))
		for i := range 3 {
			// the second request begins in the same packet as the end of the first
			data, rest := request, ""
			if i == 0 {
				rest = "GET"
			} else if i == 1 {
				data = data[len("GET"):]
			}
			if err := sendSlowly(c, data[:len(data)-1], limit*3/4); err != nil {
				t.Fatalf("request %d: %v", i, err)
			}
			if _, err := io.WriteString(c, data[len(data)-1:]+rest); err != nil {
				t.Fatalf("request %d: %v", i, err)
			}
			if _, err := io.ReadFull(c, answer); err != nil || !strings.HasSuffix(string(answer), "ok") {
				t.Fatalf("response %d: %q, %v", i, answer, err)
			}
		}
		stop()
		<-returned
	})
}

// full starts a server and opens as many connections as it allows. None of them sends anything.
func full(config Config) (p *pipes, clients []net.Conn, stop func(), returned chan struct{}) {
	p, stop, returned = serve(config, func(w *ResponseWriter, r *Request) { w.Write("ok") })
	for range config.withDefaults().MaxConns {
		clients = append(clients, p.dial())
	}
	return p, clients, stop, returned
}

// When too many connections are open, the next client waits until one ends. Then it is served.
func TestTooManyConnections(t *testing.T) {
	forEachConfig(t, func(t *testing.T, config Config) {
		p, clients, stop, returned := full(config)
		var late net.Conn
		go func() { late = p.dial() }()
		synctest.Wait()
		if late != nil {
			t.Fatalf("connection %d was accepted", len(clients)+1)
		}
		clients[7].Close()
		synctest.Wait()
		if late == nil {
			t.Fatal("there is room, but the client still waits")
		}
		io.WriteString(late, request)
		if _, err := io.ReadFull(late, make([]byte, 12)); err != nil {
			t.Error(err)
		}
		late.Close()
		stop()
		<-returned
	})
}

// A server with too many connections stops as any other: at once if they are idle, and when the
// requests that are arriving have had their time if not.
func TestStopWhileFull(t *testing.T) {
	forEachConfig(t, func(t *testing.T, config Config) {
		limit := requestTime(config)
		for _, slow := range []bool{false, true} {
			_, clients, stop, returned := full(config)
			start, want := time.Now(), time.Duration(0)
			sent := make(chan error, 1)
			if slow {
				go func() { sent <- sendSlowly(clients[0], request, 2*limit) }()
				want = limit
			} else {
				sent <- nil
			}
			synctest.Wait()
			stop()
			<-returned
			if d := time.Since(start); d != want {
				t.Errorf("slow = %v: Serve returned after %v, not %v", slow, d, want)
			}
			<-sent
		}
	})
}

// Clients that do not close their connections delay the end of Serve by half a second in all, and only
// if they have just got a response. A server whose connections are idle stops at once.
func TestStopWithClientsThatStay(t *testing.T) {
	const handling, clients = time.Second, 5
	for _, busy := range []bool{false, true} {
		synctest.Test(t, func(t *testing.T) {
			p, stop, returned := serve(Config{}, func(w *ResponseWriter, r *Request) {
				time.Sleep(handling)
				w.Write("ok")
			})
			var open []net.Conn
			for range clients {
				c := p.dialHalves()
				open = append(open, c)
				io.WriteString(c, request)
				go io.Copy(io.Discard, c)
			}
			if !busy {
				time.Sleep(2 * handling)
			}
			synctest.Wait()
			start, want := time.Now(), time.Duration(0)
			if busy {
				want = handling + time.Second/2
			}
			stop()
			<-returned
			if d := time.Since(start); d != want {
				t.Errorf("busy = %v: Serve returned after %v, not %v", busy, d, want)
			}
			for _, c := range open {
				c.Close()
			}
		})
	}
}
