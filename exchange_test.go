package wandler_test

import (
	"fmt"
	"io"
	"log"
	"net"
	"net/http"
	"os"
	"strings"
	"testing"
	"time"

	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/h2"
)

// observed starts a server, and returns its address and a function that waits for what Config.Log hears
// next. It writes an Exchange without the time.
func observed(t *testing.T, h wandler.HandlerFunc, config wandler.Config) (string, func() string) {
	heard := make(chan wandler.Exchange, 100)
	config.Log = func(e wandler.Exchange) { heard <- e }
	return serveAllWith(t, h, config), func() string {
		t.Helper()
		select {
		case e := <-heard:
			text := fmt.Sprintf("%s %s %s %d %d", e.Method, e.Path, e.Proto, e.Status, e.Bytes)
			if e.Refused {
				text += " refused"
			}
			if e.Cut {
				text += " cut"
			}
			return text
		case <-time.After(10 * time.Second):
			t.Fatal("Log hears nothing")
			return ""
		}
	}
}

func TestLog(t *testing.T) {
	log.SetOutput(io.Discard)
	defer log.SetOutput(os.Stderr)
	release := make(chan bool)
	h := func(w *wandler.ResponseWriter, r *wandler.Request) {
		r.Method = "CHANGED" // the request belongs to the handler
		path, _, _ := strings.Cut(r.Target, "?")
		switch path {
		case "/missing":
			w.WriteHeader(404)
		case "/nothing":
			w.WriteHeader(204)
		case "/panic":
			panic("for the test")
		case "/parts":
			w.Write("one")
			w.Flush()
			w.Write("two")
			w.Flush()
			w.Flush()
		case "/half":
			w.Write("one")
			w.Flush()
			panic("for the test")
		case "/wait":
			<-release
		case "/large":
			w.Write(strings.Repeat("a", 1<<20))
			return
		}
		w.Write("hello")
	}
	config := wandler.Config{MaxHead: 2000, MaxBody: 10}
	addr, heard := observed(t, h, config)
	expect := func(want string) {
		t.Helper()
		if got := heard(); got != want {
			t.Errorf("Log hears %q, want %q", got, want)
		}
	}
	first := &http.Client{Transport: &http.Transport{}}
	for _, c := range []struct {
		proto  string
		client *http.Client
	}{{"HTTP/1.1", first}, {"HTTP/2.0", h2Client(t)}} {
		get := func(method, path, body string) {
			req, err := http.NewRequest(method, "http://"+addr+path, strings.NewReader(body))
			if err != nil {
				t.Fatal(err)
			}
			if resp, err := c.client.Do(req); err == nil {
				io.Copy(io.Discard, resp.Body)
				resp.Body.Close()
			}
		}
		get("GET", "/a?token=secret?b", "")
		expect("GET /a " + c.proto + " 200 5")
		get("HEAD", "/a", "")
		expect("HEAD /a " + c.proto + " 200 0")
		get("POST", "/missing", "x")
		expect("POST /missing " + c.proto + " 404 5")
		get("GET", "/nothing", "")
		expect("GET /nothing " + c.proto + " 204 0")
		get("GET", "/panic", "")
		expect("GET /panic " + c.proto + " 500 22")
		get("GET", "/large", "")
		expect("GET /large " + c.proto + " 200 1048576")
		get("GET", "/parts", "")
		expect("GET /parts " + c.proto + " 200 11")
		get("GET", "/half", "")
		if c.proto == "HTTP/1.1" {
			expect("GET /half HTTP/1.1 200 3 cut")
		} else {
			expect("GET /half HTTP/2.0 500 22") // Flush does not send yet over HTTP/2
		}
		refused := "  "
		if c.proto == "HTTP/2.0" {
			refused += c.proto
		}
		get("POST", "/", strings.Repeat("x", 11))
		expect(refused + " 413 18 refused")
		get("GET", "/"+strings.Repeat("a", 2500), "")
		expect(refused + " 431 32 refused")
	}

	// HTTP/1.0, and what is not a request.
	for _, c := range [][2]string{
		{"GET /a HTTP/1.0\r\n\r\n", "GET /a HTTP/1.0 200 5"}, {"?\r\n\r\n", "   400 12 refused"},
	} {
		conn, err := net.Dial("tcp", addr)
		if err != nil {
			t.Fatal(err)
		}
		io.WriteString(conn, c[0])
		expect(c[1])
		conn.Close()
	}

	// The client resets a stream while its handler runs, and while a response waits for its window, and
	// closes the connection when another response waits.
	ping := h2.Encode(h2.Frame{Type: h2.PingFrame, Data: "12345678"})
	p := dialH2(t, addr, settings, headers(1, true, "GET", "/wait"), headers(3, true, "GET", "/large"))
	for p.next() != "head 3 200" {
	}
	p.send(rst(3))
	expect("GET /large HTTP/2.0 200 65535 cut")
	p.send(rst(1), ping)
	for p.next() != "ping true 12345678" {
	}
	release <- true
	expect("GET /wait HTTP/2.0 200 0 cut")
	p.send(window(0, 1000), headers(5, true, "GET", "/large"))
	for !strings.HasPrefix(p.next(), "data 5") {
	}
	p.conn.Close()
	expect("GET /large HTTP/2.0 200 1000 cut")
}

// The times that Log hears are those of the handlers.
func TestLogTime(t *testing.T) {
	heard := make(chan uint64, 2)
	h := func(w *wandler.ResponseWriter, r *wandler.Request) { time.Sleep(30 * time.Millisecond) }
	addr := serveAllWith(t, h, wandler.Config{Log: func(e wandler.Exchange) { heard <- e.Nanos }})
	for _, client := range []*http.Client{http.DefaultClient, h2Client(t)} {
		start := time.Now()
		resp, err := client.Get("http://" + addr)
		if err != nil {
			t.Fatal(err)
		}
		resp.Body.Close()
		if got := time.Duration(<-heard); got < 30*time.Millisecond || got > time.Since(start) {
			t.Errorf("%v of %v", got, time.Since(start))
		}
	}
}
