package wandler_test

import (
	"bufio"
	"bytes"
	"io"
	"log"
	"net"
	"net/http"
	"os"
	"strings"
	"testing"
	"time"

	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/tcp"
)

const chunkedHead = "HTTP/1.1 200 \r\nTransfer-Encoding: chunked\r\n" + textType

// The client has a part as soon as Flush has returned, while the handler still runs.
func TestFlush(t *testing.T) {
	next := make(chan string)
	sent := make(chan bool)
	addr := serve(t, func(w *wandler.ResponseWriter, r *wandler.Request) {
		for part := range next {
			w.Write(part)
			sent <- w.Flush()
		}
	})
	conn, err := net.Dial("tcp", addr)
	if err != nil {
		t.Fatal(err)
	}
	defer conn.Close()
	conn.SetDeadline(time.Now().Add(10 * time.Second))
	io.WriteString(conn, "GET / HTTP/1.1\r\nHost: x\r\n\r\n")
	next <- "one"
	if !<-sent {
		t.Fatal("Flush returned false")
	}
	in := bufio.NewReader(conn)
	resp, err := http.ReadResponse(in, nil)
	if err != nil {
		t.Fatal(err)
	}
	if resp.ContentLength != -1 || resp.Header.Get("Date") == "" {
		t.Errorf("%v", resp)
	}
	read := func(want string) {
		t.Helper()
		got := make([]byte, len(want))
		if _, err := io.ReadFull(resp.Body, got); err != nil || string(got) != want {
			t.Errorf("got %q, %v, want %q", got, err, want)
		}
	}
	read("one")
	long := strings.Repeat("0123456789", 100_000)
	for _, part := range []string{"two", "", long, "four"} {
		next <- part
		go func() { <-sent }()
		read(part)
	}
	close(next)
	if rest, err := io.ReadAll(resp.Body); err != nil || len(rest) != 0 {
		t.Errorf("got %q, %v after the last part", rest, err)
	}
}

// What the server writes for a response in parts, byte for byte, and that the connection goes on.
func TestFlushBytes(t *testing.T) {
	addr := serve(t, func(w *wandler.ResponseWriter, r *wandler.Request) {
		switch r.Target {
		case "/parts":
			w.AddHeader("X", "y")
			w.Write("sixteen letters ")
			w.Flush()
			w.Flush() // sends nothing
			w.Write("ab")
			w.Write("c")
			w.Flush()
			w.Write("rest")
		case "/head":
			w.WriteHeader(404)
			w.Flush()
		case "/none":
			w.WriteHeader(204)
			w.Flush()
		default:
			echo(w, r)
		}
	})
	parts := "10\r\nsixteen letters \r\n3\r\nabc\r\n4\r\nrest\r\n0\r\n\r\n"
	head := "HTTP/1.1 200 \r\nTransfer-Encoding: chunked\r\nx: y\r\n" + textType
	for _, test := range []struct{ request, want string }{
		{"GET /parts HTTP/1.1\r\nHost: x\r\n\r\n", head + "\r\n" + parts},
		{"GET /head HTTP/1.1\r\nHost: x\r\n\r\n",
			strings.Replace(chunkedHead, "200", "404", 1) + "\r\n0\r\n\r\n"},
		// no parts: HEAD, and a status without a body
		{"HEAD /parts HTTP/1.1\r\nHost: x\r\n\r\n",
			"HTTP/1.1 200 \r\nContent-Length: 23\r\nx: y\r\n" + textType + "\r\n"},
		{"GET /none HTTP/1.1\r\nHost: x\r\n\r\n", "HTTP/1.1 204 \r\n\r\n"},
	} {
		if got := talk(t, addr, test.request+test.request+last); got != test.want+test.want+lastResponse {
			t.Errorf("%q: got %q", test.request, got)
		}
	}
	// the client asks the server to close
	got := talk(t, addr, "GET /parts HTTP/1.1\r\nHost: x\r\nConnection: close\r\n\r\n")
	if want := head + "Connection: close\r\n\r\n" + parts; got != want {
		t.Errorf("close: got %q", got)
	}
	// a client of HTTP/1.0 gets the same response in one piece
	got = talk(t, addr, "GET /parts HTTP/1.0\r\n\r\n")
	want := "HTTP/1.1 200 \r\nContent-Length: 23\r\nx: y\r\n" + textType +
		"Connection: close\r\n\r\nsixteen letters abcrest"
	if got != want {
		t.Errorf("HTTP/1.0: got %q", got)
	}
}

// Over HTTP/2 the response arrives when the handler has returned.
func TestFlushHTTP2(t *testing.T) {
	addr := serveAllWith(t, func(w *wandler.ResponseWriter, r *wandler.Request) {
		w.Write("one ")
		if !w.Flush() {
			t.Error("Flush returned false")
		}
		w.Write("two")
	}, wandler.Config{})
	resp, err := h2Client(t).Get("http://" + addr + "/")
	if got := bodyOf(t, resp, err); got != "one two" {
		t.Errorf("got %q", got)
	}
}

// A handler that panics after a part: the client sees that the response is not complete.
func TestFlushThenPanic(t *testing.T) {
	var logged bytes.Buffer
	log.SetOutput(&logged)
	t.Cleanup(func() { log.SetOutput(os.Stderr) })
	addr := serve(t, func(w *wandler.ResponseWriter, r *wandler.Request) {
		w.Write("part")
		w.Flush()
		if r.Target == "/header" {
			w.AddHeader("X", "y")
		}
		w.WriteHeader(500)
	})
	for _, target := range []string{"/", "/header"} {
		got := talk(t, addr, "GET "+target+" HTTP/1.1\r\nHost: x\r\n\r\n"+last)
		if want := chunkedHead + "\r\n4\r\npart\r\n"; got != want {
			t.Errorf("got %q", got)
		}
	}
	resp, err := http.Get("http://" + addr + "/")
	if err != nil {
		t.Fatal(err)
	}
	defer resp.Body.Close()
	if body, err := io.ReadAll(resp.Body); err == nil || string(body) != "part" {
		t.Errorf("got %q, %v", body, err)
	}
	log.SetOutput(os.Stderr)
	for _, s := range []string{"WriteHeader after Flush", "AddHeader after Flush"} {
		if !strings.Contains(logged.String(), s) {
			t.Errorf("the log does not contain %q", s)
		}
	}
}

// Flush returns false when the client has gone, and then the handler can end.
func TestFlushClientGone(t *testing.T) {
	ended := make(chan bool)
	addr := serve(t, func(w *wandler.ResponseWriter, r *wandler.Request) {
		for range 100_000 {
			w.Write(strings.Repeat("x", 1000))
			if !w.Flush() {
				w.Write("nobody reads this")
				ended <- !w.Flush()
				return
			}
		}
		ended <- false
	})
	conn, err := net.Dial("tcp", addr)
	if err != nil {
		t.Fatal(err)
	}
	io.WriteString(conn, "GET / HTTP/1.1\r\nHost: x\r\n\r\n")
	conn.Read(make([]byte, 100))
	conn.Close()
	select {
	case ok := <-ended:
		if !ok {
			t.Error("Flush did not return false")
		}
	case <-time.After(20 * time.Second):
		t.Error("the handler did not end")
	}
}

// BenchmarkFlush sends a body of 1 MB in parts, and compares with net/http.
func BenchmarkFlush(b *testing.B) {
	part := strings.Repeat("x", 10_000)
	const parts = 100
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		b.Fatal(err)
	}
	go wandler.Serve(tcp.AddListener(l), wandler.HandlerFunc(
		func(w *wandler.ResponseWriter, r *wandler.Request) {
			for range parts {
				w.Write(part)
				w.Flush()
			}
		}), wandler.Config{})
	l2, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		b.Fatal(err)
	}
	defer l.Close()
	defer l2.Close()
	go http.Serve(l2, http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		for range parts {
			io.WriteString(w, part)
			w.(http.Flusher).Flush()
		}
	}))
	for name, l := range map[string]net.Listener{"wandler": l, "nethttp": l2} {
		b.Run("server="+name, func(b *testing.B) {
			b.ReportAllocs()
			b.SetBytes(int64(parts * len(part)))
			for b.Loop() {
				resp, err := http.Get("http://" + l.Addr().String())
				if err != nil {
					b.Fatal(err)
				}
				n, err := io.Copy(io.Discard, resp.Body)
				if err != nil || n != int64(parts*len(part)) {
					b.Fatal(n, err)
				}
				resp.Body.Close()
			}
		})
	}
}
