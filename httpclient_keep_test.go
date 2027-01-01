package wandler

import (
	"bufio"
	"fmt"
	"io"
	"net"
	"net/http"
	"net/http/httptest"
	"slices"
	"strings"
	"sync"
	"sync/atomic"
	"testing"

	"github.com/iasakura/wandler/tcp"
)

// Requests to the same address use one connection, one after the other, unless the server closes it.
func TestAskKeeps(t *testing.T) {
	s := httptest.NewUnstartedServer(nil)
	testAskKeeps(t, s, s.Start, AskConfig{})
}

// testAskKeeps is TestAskKeeps with the server s, which is not started.
func testAskKeeps(t *testing.T, s *httptest.Server, start func(), config AskConfig) {
	var connections atomic.Int64
	s.Config.ConnState = func(_ net.Conn, state http.ConnState) {
		if state == http.StateNew {
			connections.Add(1)
		}
	}
	s.Config.Handler = http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		w.Header()["Content-Type"] = nil
		switch r.URL.Path {
		case "/chunked":
			w.(http.Flusher).Flush()
		case "/nothing":
			w.WriteHeader(204)
			return
		case "/close":
			w.Header().Set("Connection", "close")
		}
		body, _ := io.ReadAll(r.Body)
		fmt.Fprintf(w, "%s %s %s", r.Method, r.URL.Path, body)
	})
	start()
	defer s.Close()
	ask := func(method string, target string, want string) {
		t.Helper()
		r := &Request{Method: method, Target: target}
		if method == "POST" {
			r.Body = "body"
		}
		if got := show(Ask(address(s), r, config)); got != want {
			t.Errorf("%s %s: %s, not %s", method, target, got, want)
		}
	}
	for range 3 {
		ask("GET", "/length", `200 "GET /length "`)
		ask("POST", "/length", `200 "POST /length body"`)
		ask("GET", "/chunked", `200 "GET /chunked "`)
		ask("HEAD", "/length", `200 ""`)
		ask("DELETE", "/nothing", `204 ""`)
	}
	if n := connections.Load(); n != 1 {
		t.Errorf("%d connections, not 1", n)
	}
	for range 3 {
		ask("GET", "/close", `200 "GET /close "`)
	}
	if n := connections.Load(); n != 3 {
		t.Errorf("%d connections, not 3", n)
	}
}

// What a response has to be for its connection to be used again.
func TestAnswerOpen(t *testing.T) {
	const ok, two = "HTTP/1.1 200 OK\r\n", "Content-Length: 2\r\n"
	for _, c := range []struct {
		method string
		answer string
		open   bool
	}{
		{"GET", ok + two + "\r\nab", true},
		{"GET", ok + two + "\r\nabc", false},
		{"GET", ok + two + "\r\nabHTTP/1.1 200 OK\r\n\r\n", false},
		{"GET", ok + "Content-Length: 0\r\n\r\n", true},
		{"GET", ok + "Transfer-Encoding: chunked\r\n\r\n2\r\nab\r\n0\r\nA: b\r\n\r\n", true},
		{"GET", ok + "Transfer-Encoding: chunked\r\n\r\n2\r\nab\r\n0\r\n\r\n\r\n", false},
		{"GET", "HTTP/1.1 204 No Content\r\n\r\n", true},
		{"GET", "HTTP/1.1 204 No Content\r\n" + two + "\r\nab", false},
		{"GET", "HTTP/1.1 304 Not Modified\r\n" + two + "\r\n", true},
		{"HEAD", ok + two + "\r\n", true},
		{"HEAD", ok + two + "\r\nab", false},
		{"GET", "HTTP/1.1 103 Early Hints\r\nConnection: close\r\n\r\n" + ok + two + "\r\nab", true},
		{"GET", "HTTP/1.0 200 OK\r\n" + two + "\r\nab", false},
		{"GET", "HTTP/1.0 200 OK\r\nConnection: keep-alive\r\n" + two + "\r\nab", false},
		{"GET", ok + two + "Connection: Keep-Alive\r\n\r\nab", true},
		{"GET", ok + two + "connection: Close\r\n\r\nab", false},
		{"GET", ok + two + "Connection: keep-alive, close\r\n\r\nab", false},
		{"GET", ok + two + "Connection: keep-alive\r\nConnection: close\r\n\r\nab", false},
		{"GET", ok + two + "Connection: x\r\n\r\nab", false},
	} {
		ours, theirs := net.Pipe()
		go io.WriteString(theirs, c.answer)
		number := tcp.AddDialed(ours)
		response, open, ok := (&answerReader{conn: number}).readAnswer(c.method, AskConfig{}.withDefaults())
		if !ok || open != c.open {
			t.Errorf("%s: %q: %s, open = %v", c.method, c.answer, show(response, ok), open)
		}
		tcp.CloseDialed(number)
		theirs.Close()
	}
	// A body that ends with the connection, also if it is empty.
	for _, body := range []string{"", "ab"} {
		ours, theirs := net.Pipe()
		go func() { io.WriteString(theirs, ok+"\r\n"+body); theirs.Close() }()
		number := tcp.AddDialed(ours)
		response, open, ok := (&answerReader{conn: number}).readAnswer("GET", AskConfig{}.withDefaults())
		if !ok || response.Body != body || open {
			t.Errorf("%q until the end: %s, open = %v", body, show(response, ok), open)
		}
		tcp.CloseDialed(number)
	}
}

// Ask sends a request a second time only if the first time was on a connection that was kept, and that the
// server has closed without a byte of an answer, and only if the request may be sent twice.
func TestAskAgain(t *testing.T) {
	const good = "HTTP/1.1 200 OK\r\nContent-Length: 1\r\n\r\n"
	for _, c := range []struct {
		name   string
		method string
		second string // what the server answers to the second request on a connection, or "wait"
		want   string
		first  int // how many requests were the first one on a connection
		next   int // how many were the second one
	}{
		{"closed", "GET", "", `200 "1"`, 2, 1},
		{"closed", "PUT", "", `200 "1"`, 2, 1},
		{"closed", "DELETE", "", `200 "1"`, 2, 1},
		{"closed", "HEAD", "", `200 ""`, 2, 1},
		{"closed", "POST", "", "none", 1, 1},
		{"closed", "PATCH", "", "none", 1, 1},
		{"closed", "GETS", "", "none", 1, 1},
		{"a part of an answer", "GET", "H", "none", 1, 1},
		{"not an answer", "GET", "what?\r\n\r\n", "none", 1, 1},
		{"late", "GET", "wait", "none", 1, 1},
	} {
		t.Run(c.name+" "+c.method, func(t *testing.T) {
			l, err := net.Listen("tcp", "127.0.0.1:0")
			if err != nil {
				t.Fatal(err)
			}
			defer l.Close()
			var first, next atomic.Int64
			go func() {
				for {
					conn, err := l.Accept()
					if err != nil {
						return
					}
					go func() {
						defer conn.Close()
						in := bufio.NewReader(conn)
						if r, err := http.ReadRequest(in); err == nil {
							first.Add(1)
							io.WriteString(conn, good)
							if r.Method != "HEAD" {
								io.WriteString(conn, "1")
							}
						}
						if _, err := http.ReadRequest(in); err == nil {
							next.Add(1)
							if c.second == "wait" {
								io.Copy(io.Discard, conn) // until Ask closes the connection
							}
							io.WriteString(conn, c.second)
						}
					}()
				}
			}()
			ask := func(method string) string {
				return show(Ask(l.Addr().String(), &Request{Method: method, Target: "/"}, AskConfig{Seconds: 1}))
			}
			if got := ask("GET"); got != `200 "1"` {
				t.Fatalf("first request: %s", got)
			}
			if got := ask(c.method); got != c.want {
				t.Errorf("second request: %s, not %s", got, c.want)
			}
			if first.Load() != int64(c.first) || next.Load() != int64(c.next) {
				t.Errorf("the server got %d first requests and %d second ones", first.Load(), next.Load())
			}
		})
	}
}

// Many goroutines ask at the same time. Each gets the response to its own request, though the server
// answers in many ways, and closes connections when it likes.
func TestAskTogether(t *testing.T) {
	var connections atomic.Int64
	s := httptest.NewUnstartedServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		n := len(r.URL.Path) + int(connections.Load())
		switch n % 7 {
		case 0:
			w.Header().Set("Connection", "close")
		case 1, 2:
			w.(http.Flusher).Flush()
		case 3: // it closes the connection and does not say so
			c, out, err := w.(http.Hijacker).Hijack()
			if err != nil {
				t.Error(err)
				return
			}
			fmt.Fprintf(out, "HTTP/1.1 200 OK\r\nContent-Length: %d\r\n\r\n%s", len(r.URL.Path), r.URL.Path)
			out.Flush()
			c.Close()
			return
		}
		io.WriteString(w, r.URL.Path)
	}))
	s.Config.ConnState = func(_ net.Conn, state http.ConnState) {
		if state == http.StateNew {
			connections.Add(1)
		}
	}
	s.Start()
	defer s.Close()
	const goroutines, times = 16, 100
	var all sync.WaitGroup
	for i := range goroutines {
		all.Go(func() {
			for j := range times {
				target := fmt.Sprintf("/%d/%d/%s", i, j, strings.Repeat("x", 97*j%1000))
				response, ok := Ask(address(s), &Request{Method: "GET", Target: target}, AskConfig{})
				if !ok || response.Body != target {
					t.Errorf("%s: %s", target, show(response, ok))
				}
			}
		})
	}
	all.Wait()
	t.Logf("%d connections for %d requests", connections.Load(), goroutines*times)
}

// A connection of Ask may wait in the pool while the server is stopped and another one starts there.
func TestAskNewServer(t *testing.T) {
	var got []string
	for i := range 3 {
		s := httptest.NewUnstartedServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
			fmt.Fprint(w, i)
		}))
		if i > 0 {
			s.Listener.Close()
			l, err := net.Listen("tcp", got[0])
			if err != nil {
				t.Skip(err) // somebody else has taken the port
			}
			s.Listener = l
		} else {
			got = append(got, address(s))
		}
		s.Start()
		for range 2 {
			answer, ok := Ask(got[0], &Request{Method: "GET", Target: "/"}, AskConfig{})
			if !ok {
				t.Fatalf("no answer from server %d", i)
			}
			got = append(got, answer.Body)
		}
		s.Close()
	}
	if want := []string{"0", "0", "1", "1", "2", "2"}; !slices.Equal(got[1:], want) {
		t.Errorf("answers of the servers %v, not %v", got[1:], want)
	}
}
