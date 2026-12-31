package wandler_test

import (
	"bufio"
	"fmt"
	"io"
	"net"
	"net/http"
	"reflect"
	"runtime"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/tcp"
)

// serve starts a server for h and returns its address.
func serve(t *testing.T, h wandler.HandlerFunc) string {
	t.Helper()
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	go wandler.Serve(tcp.AddListener(l), h)
	return l.Addr().String()
}

func echo(w *wandler.ResponseWriter, r *wandler.Request) {
	w.Write(r.Method + " " + r.Target + " " + r.Body)
}

// The client of net/http understands the server, on many connections at once.
func TestNetHTTPClient(t *testing.T) {
	addr := serve(t, echo)
	client := &http.Client{Transport: &http.Transport{MaxIdleConnsPerHost: 8}, Timeout: 10 * time.Second}
	var wg sync.WaitGroup
	for g := range 8 {
		wg.Go(func() {
			for i := range 100 {
				body := strings.Repeat("x", i*37)
				target := fmt.Sprintf("/%d/%d", g, i)
				resp, err := client.Post("http://"+addr+target, "text/plain", strings.NewReader(body))
				if err != nil {
					t.Error(err)
					return
				}
				got, err := io.ReadAll(resp.Body)
				resp.Body.Close()
				if want := "POST " + target + " " + body; err != nil || resp.StatusCode != 200 || string(got) != want {
					t.Errorf("%s: %d %.40q %v", target, resp.StatusCode, got, err)
				}
			}
		})
	}
	wg.Wait()
}

func TestStatus(t *testing.T) {
	addr := serve(t, func(w *wandler.ResponseWriter, r *wandler.Request) {
		w.WriteHeader(404)
		w.Write("no ")
		w.Write("such page")
	})
	resp, err := http.Get("http://" + addr + "/")
	if err != nil {
		t.Fatal(err)
	}
	defer resp.Body.Close()
	if got, _ := io.ReadAll(resp.Body); resp.StatusCode != 404 || string(got) != "no such page" {
		t.Errorf("%d %q", resp.StatusCode, got)
	}
}

// The cost of a body is proportional to its length, also when it is written in many pieces. The
// proofs say nothing about costs.
func TestWriteIsLinear(t *testing.T) {
	const size, pieces = 1 << 20, 1 << 10
	piece := strings.Repeat("x", size/pieces)
	var before, after runtime.MemStats
	runtime.ReadMemStats(&before)
	w := new(wandler.ResponseWriter)
	for range pieces {
		w.Write(piece)
	}
	runtime.ReadMemStats(&after)
	if got := after.TotalAlloc - before.TotalAlloc; got > 16*size {
		t.Errorf("writing %d bytes in %d pieces allocated %d bytes", size, pieces, got)
	}
}

// A client reads the fields that the handler added, in order, next to those of the server.
func TestAddHeader(t *testing.T) {
	addr := serve(t, func(w *wandler.ResponseWriter, r *wandler.Request) {
		w.AddHeader("Set-Cookie", "token=a; HttpOnly")
		w.WriteHeader(401)
		w.AddHeader("WWW-Authenticate", "Basic realm=\"docs\"")
		w.AddHeader("Set-Cookie", "lang=ja")
		w.Write("log in")
	})
	resp, err := http.Get("http://" + addr + "/")
	if err != nil {
		t.Fatal(err)
	}
	defer resp.Body.Close()
	want := http.Header{
		"Content-Length":   {"6"},
		"Set-Cookie":       {"token=a; HttpOnly", "lang=ja"},
		"Www-Authenticate": {"Basic realm=\"docs\""},
	}
	if got, _ := io.ReadAll(resp.Body); resp.StatusCode != 401 || string(got) != "log in" ||
		!reflect.DeepEqual(resp.Header, want) {
		t.Errorf("%d %q %v", resp.StatusCode, got, resp.Header)
	}
}

// The names of the fields that a handler adds are sent in lower case, whatever their case was. A
// value keeps its case.
func TestAddHeaderLowerCase(t *testing.T) {
	addr := serve(t, func(w *wandler.ResponseWriter, r *wandler.Request) {
		w.AddHeader("Set-Cookie", "Token=A")
		w.AddHeader("X-9_Y", "Ok")
	})
	conn, err := net.Dial("tcp", addr)
	if err != nil {
		t.Fatal(err)
	}
	defer conn.Close()
	fmt.Fprint(conn, "GET / HTTP/1.1\r\nHost: x\r\nConnection: close\r\n\r\n")
	raw, err := io.ReadAll(conn)
	if err != nil {
		t.Fatal(err)
	}
	if got := string(raw); !strings.Contains(got, "\r\nset-cookie: Token=A\r\nx-9_y: Ok\r\n") {
		t.Errorf("%q", got)
	}
}

func TestAddHeaderRefuses(t *testing.T) {
	for _, f := range [][2]string{
		{"X", "a\r\nSet-Cookie: b"}, {"X\r\nY", "a"}, {"X Y", "a"}, {"", "a"}, {"X", " a"},
		{"Content-Length", "3"}, {"transfer-encoding", "chunked"}, {"CONNECTION", "close"},
	} {
		if wandler.ValidHeader(f[0], f[1]) {
			t.Errorf("ValidHeader(%q, %q)", f[0], f[1])
		}
		func() {
			defer func() {
				if recover() == nil {
					t.Errorf("AddHeader(%q, %q) was accepted", f[0], f[1])
				}
			}()
			new(wandler.ResponseWriter).AddHeader(f[0], f[1])
		}()
	}
}

// A handler can refuse a value from the client that AddHeader does not accept, and the server
// goes on.
func TestValidHeader(t *testing.T) {
	addr := serve(t, func(w *wandler.ResponseWriter, r *wandler.Request) {
		if !wandler.ValidHeader("Location", r.Body) {
			w.WriteHeader(400)
			return
		}
		w.WriteHeader(303)
		w.AddHeader("Location", r.Body)
	})
	client := http.Client{CheckRedirect: func(*http.Request, []*http.Request) error {
		return http.ErrUseLastResponse
	}}
	for _, test := range []struct {
		body     string
		status   int
		location string
	}{{"/next", 303, "/next"}, {"/next\n", 400, ""}, {"/a\r\nSet-Cookie: b", 400, ""}, {"/next", 303, "/next"}} {
		resp, err := client.Post("http://"+addr+"/", "text/plain", strings.NewReader(test.body))
		if err != nil {
			t.Fatal(err)
		}
		resp.Body.Close()
		if got := resp.Header.Get("Location"); resp.StatusCode != test.status || got != test.location {
			t.Errorf("%q: %d %q", test.body, resp.StatusCode, got)
		}
	}
}

// talk sends the pieces on one connection and returns everything the server sends.
func talk(t *testing.T, addr string, pieces ...string) string {
	t.Helper()
	c, err := net.Dial("tcp", addr)
	if err != nil {
		t.Fatal(err)
	}
	defer c.Close()
	c.SetDeadline(time.Now().Add(10 * time.Second))
	for _, p := range pieces {
		if _, err := io.WriteString(c, p); err != nil {
			t.Fatal(err)
		}
		time.Sleep(5 * time.Millisecond)
	}
	out, err := io.ReadAll(bufio.NewReader(c))
	if err != nil {
		t.Fatal(err)
	}
	return string(out)
}

const last = "GET /last HTTP/1.1\r\nHost: x\r\nConnection: close\r\n\r\n"
const lastResponse = "HTTP/1.1 200 \r\nContent-Length: 10\r\nConnection: close\r\n\r\nGET /last "

func TestPipelining(t *testing.T) {
	addr := serve(t, echo)
	got := talk(t, addr, "POST /1 HTTP/1.1\r\nHost: x\r\nContent-Length: 2\r\n\r\nhiGET /2 HTTP/1.1\r\nHost: x\r\n\r\n"+last)
	want := "HTTP/1.1 200 \r\nContent-Length: 10\r\n\r\nPOST /1 hi" +
		"HTTP/1.1 200 \r\nContent-Length: 7\r\n\r\nGET /2 " + lastResponse
	if got != want {
		t.Errorf("got %q\nwant %q", got, want)
	}
}

func TestSplitAnywhere(t *testing.T) {
	addr := serve(t, echo)
	for i := range len(last) {
		if got := talk(t, addr, last[:i], last[i:]); got != lastResponse {
			t.Fatalf("split at %d: got %q", i, got)
		}
	}
}

func TestBadRequest(t *testing.T) {
	addr := serve(t, echo)
	want := "HTTP/1.1 400 \r\nContent-Length: 12\r\nConnection: close\r\n\r\nBad Request\n"
	if got := talk(t, addr, "nonsense\r\n\r\n"); got != want {
		t.Errorf("got %q", got)
	}
}

// The request belongs to the handler once it is called, so what the server needs of it, it reads
// before.
func TestHandlerOwnsRequest(t *testing.T) {
	addr := serve(t, func(w *wandler.ResponseWriter, r *wandler.Request) {
		w.Write(r.Target)
		r.Fields = nil
	})
	got := talk(t, addr, "GET /1 HTTP/1.1\r\nHost: h\r\nConnection: close\r\n\r\nGET /2 HTTP/1.1\r\nHost: h\r\n\r\n")
	want := "HTTP/1.1 200 \r\nContent-Length: 2\r\nConnection: close\r\n\r\n/1"
	if got != want {
		t.Errorf("%q, not %q", got, want)
	}
}
