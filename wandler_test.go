package wandler_test

import (
	"bufio"
	"fmt"
	"io"
	"net"
	"net/http"
	"reflect"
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

// A client that speaks HTTP/1.0 need not send Host, and the server closes the connection after
// the response: the client reads until then.
func TestHTTP10(t *testing.T) {
	addr := serve(t, echo)
	conn, err := net.Dial("tcp", addr)
	if err != nil {
		t.Fatal(err)
	}
	defer conn.Close()
	conn.SetDeadline(time.Now().Add(10 * time.Second))
	if _, err := io.WriteString(conn, "GET /a HTTP/1.0\r\n\r\n"); err != nil {
		t.Fatal(err)
	}
	got, err := io.ReadAll(conn)
	want := "HTTP/1.1 200 \r\nContent-Length: 7\r\nConnection: close\r\n\r\nGET /a "
	if err != nil || string(got) != want {
		t.Errorf("%q %v", got, err)
	}
}

// A request with a chunked body: the handler gets the data of the chunks, and the connection goes
// on after it. The client of net/http sends a body of unknown length in chunks.
func TestChunked(t *testing.T) {
	addr := serve(t, echo)
	client := &http.Client{Transport: &http.Transport{MaxConnsPerHost: 1}, Timeout: 10 * time.Second}
	for _, body := range []string{"hello", "", strings.Repeat("x", 100000)} {
		req, err := http.NewRequest("POST", "http://"+addr+"/a", io.NopCloser(strings.NewReader(body)))
		if err != nil {
			t.Fatal(err)
		}
		req.ContentLength = -1
		resp, err := client.Do(req)
		if err != nil {
			t.Fatal(err)
		}
		got, err := io.ReadAll(resp.Body)
		resp.Body.Close()
		if want := "POST /a " + body; err != nil || string(got) != want {
			t.Errorf("%d bytes: %d, %d bytes back, %v", len(body), resp.StatusCode, len(got), err)
		}
	}
	conn, err := net.Dial("tcp", addr)
	if err != nil {
		t.Fatal(err)
	}
	defer conn.Close()
	conn.SetDeadline(time.Now().Add(10 * time.Second))
	const request = "POST /a HTTP/1.1\r\nHost: x\r\nTransfer-Encoding: chunked\r\nConnection: close\r\n\r\n" +
		"3\r\nabc\r\nA\r\n0123456789\r\n0\r\n\r\n"
	if _, err := io.WriteString(conn, request); err != nil {
		t.Fatal(err)
	}
	got, err := io.ReadAll(conn)
	want := "HTTP/1.1 200 \r\nContent-Length: 21\r\nConnection: close\r\n\r\nPOST /a abc0123456789"
	if err != nil || string(got) != want {
		t.Errorf("%q %v", got, err)
	}
}

// The answer to a HEAD request is the head of the handler's response, with the Content-Length of
// its body, and the connection goes on after it.
func TestHead(t *testing.T) {
	addr := serve(t, echo)
	client := &http.Client{Transport: &http.Transport{MaxConnsPerHost: 1}, Timeout: 10 * time.Second}
	for _, method := range []string{"HEAD", "GET", "HEAD"} {
		req, err := http.NewRequest(method, "http://"+addr+"/a", nil)
		if err != nil {
			t.Fatal(err)
		}
		resp, err := client.Do(req)
		if err != nil {
			t.Fatal(err)
		}
		got, err := io.ReadAll(resp.Body)
		resp.Body.Close()
		want := method + " /a "
		if method == "HEAD" {
			if err != nil || resp.StatusCode != 200 || len(got) != 0 || resp.ContentLength != int64(len(want)) {
				t.Errorf("HEAD: %d %q, Content-Length %d, %v", resp.StatusCode, got, resp.ContentLength, err)
			}
		} else if err != nil || string(got) != want {
			t.Errorf("GET: %q %v", got, err)
		}
	}
}

// A response with the status 204 or 304 has no body and no Content-Length, and the connection
// goes on after it: the client reads the next response where this one ends.
func TestNoBody(t *testing.T) {
	addr := serve(t, func(w *wandler.ResponseWriter, r *wandler.Request) {
		switch r.Target {
		case "/deleted":
			w.WriteHeader(204)
		case "/cached":
			w.AddHeader("ETag", "\"1\"")
			w.WriteHeader(304)
			w.Write("not sent")
		default:
			w.Write("next")
		}
	})
	client := &http.Client{Transport: &http.Transport{MaxConnsPerHost: 1}, Timeout: 10 * time.Second}
	for _, c := range []struct {
		target string
		status int
		body   string
	}{{"/deleted", 204, ""}, {"/", 200, "next"}, {"/cached", 304, ""}, {"/", 200, "next"}} {
		resp, err := client.Get("http://" + addr + c.target)
		if err != nil {
			t.Fatal(err)
		}
		got, err := io.ReadAll(resp.Body)
		resp.Body.Close()
		if err != nil || resp.StatusCode != c.status || string(got) != c.body {
			t.Errorf("%s: %d %q %v", c.target, resp.StatusCode, got, err)
		}
		if _, has := resp.Header["Content-Length"]; has != (c.status == 200) {
			t.Errorf("%s: Content-Length: %v", c.target, resp.Header["Content-Length"])
		}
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
