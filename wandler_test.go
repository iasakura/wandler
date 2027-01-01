package wandler_test

import (
	"bufio"
	"bytes"
	"fmt"
	"io"
	"log"
	"net"
	"net/http"
	"os"
	"reflect"
	"runtime"
	"strings"
	"sync"
	"sync/atomic"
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
	go wandler.Serve(tcp.AddListener(l), h, wandler.Config{})
	return l.Addr().String()
}

// textType is the field that the server adds to a response when the handler has not said the type.
const textType = "content-type: text/plain; charset=utf-8\r\n"

// clockStep is how far the computer's clock may go back between a response and the look at it. Under
// WSL it goes back by 2.4 seconds about every 30 seconds.
const clockStep = 5 * time.Second

// undated takes the dates out of what a server sent. Each must say the time now: at most a minute
// ago, and at most clockStep ahead.
func undated(t *testing.T, got string) string {
	t.Helper()
	before, after, found := strings.Cut(got, "\r\nDate: ")
	if !found {
		return got
	}
	date, after, _ := strings.Cut(after, "\r\n")
	sent, err := http.ParseTime(date)
	if age := time.Since(sent); err != nil || age < -clockStep || age > time.Minute {
		t.Errorf("Date: %q, %v", date, err)
	}
	return before + "\r\n" + undated(t, after)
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

// The handler sees the address of the client, for each request of a connection.
func TestRemoteAddr(t *testing.T) {
	addr := serve(t, func(w *wandler.ResponseWriter, r *wandler.Request) { w.Write(r.RemoteAddr) })
	for range 2 {
		c, err := net.Dial("tcp", addr)
		if err != nil {
			t.Fatal(err)
		}
		defer c.Close()
		in := bufio.NewReader(c)
		for range 2 {
			io.WriteString(c, "GET / HTTP/1.1\r\nHost: x\r\n\r\n")
			resp, err := http.ReadResponse(in, nil)
			if err != nil {
				t.Fatal(err)
			}
			got, err := io.ReadAll(resp.Body)
			if want := c.LocalAddr().String(); err != nil || string(got) != want {
				t.Errorf("%q, %v, not %q", got, err, want)
			}
		}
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
	want := "HTTP/1.1 200 \r\nContent-Length: 7\r\n" + textType + "Connection: close\r\n\r\nGET /a "
	if err != nil || undated(t, string(got)) != want {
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
	want := "HTTP/1.1 200 \r\nContent-Length: 21\r\n" + textType + "Connection: close\r\n\r\nPOST /a abc0123456789"
	if err != nil || undated(t, string(got)) != want {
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

// If the handler writes no body for a HEAD request, the response does not say that the one to GET
// has none, and the connection goes on after it.
func TestHeadWithoutLength(t *testing.T) {
	addr := serve(t, func(w *wandler.ResponseWriter, r *wandler.Request) {
		if r.Method == "GET" {
			w.Write("hello")
		}
	})
	client := &http.Client{Transport: &http.Transport{MaxConnsPerHost: 1}, Timeout: 10 * time.Second}
	for _, test := range []struct {
		method string
		length int64
	}{{"HEAD", -1}, {"GET", 5}, {"HEAD", -1}, {"POST", 0}} {
		req, err := http.NewRequest(test.method, "http://"+addr+"/", nil)
		if err != nil {
			t.Fatal(err)
		}
		resp, err := client.Do(req)
		if err != nil {
			t.Fatal(err)
		}
		_, err = io.Copy(io.Discard, resp.Body)
		resp.Body.Close()
		if err != nil || resp.StatusCode != 200 || resp.ContentLength != test.length {
			t.Errorf("%s: %s, Content-Length %d, %v", test.method, resp.Status, resp.ContentLength, err)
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
	resp.Header.Del("Date")
	want := http.Header{
		"Content-Length":   {"6"},
		"Content-Type":     {"text/plain; charset=utf-8"},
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

// A response has the type that the handler says, or else that of plain text, in UTF-8. A response
// that has no body gets none.
func TestContentType(t *testing.T) {
	addr := serve(t, func(w *wandler.ResponseWriter, r *wandler.Request) {
		switch r.Target {
		case "/page":
			w.AddHeader("Content-Type", "text/html; charset=utf-8")
			w.Write("<p>hi</p>")
		case "/deleted":
			w.WriteHeader(204)
		case "/cached":
			w.WriteHeader(304)
		case "/cached-page":
			w.AddHeader("Content-Type", "text/html; charset=utf-8")
			w.WriteHeader(304)
		case "/fails":
			panic("fails")
		case "/text":
			w.Write("<script>alert(1)</script>")
		}
	})
	text, html := []string{"text/plain; charset=utf-8"}, []string{"text/html; charset=utf-8"}
	for _, c := range []struct {
		target string
		want   []string
	}{
		{"/text", text}, {"/empty", text}, {"/fails", text}, {"/page", html},
		{"/deleted", nil}, {"/cached", nil}, {"/cached-page", html},
	} {
		for _, method := range []string{"GET", "HEAD"} {
			req, err := http.NewRequest(method, "http://"+addr+c.target, nil)
			if err != nil {
				t.Fatal(err)
			}
			resp, err := http.DefaultClient.Do(req)
			if err != nil {
				t.Fatal(err)
			}
			resp.Body.Close()
			if got := resp.Header["Content-Type"]; !reflect.DeepEqual(got, c.want) {
				t.Errorf("%s %s: %q, not %q", method, c.target, got, c.want)
			}
		}
	}
}

func TestAddHeaderRefuses(t *testing.T) {
	for _, f := range [][2]string{
		{"X", "a\r\nSet-Cookie: b"}, {"X\r\nY", "a"}, {"X Y", "a"}, {"", "a"}, {"X", " a"},
		{"Content-Length", "3"}, {"transfer-encoding", "chunked"}, {"CONNECTION", "close"},
		{"Date", "Sun, 06 Nov 1994 08:49:37 GMT"},
		{"Keep-Alive", "timeout=5"}, {"proxy-connection", "close"}, {"TE", "trailers"}, {"Upgrade", "h2c"},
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
	return undated(t, string(out))
}

const last = "GET /last HTTP/1.1\r\nHost: x\r\nConnection: close\r\n\r\n"
const lastResponse = "HTTP/1.1 200 \r\nContent-Length: 10\r\n" + textType + "Connection: close\r\n\r\nGET /last "

func TestPipelining(t *testing.T) {
	addr := serve(t, echo)
	got := talk(t, addr, "POST /1 HTTP/1.1\r\nHost: x\r\nContent-Length: 2\r\n\r\nhiGET /2 HTTP/1.1\r\nHost: x\r\n\r\n"+last)
	want := "HTTP/1.1 200 \r\nContent-Length: 10\r\n" + textType + "\r\nPOST /1 hi" +
		"HTTP/1.1 200 \r\nContent-Length: 7\r\n" + textType + "\r\nGET /2 " + lastResponse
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

// What is refused is answered with the reason, and the connection is closed.
func TestRefusals(t *testing.T) {
	addr := serve(t, echo)
	const post = "POST / HTTP/1.1\r\nHost: x\r\n"
	for _, c := range []struct{ in, want string }{
		{"nonsense\r\n\r\n",
			"HTTP/1.1 400 \r\nContent-Length: 12\r\n" + textType + "Connection: close\r\n\r\nBad Request\n"},
		{post + "X: " + strings.Repeat("a", 65536) + "\r\n\r\n",
			"HTTP/1.1 431 \r\nContent-Length: 32\r\n" + textType + "Connection: close\r\n\r\nRequest Header Fields Too Large\n"},
		{post + "Content-Length: 1048577\r\n\r\n",
			"HTTP/1.1 413 \r\nContent-Length: 18\r\n" + textType + "Connection: close\r\n\r\nContent Too Large\n"},
		{post + "Transfer-Encoding: chunked\r\n\r\n100001\r\n",
			"HTTP/1.1 413 \r\nContent-Length: 18\r\n" + textType + "Connection: close\r\n\r\nContent Too Large\n"},
	} {
		if got := talk(t, addr, c.in); got != c.want {
			t.Errorf("the answer to %q is %q, not %q", c.in[:20], got, c.want)
		}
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
	want := "HTTP/1.1 200 \r\nContent-Length: 2\r\n" + textType + "Connection: close\r\n\r\n/1"
	if got != want {
		t.Errorf("%q, not %q", got, want)
	}
}

// A handler that panics ends its own connection, with a 500, and nothing else: requests on the same
// connection after it are not answered, and other connections go on.
func TestHandlerPanics(t *testing.T) {
	var logged bytes.Buffer
	log.SetOutput(&logged)
	t.Cleanup(func() { log.SetOutput(os.Stderr) })
	var calls atomic.Int32
	release := make(chan struct{})
	waiting := make(chan struct{})
	addr := serve(t, func(w *wandler.ResponseWriter, r *wandler.Request) {
		switch r.Target {
		case "/index":
			calls.Add(1)
			w.WriteHeader(201)
			w.AddHeader("X", "y")
			w.Write("partial")
			w.Write(r.Target[len("/index/"):])
		case "/header":
			w.AddHeader("X", r.Body)
		case "/nil":
			panic(nil)
		case "/wait":
			close(waiting)
			<-release
			w.Write("waited")
		default:
			echo(w, r)
		}
	})
	want := "HTTP/1.1 500 \r\nContent-Length: 22\r\n" + textType + "Connection: close\r\n\r\nInternal Server Error\n"

	other := make(chan string)
	go func() {
		resp, err := http.Get("http://" + addr + "/wait")
		if err != nil {
			other <- err.Error()
			return
		}
		defer resp.Body.Close()
		body, _ := io.ReadAll(resp.Body)
		other <- string(body)
	}()
	<-waiting

	for _, request := range []string{
		"GET /index HTTP/1.1\r\nHost: x\r\n\r\n",
		"POST /header HTTP/1.1\r\nHost: x\r\nContent-Length: 4\r\n\r\na\r\nb",
		"GET /nil HTTP/1.1\r\nHost: x\r\n\r\n",
	} {
		first := "GET /1 HTTP/1.1\r\nHost: x\r\n\r\n"
		firstResponse := "HTTP/1.1 200 \r\nContent-Length: 7\r\n" + textType + "\r\nGET /1 "
		if got := talk(t, addr, first+request+last); got != firstResponse+want {
			t.Errorf("%q: got %q", request, got)
		}
	}
	// as any response to a HEAD request, without its body
	head, _, _ := strings.Cut(want, "Internal")
	if got := talk(t, addr, "HEAD /nil HTTP/1.1\r\nHost: x\r\n\r\n"+last); got != head {
		t.Errorf("HEAD: got %q", got)
	}
	close(release)
	if got := <-other; got != "waited" {
		t.Errorf("the other connection got %q", got)
	}
	if got := talk(t, addr, last); got != lastResponse {
		t.Errorf("a new connection got %q", got)
	}

	// The client of net/http sends a GET again if a connection that it reuses closes without a
	// response. As there is a response, it does not.
	calls.Store(0)
	client := &http.Client{Transport: &http.Transport{}}
	for _, test := range []struct {
		target string
		status int
	}{{"/", 200}, {"/index", 500}, {"/", 200}} {
		resp, err := client.Get("http://" + addr + test.target)
		if err != nil {
			t.Fatal(err)
		}
		io.Copy(io.Discard, resp.Body)
		resp.Body.Close()
		if resp.StatusCode != test.status {
			t.Errorf("%s: %d", test.target, resp.StatusCode)
		}
	}
	if n := calls.Load(); n != 1 {
		t.Errorf("the handler was called %d times for one request", n)
	}

	log.SetOutput(os.Stderr)
	for _, s := range []string{"wandler: a handler panicked: runtime error: slice bounds out of range",
		"wandler: a handler panicked: wandler: invalid header field", "TestHandlerPanics"} {
		if !strings.Contains(logged.String(), s) {
			t.Errorf("the log does not contain %q:\n%s", s, logged.String())
		}
	}
}
