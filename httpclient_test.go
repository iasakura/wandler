package wandler

import (
	"bufio"
	"bytes"
	"fmt"
	"io"
	"math/rand"
	"net"
	"net/http"
	"net/http/httptest"
	"net/http/httputil"
	"strings"
	"testing"
	"time"

	"github.com/iasakura/wandler/tcp"
)

// address is where a test server listens, as Ask wants it.
func address(s *httptest.Server) string { return s.Listener.Addr().String() }

// answers is a server that reads a whole request on each connection, sends pieces, and closes. If
// reset, the connection ends with an error instead. It returns its address.
func answers(t *testing.T, reset bool, pieces ...string) string {
	t.Helper()
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { l.Close() })
	go func() {
		for {
			c, err := l.Accept()
			if err != nil {
				return
			}
			go func() {
				defer c.Close()
				r, err := http.ReadRequest(bufio.NewReader(c))
				if err != nil {
					return
				}
				io.Copy(io.Discard, r.Body)
				for _, piece := range pieces {
					io.WriteString(c, piece)
					if len(pieces) > 1 {
						time.Sleep(time.Millisecond)
					}
				}
				if reset {
					time.Sleep(50 * time.Millisecond) // so that the client gets the pieces first
					c.(*net.TCPConn).SetLinger(0)
				}
			}()
		}
	}()
	return l.Addr().String()
}

func show(r *Answer, ok bool) string {
	if !ok {
		return "none"
	}
	s := fmt.Sprintf("%d %q", r.Status, r.Body)
	for _, f := range r.Fields {
		s += fmt.Sprintf(" %s=%q", f.Name, f.Value)
	}
	return s
}

// What the server of net/http gets is the request, and what Ask returns is what its handler answers,
// in each of the three ways in which that server delimits a body.
func TestAskNetHTTP(t *testing.T) {
	var got *http.Request
	var body string
	s := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		data, err := io.ReadAll(r.Body)
		if err != nil {
			t.Error(err)
		}
		got, body = r, string(data)
		w.Header().Set("X-Kind", r.URL.Query().Get("kind"))
		w.Header()["Date"] = nil
		switch r.URL.Query().Get("kind") {
		case "chunked":
			for i := range 100 {
				fmt.Fprintf(w, "%d,", i)
				w.(http.Flusher).Flush()
			}
		case "trailer":
			w.Header().Set("Trailer", "X-Sum")
			io.WriteString(w, "data")
			w.(http.Flusher).Flush()
			w.Header().Set("X-Sum", "1")
		case "early":
			w.Header().Set("Link", "</a.css>; rel=preload")
			w.WriteHeader(http.StatusEarlyHints)
			w.WriteHeader(http.StatusProcessing)
			w.Header().Del("Link")
			io.WriteString(w, "after the hints")
		case "close": // as a server of HTTP/1.0 does
			c, out, err := w.(http.Hijacker).Hijack()
			if err != nil {
				t.Error(err)
				return
			}
			out.WriteString("HTTP/1.0 200 OK\r\nX-Kind: close\r\n\r\nuntil the end")
			out.Flush()
			c.Close()
		case "nothing":
			w.WriteHeader(204)
		case "missing":
			http.Error(w, "no such thing", 404)
		case "redirect":
			http.Redirect(w, r, "/elsewhere", 302)
		default:
			w.Header().Set("Content-Type", "application/json")
			io.WriteString(w, `{"ok":true}`)
		}
	}))
	defer s.Close()

	numbers := ""
	for i := range 100 {
		numbers += fmt.Sprintf("%d,", i)
	}
	text := ` Content-Type="text/plain; charset=utf-8"`
	for kind, want := range map[string]string{
		"length":   `200 "{\"ok\":true}" Content-Type="application/json" X-Kind="length"`,
		"chunked":  fmt.Sprintf("200 %q", numbers) + ` X-Kind="chunked"` + text,
		"trailer":  `200 "data" Trailer="X-Sum" X-Kind="trailer"` + text,
		"early":    `200 "after the hints" X-Kind="early"` + text,
		"close":    `200 "until the end" X-Kind="close"`,
		"nothing":  `204 "" X-Kind="nothing"`,
		"missing":  `404 "no such thing\n"` + text + ` X-Content-Type-Options="nosniff" X-Kind="missing"`,
		"redirect": `302 "" Location="/elsewhere" X-Kind="redirect"`,
	} {
		r := &Request{Method: "POST", Target: "/a%20b?kind=" + kind, Body: "the body",
			Fields: []Field{{"Authorization", "Bearer x"}, {"accept", "a"}, {"Accept", "b"}}}
		if answer := show(Ask(address(s), r, AskConfig{})); answer != want {
			t.Errorf("%s: %s\n not %s", kind, answer, want)
		}
		if got.Method != "POST" || got.RequestURI != r.Target || body != "the body" || got.Host != address(s) ||
			got.ContentLength != 8 || got.Header.Get("Authorization") != "Bearer x" ||
			strings.Join(got.Header["Accept"], ",") != "a,b" || !got.Close || got.Proto != "HTTP/1.1" {
			t.Errorf("%s: the server got %+v %q", kind, got, body)
		}
	}

	// HEAD has the fields of GET and no body. Nothing is said of a length where there is no body.
	if answer := show(Ask(address(s), &Request{Method: "HEAD", Target: "/?kind=length"}, AskConfig{})); answer != `200 "" Content-Type="application/json" X-Kind="length"` {
		t.Errorf("HEAD: %s", answer)
	}
	if _, has := got.Header["Content-Length"]; has || got.ContentLength != 0 {
		t.Errorf("HEAD: the server got a length: %+v", got)
	}
	if _, ok := Ask(address(s), &Request{Method: "PUT", Target: "/"}, AskConfig{}); !ok || got.ContentLength != 0 || got.Header.Get("Content-Length") != "0" {
		t.Errorf("PUT without a body: %v, the server got %+v", ok, got)
	}
	named := &Request{Method: "GET", Target: "/", Fields: []Field{{"Host", "api.example.com"}}}
	if _, ok := Ask(address(s), named, AskConfig{}); !ok || got.Host != "api.example.com" {
		t.Errorf("with a field Host: %v, the server got %q", ok, got.Host)
	}
}

// The response may come in any pieces.
func TestAskPieces(t *testing.T) {
	message := "HTTP/1.1 103 Early Hints\r\nLink: x\r\n\r\nHTTP/1.1 200 \r\nA: 1\r\nTransfer-Encoding: Chunked\r\n\r\n" +
		"3;x=\"y\"\r\nabc\r\n0A\r\n0123456789\r\n0\r\nB: 2\r\n\r\nmore"
	for size := 1; size < len(message); size++ {
		var pieces []string
		for i := 0; i < len(message); i += size {
			pieces = append(pieces, message[i:min(i+size, len(message))])
		}
		got := show(Ask(answers(t, false, pieces...), &Request{Method: "GET", Target: "/"}, AskConfig{}))
		if got != `200 "abc0123456789" A="1"` {
			t.Errorf("in pieces of %d bytes: %s", size, got)
		}
	}
}

func TestAskRefuses(t *testing.T) {
	r := &Request{Method: "GET", Target: "/"}
	limits := AskConfig{MaxHead: 60, MaxBody: 10, MaxOverhead: 20}
	for _, c := range []struct {
		config   AskConfig
		reset    bool
		response string
		want     string
	}{
		{limits, false, "HTTP/1.1 200 OK\r\nContent-Length: 10\r\n\r\n0123456789", `200 "0123456789"`},
		{limits, false, "HTTP/1.1 200 OK\r\nContent-Length: 11\r\n\r\n0123456789a", "none"},
		{limits, false, "HTTP/1.1 200 OK\r\nContent-Length: 99999999999999999999\r\n\r\n", "none"},
		{limits, false, "HTTP/1.1 200 OK\r\n\r\n0123456789", `200 "0123456789"`},
		{limits, false, "HTTP/1.1 200 OK\r\n\r\n0123456789a", "none"},
		{limits, false, "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n5\r\n01234\r\n5\r\n56789\r\n0\r\n\r\n", `200 "0123456789"`},
		{limits, false, "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n5\r\n01234\r\n6\r\n567890\r\n0\r\n\r\n", "none"},
		{limits, false, "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n5;extension=1234567\r\n01234\r\n0\r\n\r\n", "none"},
		{limits, false, "HTTP/1.1 200 OK\r\nA: " + strings.Repeat("x", 36) + "\r\n\r\n", `200 "" A="` + strings.Repeat("x", 36) + `"`},
		{limits, false, "HTTP/1.1 200 OK\r\nA: " + strings.Repeat("x", 37) + "\r\n\r\n", "none"},
		{limits, false, "HTTP/1.1 100 \r\n\r\n" + "HTTP/1.1 100 \r\n\r\n" + "HTTP/1.1 200 \r\n\r\n", `200 ""`},
		{limits, false, strings.Repeat("HTTP/1.1 100 \r\n\r\n", 3) + "HTTP/1.1 200 \r\n\r\n", "none"},
		// A part of a response is not a response.
		{AskConfig{}, false, "", "none"},
		{AskConfig{}, false, "HTTP/1.1 200 OK\r\nA: 1\r\n", "none"},
		{AskConfig{}, false, "HTTP/1.1 100 Continue\r\n\r\n", "none"},
		{AskConfig{}, false, "HTTP/1.1 200 OK\r\nContent-Length: 10\r\n\r\n012345678", "none"},
		{AskConfig{}, false, "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n5\r\n01234\r\n", "none"},
		{AskConfig{}, false, "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n0\r\nA: 1\r\n", "none"},
		{AskConfig{}, false, "HTTP/1.1 200 OK\r\n\r\nall of it", `200 "all of it"`},
		{AskConfig{}, true, "HTTP/1.1 200 OK\r\n\r\na part of it", "none"},
		{AskConfig{}, true, "HTTP/1.1 200 OK\r\nContent-Length: 5\r\n\r\nwhole", `200 "whole"`},
		// What is not valid is not a response.
		{AskConfig{}, false, "yes\n", "none"},
		{AskConfig{}, false, "HTTP/1.1 200\r\n\r\n", "none"},
		{AskConfig{}, false, "HTTP/2.0 200 OK\r\n\r\n", "none"},
		{AskConfig{}, false, "HTTP/1.1 20 OK\r\n\r\n", "none"},
		{AskConfig{}, false, "HTTP/1.1 200 OK\r\nA b: 1\r\n\r\n", "none"},
		{AskConfig{}, false, "HTTP/1.1 200 OK\nA: 1\r\n\r\n", "none"},
		{AskConfig{}, false, "HTTP/1.1 200 OK\r\nContent-Length: 1\r\nContent-Length: 2\r\n\r\nab", "none"},
		{AskConfig{}, false, "HTTP/1.1 200 OK\r\nContent-Length: -1\r\n\r\nab", "none"},
		{AskConfig{}, false, "HTTP/1.1 200 OK\r\nContent-Length: 1\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n", "none"},
		{AskConfig{}, false, "HTTP/1.1 200 OK\r\nTransfer-Encoding: gzip, chunked\r\n\r\n0\r\n\r\n", "none"},
		{AskConfig{}, false, "HTTP/1.0 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n", "none"},
		{AskConfig{}, false, "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n3\r\nabcd\r\n0\r\n\r\n", "none"},
		{AskConfig{}, false, "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\nx\r\n\r\n", "none"},
		{AskConfig{}, false, "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n0\r\nno field\r\n\r\n", "none"},
		// These have no body, whatever they say.
		{AskConfig{}, false, "HTTP/1.1 204 No Content\r\nContent-Length: 5\r\n\r\n", `204 ""`},
		{AskConfig{}, false, "HTTP/1.1 304 Not Modified\r\nTransfer-Encoding: x\r\n\r\n", `304 ""`},
		// What follows the response is dropped.
		{AskConfig{}, false, "HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nabHTTP/1.1 500 Oops\r\n\r\n", `200 "ab"`},
		{AskConfig{}, false, "HTTP/1.1 999 \r\nContent-Length: 0\r\n\r\n", `999 ""`},
	} {
		if got := show(Ask(answers(t, c.reset, c.response), r, c.config)); got != c.want {
			t.Errorf("%q (%+v, reset %v): %s, not %s", c.response, c.config, c.reset, got, c.want)
		}
	}
}

// A server that is slow does not keep the program waiting for longer than it wants to wait.
func TestAskSlow(t *testing.T) {
	stop := make(chan bool)
	s := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		for range 1000 {
			select {
			case <-stop:
				return
			case <-time.After(20 * time.Millisecond):
				io.WriteString(w, "x")
				w.(http.Flusher).Flush()
			}
		}
	}))
	defer s.Close()
	defer close(stop)
	start := time.Now()
	if got := show(Ask(address(s), &Request{Method: "GET", Target: "/"}, AskConfig{Seconds: 1})); got != "none" {
		t.Error(got)
	}
	if d := time.Since(start); d < 900*time.Millisecond || d > 5*time.Second {
		t.Errorf("Ask returned after %v", d)
	}
}

// A request that is not one is not sent. Such a request could be read as two.
func TestAskInvalid(t *testing.T) {
	s := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		t.Errorf("the server got %+v", r)
	}))
	defer s.Close()
	for _, r := range []*Request{
		{Method: "", Target: "/"},
		{Method: "G T", Target: "/"},
		{Method: "CONNECT", Target: "example.com:80"},
		{Method: "GET", Target: ""},
		{Method: "GET", Target: "*"},
		{Method: "GET", Target: "a"},
		{Method: "GET", Target: "http://example.com/"},
		{Method: "GET", Target: "/a b"},
		{Method: "GET", Target: "/ HTTP/1.1\r\nHost: x\r\n\r\n"},
		{Method: "GET", Target: "/", Fields: []Field{{"A", "1\r\nB: 2"}}},
		{Method: "GET", Target: "/", Fields: []Field{{"A", " 1"}}},
		{Method: "GET", Target: "/", Fields: []Field{{"", "1"}}},
		{Method: "GET", Target: "/", Fields: []Field{{"Content-Length", "1"}}},
		{Method: "GET", Target: "/", Fields: []Field{{"transfer-encoding", "chunked"}}},
		{Method: "GET", Target: "/", Fields: []Field{{"Connection", "keep-alive"}}},
		{Method: "GET", Target: "/", Fields: []Field{{"host", "a"}, {"Host", "b"}}},
		{Method: "GET", Target: "/", Fields: []Field{{"host", "a/b"}}},
	} {
		if response, ok := Ask(address(s), r, AskConfig{}); ok {
			t.Errorf("Ask(%+v) = %+v", r, response)
		}
	}
	if _, ok := Ask(address(s)+"\r\nA: 1", &Request{Method: "GET", Target: "/"}, AskConfig{}); ok {
		t.Error("Ask with two lines as an address")
	}
	nobody := httptest.NewServer(nil)
	nobody.Close()
	if _, ok := Ask(address(nobody), &Request{Method: "GET", Target: "/"}, AskConfig{}); ok {
		t.Error("Ask without a server")
	}
}

// One server of this package asks another.
func TestAskServe(t *testing.T) {
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	listener := tcp.AddListener(l)
	defer tcp.CloseListener(listener)
	go Serve(listener, HandlerFunc(func(w *ResponseWriter, r *Request) {
		if r.Target == "/gone" {
			w.WriteHeader(204)
			return
		}
		w.WriteHeader(201)
		w.AddHeader("X-Target", r.Target)
		w.Write(r.Method + " " + r.Body)
	}), Config{})
	for _, c := range []struct {
		r    *Request
		want string
	}{
		{&Request{Method: "POST", Target: "/a?b", Body: "hello"}, `201 "POST hello" x-target="/a?b" content-type="text/plain; charset=utf-8"`},
		{&Request{Method: "HEAD", Target: "/a"}, `201 "" x-target="/a" content-type="text/plain; charset=utf-8"`},
		{&Request{Method: "OPTIONS", Target: "*"}, `201 "OPTIONS " x-target="*" content-type="text/plain; charset=utf-8"`},
		{&Request{Method: "GET", Target: "/gone"}, `204 ""`},
	} {
		if got := show(Ask(l.Addr().String(), c.r, AskConfig{})); got != c.want {
			t.Errorf("%+v: %s, not %s", c.r, got, c.want)
		}
	}
}

func TestAnswerHeader(t *testing.T) {
	r := &Answer{Fields: []Field{{"Set-Cookie", "a"}, {"set-cookie", "b"}}}
	if value, n := r.Header("SET-Cookie"); value != "a" || n != 2 {
		t.Errorf("Header = %q, %d", value, n)
	}
	if value, n := r.Header("Cookie"); value != "" || n != 0 {
		t.Errorf("Header = %q, %d", value, n)
	}
}

// randomAnswer is what a server may send for a request with this method, valid or nearly so, in which
// every response says where it ends, or does not.
func randomAnswer(rng *rand.Rand) string {
	pick := func(s ...string) string { return s[rng.Intn(len(s))] }
	rare := func(usual string, s ...string) string {
		if rng.Intn(12) > 0 {
			return usual
		}
		return pick(s...)
	}
	var b strings.Builder
	for rng.Intn(4) == 0 {
		b.WriteString(pick("HTTP/1.1 100 Continue\r\n\r\n", "HTTP/1.1 103 \r\nLink: a\r\n\r\n", "HTTP/1.0 199 x\r\n\r\n"))
	}
	body := strings.Repeat("ab\r\n", rng.Intn(5))
	b.WriteString(pick("HTTP/1.1", "HTTP/1.1", "HTTP/1.0", rare("HTTP/1.1", "HTTP/2.0", "http/1.1", "")))
	b.WriteString(rare(" ", "", "  "))
	b.WriteString(pick("200", "404", "204", "304", rare("500", "20", "1000", "099", "x00", "")))
	b.WriteString(rare(" ", "", "  "))
	b.WriteString(pick("", "OK", rare("Not Found", "\x01", "\r")) + rare("\r\n", "\n", "\r"))
	for rng.Intn(3) == 0 {
		b.WriteString(pick("A: 1", "Date: x", "connection: close", rare("B:", "C", ": x", "D : 1")) + "\r\n")
	}
	kind := rng.Intn(4)
	if kind == 0 || rng.Intn(20) == 0 {
		fmt.Fprintf(&b, "Content-Length: %s\r\n", rare(fmt.Sprint(len(body)), "1", "100", "x", "", "99999999999999999999"))
	}
	if kind == 1 || rng.Intn(20) == 0 {
		fmt.Fprintf(&b, "Transfer-Encoding: %s\r\n", rare("chunked", "Chunked", "gzip", "gzip, chunked", "chunked, chunked"))
	}
	b.WriteString(rare("\r\n", "", "\n"))
	if kind == 1 {
		var chunked bytes.Buffer
		w := httputil.NewChunkedWriter(&chunked)
		for i := 0; i < len(body); i += 3 {
			io.WriteString(w, body[i:min(i+3, len(body))])
		}
		w.Close()
		body = rare(chunked.String(), strings.ReplaceAll(chunked.String(), "3\r\n", "03;a=b\r\n"),
			strings.Replace(chunked.String(), "\r\n", "\n", 1))
		body += rare("", "A: 1\r\n", "A\r\n") + rare("\r\n", "", "\n")
	}
	b.WriteString(body)
	b.WriteString(rare("", "HTTP/1.1 500 x\r\n\r\n", "x"))
	return b.String()
}

// TestAskAgreesWithModel compares what Ask returns with readAnswer of Wandler/Http/Answer.lean, and what
// it sends with the bytes that the same file has for the request.
func TestAskAgreesWithModel(t *testing.T) {
	rng := rand.New(rand.NewSource(7))
	describe := func(r *Answer, ok bool) string {
		if !ok {
			return "none"
		}
		var fields []string
		for _, f := range r.Fields {
			fields = append(fields, hx(f.Name)+":"+hx(f.Value))
		}
		return fmt.Sprintf("some %d %s %s", r.Status, strings.Join(fields, ","), hx(r.Body))
	}
	got := make([]string, 4000)
	inputs := make([]string, len(got))
	queries := make([]string, len(got))
	for i := range got {
		method := []string{"GET", "GET", "GET", "HEAD"}[rng.Intn(4)]
		answer := randomAnswer(rng)
		ours, theirs := net.Pipe()
		go func() {
			io.WriteString(theirs, answer)
			theirs.Close()
		}()
		c := tcp.AddDialed(ours)
		in := &answerReader{conn: c}
		got[i] = describe(in.readAnswer(method, AskConfig{}.withDefaults()))
		tcp.CloseDialed(c)
		inputs[i] = answer
		queries[i] = fmt.Sprintf("answer %s %s", hx(method), hx(answer))
	}
	verdicts := map[string]int{}
	for i, want := range askModel(t, queries) {
		if got[i] != want {
			t.Errorf("readAnswer(%q)\n   Go: %s\n Lean: %s", inputs[i], got[i], want)
		}
		verdicts[strings.Fields(want)[0]]++
	}
	t.Log("verdicts:", verdicts)
	if verdicts["some"] < len(got)/5 || verdicts["none"] < len(got)/5 {
		t.Errorf("%v: the comparison says little", verdicts)
	}
}

// TestAskSendsAsModel compares the bytes that Ask sends with those of the Lean definitions.
func TestAskSendsAsModel(t *testing.T) {
	rng := rand.New(rand.NewSource(8))
	pick := func(s ...string) string { return s[rng.Intn(len(s))] }
	inputs := make([]*Request, 2000)
	queries := make([]string, len(inputs))
	address := "localhost:8081"
	for i := range inputs {
		r := &Request{
			Method: pick("GET", "POST", "PUT", "PATCH", "DELETE", "OPTIONS", "CONNECT", "", "a b"),
			Target: pick("/", "/a?b=%20", "*", "", "http://a/", "/ "),
			Body:   pick("", "", "x\r\n"),
		}
		var fields []string
		for range rng.Intn(3) {
			f := Field{pick("A", "host", "Accept", "Host", "Date", "x y", "te"), pick("", "a", "1:2", "b c", " d", "\n")}
			r.Fields = append(r.Fields, f)
			fields = append(fields, hx(f.Name)+":"+hx(f.Value))
		}
		inputs[i] = r
		queries[i] = fmt.Sprintf("ask %s %s %s %s %s", hx(address), hx(r.Method), hx(r.Target), strings.Join(fields, ","), hx(r.Body))
	}
	sent := 0
	for i, want := range askModel(t, queries) {
		got := "invalid"
		if isAskable(address, inputs[i]) {
			got = hx(renderRequest(address, inputs[i]))
			sent++
		}
		if got != want {
			t.Errorf("%+v\n   Go: %s\n Lean: %s", inputs[i], got, want)
		}
	}
	if sent < len(inputs)/20 {
		t.Errorf("only %d of the requests are valid", sent)
	}
}
