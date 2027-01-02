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
	"runtime"
	"slices"
	"strings"
	"testing"
	"time"

	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/tcp"
)

type uploadFunc func(w *wandler.ResponseWriter, r *wandler.Request, body *wandler.Upload)

func (f uploadFunc) ServeUpload(w *wandler.ResponseWriter, r *wandler.Request, body *wandler.Upload) {
	f(w, r, body)
}

// serveUploads starts a server for h and returns its address. stop stops it, and waits until it has returned.
func serveUploads(t *testing.T, h uploadFunc, config wandler.Config) (addr string, stop func()) {
	t.Helper()
	listener, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	l := tcp.AddListener(listener)
	returned := make(chan struct{})
	go func() {
		wandler.ServeUploads(l, h, config)
		close(returned)
	}()
	return listener.Addr().String(), func() {
		tcp.CloseListener(l)
		<-returned
	}
}

// gather reads the whole body, and echoes the request.
func gather(w *wandler.ResponseWriter, r *wandler.Request, body *wandler.Upload) {
	if r.Body != "" {
		panic("a body before Read")
	}
	all := ""
	for {
		part, ok := body.Read()
		if !ok {
			w.Write("must not be sent")
			return
		}
		if part == "" {
			break
		}
		all += part
	}
	if part, ok := body.Read(); part != "" || !ok {
		panic("something after the end")
	}
	w.Write(r.Method + " " + r.Target + " " + all)
}

// A handler that reads the whole body sees what a Handler sees, and the connection goes on.
func TestUpload(t *testing.T) {
	addr, _ := serveUploads(t, gather, wandler.Config{})
	const post = "POST /a HTTP/1.1\r\nHost: x\r\n"
	stream := post + "Content-Length: 3\r\n\r\nabc" + post + "Transfer-Encoding: chunked\r\n\r\n1\r\na\r\n2\r\nbc\r\n0\r\nX: y\r\n\r\n" + last
	const response = "HTTP/1.1 200 \r\nContent-Length: 11\r\n" + textType + "\r\nPOST /a abc"
	for i := range len(stream) {
		if got := talk(t, addr, stream[:i], stream[i:]); got != response+response+lastResponse {
			t.Fatalf("cut at %d: %q", i, got)
		}
	}
}

// The handler is called before the body has arrived, and has each part as soon as it has come.
func TestUploadArrives(t *testing.T) {
	parts := make(chan string)
	addr, _ := serveUploads(t, func(w *wandler.ResponseWriter, r *wandler.Request, body *wandler.Upload) {
		parts <- r.Target
		for {
			part, ok := body.Read()
			if !ok {
				t.Error("Read returned false")
			}
			parts <- part
			if part == "" || !ok {
				return
			}
		}
	}, wandler.Config{})
	c := connect(t, addr)
	expect := func(want string) {
		t.Helper()
		select {
		case got := <-parts:
			if got != want {
				t.Fatalf("got %q, not %q", got, want)
			}
		case <-time.After(10 * time.Second):
			t.Fatalf("no %q", want)
		}
	}
	const empty = "HTTP/1.1 200 \r\nContent-Length: 0\r\n" + textType + "\r\n"
	c.send("POST /length HTTP/1.1\r\nHost: x\r\nContent-Length: 6\r\n\r\n")
	expect("/length")
	c.send("ab")
	expect("ab")
	c.send("cdef")
	expect("cdef")
	expect("")
	c.expect(empty, false)
	c.send("POST /chunks HTTP/1.1\r\nHost: x\r\nTransfer-Encoding: chunked\r\n\r\n")
	expect("/chunks")
	c.send("6\r\nabc")
	expect("abc")
	c.send("def")
	expect("de") // the last byte of a chunk waits for the end of its line
	c.send("\r\n0\r\n\r\n")
	expect("f")
	expect("")
	c.expect(empty, false)
}

// An answer before the body has arrived is sent at once, and ends the connection. If the whole body has
// arrived, the connection goes on.
func TestUploadRefusedByHandler(t *testing.T) {
	const limit = 5
	addr, _ := serveUploads(t, func(w *wandler.ResponseWriter, r *wandler.Request, body *wandler.Upload) {
		if r.Target == "/forbidden" {
			w.WriteHeader(403)
			w.Write("no")
			return
		}
		size := 0
		for {
			part, ok := body.Read()
			if !ok {
				return
			}
			if part == "" {
				break
			}
			if size += len(part); size > limit {
				w.WriteHeader(413)
				w.Write("much")
				return
			}
		}
		w.Write("good")
	}, wandler.Config{MaxBody: 1 << 40})
	const head = " HTTP/1.1\r\nHost: x\r\nContent-Length: "
	answer := func(status, body, more string) string {
		return fmt.Sprintf("HTTP/1.1 %s \r\nContent-Length: %d\r\n%s%s\r\n%s", status, len(body), textType, more, body)
	}
	const closes = "Connection: close\r\n"
	for _, test := range []struct {
		name, request, want string
		last                bool
	}{
		{"only the head", "POST /forbidden" + head + "1000000000\r\n\r\n", answer("403", "no", closes), true},
		{"a part", "POST /forbidden" + head + "1000000000\r\n\r\nabc", answer("403", "no", closes), true},
		{"all", "POST /forbidden" + head + "3\r\n\r\nabc", answer("403", "no", ""), false},
		{"all, chunked", "POST /forbidden HTTP/1.1\r\nHost: x\r\nTransfer-Encoding: chunked\r\n\r\n3\r\nabc\r\n0\r\n\r\n",
			answer("403", "no", ""), false},
		{"without a body", "GET /forbidden HTTP/1.1\r\nHost: x\r\n\r\n", answer("403", "no", ""), false},
		{"bad", "POST /forbidden HTTP/1.1\r\nHost: x\r\nTransfer-Encoding: chunked\r\n\r\n3\r\nabcd\r\n",
			answer("400", "Bad Request\n", closes), true},
		{"too much", "POST /" + head + "1000000000\r\n\r\n" + strings.Repeat("a", 1000), answer("413", "much", closes), true},
		{"enough", "POST /" + head + "5\r\n\r\nabcde", answer("200", "good", ""), false},
		{"more than the server takes", "POST /" + head + "1099511627777\r\n\r\n",
			answer("413", "Content Too Large\n", closes), true},
		{"asks first", "POST /forbidden HTTP/1.1\r\nHost: x\r\nExpect: 100-continue\r\nContent-Length: 3\r\n\r\n",
			answer("403", "no", closes), true},
		{"HEAD", "HEAD /forbidden" + head + "1000000000\r\n\r\n",
			"HTTP/1.1 403 \r\nContent-Length: 2\r\n" + textType + closes + "\r\n", true},
	} {
		t.Run(test.name, func(t *testing.T) {
			c := connect(t, addr)
			c.send(test.request)
			c.expect(test.want, test.last)
			if !test.last {
				c.send("POST /" + head + "5\r\n\r\nabcde")
				c.expect(answer("200", "good", ""), false)
			}
		})
	}
}

// What is not a body is refused, also when the handler has read a part of it. The handler is told, and what
// it has written is not sent.
func TestUploadRefusals(t *testing.T) {
	addr, _ := serveUploads(t, gather, wandler.Config{MaxBody: 10})
	const chunked = "POST / HTTP/1.1\r\nHost: x\r\nTransfer-Encoding: chunked\r\n\r\n"
	const bad = "HTTP/1.1 400 \r\nContent-Length: 12\r\n" + textType + "Connection: close\r\n\r\nBad Request\n"
	const long = "HTTP/1.1 413 \r\nContent-Length: 18\r\n" + textType + "Connection: close\r\n\r\nContent Too Large\n"
	for _, test := range []struct {
		pieces []string
		want   string
	}{
		{[]string{"nonsense\r\n\r\n"}, bad},
		{[]string{"POST / HTTP/1.1\r\nHost: x\r\nContent-Length: 11\r\n\r\n"}, long},
		{[]string{chunked, "3\r\nabc", "\r\nx\r\n"}, bad},
		{[]string{chunked, "3\r\nabc", "d\r\n"}, bad},
		{[]string{chunked, "3\r\nabc\r\n", "8\r\n"}, long},
		{[]string{chunked, "3\r\nabc\r\n", "0\r\n:\r\n"}, bad},
	} {
		if got := talk(t, addr, test.pieces...); got != test.want {
			t.Errorf("the answer to %q is %q, not %q", test.pieces, got, test.want)
		}
	}
}

// A client that ends the connection inside a body gets no answer, also if the body seems to be there but
// for its announced length.
func TestUploadCut(t *testing.T) {
	failed := make(chan bool, 1)
	addr, stop := serveUploads(t, func(w *wandler.ResponseWriter, r *wandler.Request, body *wandler.Upload) {
		for {
			if part, ok := body.Read(); !ok || part == "" {
				_, again := body.Read()
				failed <- !ok && !again
				return
			}
		}
	}, wandler.Config{Log: func(e wandler.LogEntry) { t.Errorf("Log heard %+v", e) }})
	c, err := net.Dial("tcp", addr)
	if err != nil {
		t.Fatal(err)
	}
	defer c.Close()
	c.SetDeadline(time.Now().Add(10 * time.Second))
	io.WriteString(c, "POST /a?b HTTP/1.1\r\nHost: x\r\nContent-Length: 4\r\n\r\nabc")
	c.(*net.TCPConn).CloseWrite()
	if !<-failed {
		t.Error("Read does not say that the client is gone")
	}
	if got, err := io.ReadAll(c); err != nil || len(got) != 0 {
		t.Errorf("the client got %q, %v", got, err)
	}
	stop()
}

// Log hears of the requests that got an answer.
func TestUploadLog(t *testing.T) {
	entries := make(chan wandler.LogEntry, 10)
	addr, stop := serveUploads(t, func(w *wandler.ResponseWriter, r *wandler.Request, body *wandler.Upload) {
		if r.Target != "/no" {
			gather(w, r, body)
			return
		}
		w.WriteHeader(403)
		w.Write("no")
	}, wandler.Config{Log: func(e wandler.LogEntry) { e.Nanos = 0; entries <- e }})
	talk(t, addr, "POST /a?b HTTP/1.1\r\nHost: x\r\nContent-Length: 1\r\n\r\nx"+
		"POST /no HTTP/1.1\r\nHost: x\r\nContent-Length: 2\r\n\r\nx")
	talk(t, addr, "POST /a HTTP/1.1\r\nHost: x\r\nTransfer-Encoding: chunked\r\n\r\n", "x\r\n")
	stop()
	close(entries)
	want := []wandler.LogEntry{
		{Method: "POST", Path: "/a", Proto: "HTTP/1.1", Status: 200, Bytes: 11},
		{Method: "POST", Path: "/no", Proto: "HTTP/1.1", Status: 403, Bytes: 2},
		{Status: 400, Bytes: 12, Refused: true},
	}
	var got []wandler.LogEntry
	for e := range entries {
		got = append(got, e)
	}
	if !slices.Equal(got, want) {
		t.Errorf("%+v, not %+v", got, want)
	}
}

// The client gets 100 Continue when the handler reads, and not if it refuses the body before.
func TestUploadContinue(t *testing.T) {
	read := make(chan struct{})
	addr, _ := serveUploads(t, func(w *wandler.ResponseWriter, r *wandler.Request, body *wandler.Upload) {
		<-read
		gather(w, r, body)
	}, wandler.Config{})
	c := connect(t, addr)
	for range 2 {
		c.send("POST /a HTTP/1.1\r\nHost: x\r\nExpect: 100-continue\r\nContent-Length: 3\r\n\r\n")
		read <- struct{}{}
		c.expectBytes(goOn)
		c.send("a")
		c.send("bc")
		c.expect("HTTP/1.1 200 \r\nContent-Length: 11\r\n"+textType+"\r\nPOST /a abc", false)
		// a client that does not wait
		c.send("POST /a HTTP/1.1\r\nHost: x\r\nExpect: 100-continue\r\nContent-Length: 3\r\n\r\nabc")
		time.Sleep(20 * time.Millisecond)
		read <- struct{}{}
		c.expect("HTTP/1.1 200 \r\nContent-Length: 11\r\n"+textType+"\r\nPOST /a abc", false)
	}
}

// Flush sends parts of the response after the end of the body, and nothing before.
func TestUploadFlush(t *testing.T) {
	addr, _ := serveUploads(t, func(w *wandler.ResponseWriter, r *wandler.Request, body *wandler.Upload) {
		w.Write("a")
		if r.Target == "/early" && !w.Flush() {
			t.Error("Flush returned false")
		}
		for {
			if part, _ := body.Read(); part == "" {
				break
			}
		}
		w.Write("b")
		if !w.Flush() {
			t.Error("Flush returned false")
		}
		w.Write("c")
	}, wandler.Config{})
	for _, target := range []string{"/late", "/early"} {
		got := talk(t, addr, "POST "+target+" HTTP/1.1\r\nHost: x\r\nConnection: close\r\nContent-Length: 2\r\n\r\n", "x", "y")
		if want := chunkedHead + "Connection: close\r\n\r\n2\r\nab\r\n1\r\nc\r\n0\r\n\r\n"; got != want {
			t.Errorf("%s: %q, not %q", target, got, want)
		}
	}
}

// A handler that panics while the body arrives ends its connection with a 500.
func TestUploadPanics(t *testing.T) {
	var logged bytes.Buffer
	log.SetOutput(&logged)
	t.Cleanup(func() { log.SetOutput(os.Stderr) })
	addr, stop := serveUploads(t, func(w *wandler.ResponseWriter, r *wandler.Request, body *wandler.Upload) {
		body.Read()
		w.Write("partial")
		panic("sorry")
	}, wandler.Config{})
	const want = "HTTP/1.1 500 \r\nContent-Length: 22\r\n" + textType + "Connection: close\r\n\r\nInternal Server Error\n"
	for _, length := range []string{"1", "3"} {
		if got := talk(t, addr, "POST / HTTP/1.1\r\nHost: x\r\nContent-Length: "+length+"\r\n\r\na"); got != want {
			t.Errorf("%q, not %q", got, want)
		}
	}
	stop()
	if !strings.Contains(logged.String(), "sorry") {
		t.Errorf("logged %q", logged.String())
	}
}

// When the server stops, a handler goes on with the body that it is reading, and the connection ends after
// the response.
func TestUploadStop(t *testing.T) {
	called := make(chan struct{})
	addr, stop := serveUploads(t, func(w *wandler.ResponseWriter, r *wandler.Request, body *wandler.Upload) {
		close(called)
		gather(w, r, body)
	}, wandler.Config{})
	c := connect(t, addr)
	c.send("POST /a HTTP/1.1\r\nHost: x\r\nContent-Length: 3\r\n\r\n")
	<-called
	stopped := make(chan struct{})
	go func() {
		stop()
		close(stopped)
	}()
	time.Sleep(20 * time.Millisecond)
	c.send("abc")
	c.expect("HTTP/1.1 200 \r\nContent-Length: 11\r\n"+textType+"Connection: close\r\n\r\nPOST /a abc", true)
	<-stopped
}

// A client of net/http sends a long body, with its length and in chunks, and the server does not keep it.
func TestUploadMemory(t *testing.T) {
	const size = 64 << 20
	var most uint64
	addr, _ := serveUploads(t, func(w *wandler.ResponseWriter, r *wandler.Request, body *wandler.Upload) {
		var total, parts int
		for {
			part, ok := body.Read()
			if !ok {
				return
			}
			if part == "" {
				break
			}
			total += len(part)
			if parts++; parts%100 == 0 {
				var m runtime.MemStats
				runtime.ReadMemStats(&m)
				most = max(most, m.HeapAlloc)
			}
		}
		w.Write(fmt.Sprint(total))
	}, wandler.Config{MaxBody: size})
	for _, known := range []bool{true, false} {
		most = 0
		runtime.GC() // what other tests have left does not count
		body := io.LimitReader(zeros{}, size)
		request, err := http.NewRequest("POST", "http://"+addr+"/", bufio.NewReader(body))
		if err != nil {
			t.Fatal(err)
		}
		if known {
			request.ContentLength = size
		}
		response, err := http.DefaultClient.Do(request)
		if err != nil {
			t.Fatal(err)
		}
		got, err := io.ReadAll(response.Body)
		response.Body.Close()
		if err != nil || string(got) != fmt.Sprint(size) {
			t.Errorf("the client got %q, %v", got, err)
		}
		if most > 32<<20 {
			t.Errorf("%d bytes of memory for a body of %d", most, size)
		}
	}
}

type zeros struct{}

func (zeros) Read(p []byte) (int, error) { return len(p), nil }
