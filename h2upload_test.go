package wandler_test

import (
	"fmt"
	"io"
	"math/rand"
	"net"
	"net/http"
	"runtime"
	"strings"
	"testing"
	"time"

	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/hpack"
	"github.com/iasakura/wandler/tcp"
)

// serveAllUploads starts a server of both versions for h and returns its address.
func serveAllUploads(t testing.TB, h uploadFunc, config wandler.Config) string {
	t.Helper()
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	number := tcp.AddListener(l)
	t.Cleanup(func() { tcp.CloseListener(number) })
	go wandler.ServeAllUploads(number, h, config)
	return l.Addr().String()
}

// padded is DATA with padding, which has the length padding with the octet that says how much there is.
func padded(stream byte, end bool, content string, padding int) string {
	flags := byte(8)
	if end {
		flags = 9
	}
	size := len(content) + padding
	return string([]byte{byte(size >> 16), byte(size >> 8), byte(size), 0, flags, 0, 0, 0, stream, byte(padding - 1)}) +
		content + strings.Repeat("\x00", padding-1)
}

func length(n int) hpack.Field {
	return hpack.Field{Name: "content-length", Value: fmt.Sprint(n)}
}

// steps is a handler whose reads the test controls. It answers what it has read, or "cut" if Read returns
// false.
type steps struct {
	read chan bool   // the handler calls Read once for each true, and returns at the first false
	got  chan string // what Read has returned
}

func newSteps() *steps { return &steps{make(chan bool), make(chan string, 100)} }

func (s *steps) serve(w *wandler.ResponseWriter, r *wandler.Request, body *wandler.Upload) {
	if r.Target != "/steps" {
		gather(w, r, body)
		return
	}
	all := ""
	for <-s.read {
		part, ok := body.Read()
		if !ok {
			s.got <- "cut"
			w.Write("must not be sent")
			return
		}
		s.got <- part
		all += part
	}
	w.Write("read " + all)
}

func (s *steps) expect(t *testing.T, want string) {
	t.Helper()
	select {
	case got := <-s.got:
		if got != want {
			t.Fatalf("Read has returned %.100q", got)
		}
	case <-time.After(5 * time.Second):
		t.Fatal("Read does not return")
	}
}

// take has the handler read until it has got want.
func (s *steps) take(t *testing.T, want string) {
	t.Helper()
	got := ""
	for len(got) < len(want) {
		s.read <- true
		select {
		case part := <-s.got:
			got += part
		case <-time.After(5 * time.Second):
			t.Fatal("Read does not return")
		}
	}
	if got != want {
		t.Fatalf("Read has returned %.100q", got)
	}
}

// Read returns the content of a frame, or of several small ones together, and never nothing before the end.
func TestHTTP2UploadSmallFrames(t *testing.T) {
	t.Parallel()
	s := newSteps()
	p := dialH2(t, serveAllUploads(t, s.serve, wandler.Config{}), setting(4, 65535), headers(1, false, "POST", "/steps"))
	p.expect(hello, grown, "settings ack")
	p.send(data(1, false, ""))
	for range 1500 {
		p.send(data(1, false, "a"))
	}
	large := strings.Repeat("b", 1024)
	p.send(data(1, false, ""), data(1, false, large), data(1, false, "c"), pingFrame())
	p.expect(ping8)
	for _, want := range []string{strings.Repeat("a", 1024), strings.Repeat("a", 476), large, "c"} {
		s.read <- true
		s.expect(t, want)
	}
	s.read <- false
	p.expect("head 1 200")
}

// Clients of both versions get the response of a handler that reads the whole body.
func TestAllUploadsClient(t *testing.T) {
	t.Parallel()
	addr := serveAllUploads(t, gather, wandler.Config{})
	rng := rand.New(rand.NewSource(1))
	for name, client := range map[string]*http.Client{"1.1": http.DefaultClient, "2": h2Client(t)} {
		for _, size := range []int{0, 1, 100, 16384, 65535, 65536, 300000} {
			for _, known := range []bool{true, false} {
				body := make([]byte, size)
				for i := range body {
					body[i] = byte('a' + rng.Intn(26))
				}
				var reader io.Reader = strings.NewReader(string(body))
				if !known {
					reader = io.MultiReader(reader)
				}
				response, err := client.Post("http://"+addr+"/a", "text/plain", reader)
				if got := bodyOf(t, response, err); got != "POST /a "+string(body) {
					t.Fatalf("HTTP/%s, %d bytes, length known %v: %d bytes", name, size, known, len(got))
				}
			}
		}
		response, err := client.Get("http://" + addr + "/b")
		if got := bodyOf(t, response, err); got != "GET /b " {
			t.Fatalf("HTTP/%s: %q", name, got)
		}
	}
}

// The handler runs before the body has arrived. It gets each part when it has arrived.
func TestHTTP2UploadParts(t *testing.T) {
	t.Parallel()
	s := newSteps()
	p := dialH2(t, serveAllUploads(t, s.serve, wandler.Config{}), setting(4, 65535), headers(1, false, "POST", "/steps"))
	p.expect(hello, grown, "settings ack")
	s.read <- true
	p.send(data(1, false, "ab"))
	s.expect(t, "ab")
	p.send(data(1, false, "c"), pingFrame())
	p.expect(ping8)
	p.send(data(1, false, ""), data(1, false, "de"), pingFrame())
	p.expect(ping8)
	s.read <- true
	s.expect(t, "cde")
	s.read <- true
	p.send(data(1, true, ""))
	s.expect(t, "")
	s.read <- true
	s.expect(t, "")
	s.read <- false
	p.expect("head 1 200", `data 1 "read abcde" end`)
}

// A handler that does not read makes the server keep the window of the body, and no more: 65535 octets, or 1 MiB
// when the handler has read so much that the request is large. The other streams go on. When it reads, the client
// may send more.
func TestHTTP2UploadWindow(t *testing.T) {
	t.Parallel()
	s := newSteps()
	p := dialH2(t, serveAllUploads(t, s.serve, wandler.Config{MaxBody: 1 << 22}), setting(4, 65535), headers(1, false, "POST", "/steps"))
	p.expect(hello, grown, "settings ack")
	part := strings.Repeat("x", 16000)
	p.send(data(1, false, part), data(1, false, part), data(1, false, part))
	p.send(data(1, false, part), data(1, false, strings.Repeat("x", 1535)))
	p.send(window(0, 1<<20))
	stream := uint64(3)
	others := func() {
		t.Helper()
		for range 3 {
			p.send(headers(stream, false, "POST", "/other"), data(stream, false, part), data(stream, true, part))
			for got := p.next(); !strings.HasPrefix(got, fmt.Sprintf("data %d ", stream)) || !strings.HasSuffix(got, " end"); got = p.next() {
				if strings.HasPrefix(got, "window 1 ") || got == "closed" || got == "timeout" {
					t.Fatal(got)
				}
			}
			stream += 2
		}
	}
	others()
	p.send(pingFrame())
	p.expect(ping8)
	s.take(t, strings.Repeat("x", 65535))
	p.expect("window 1 1031041") // the handler has read 48000 octets, and the request is large
	const more = 62
	for range more {
		p.send(data(1, false, strings.Repeat("y", 16384)))
	}
	p.send(pingFrame())
	for got := p.next(); got != ping8; got = p.next() { // the server has read it all
		if !strings.HasPrefix(got, "window 0 ") {
			t.Fatal(got)
		}
	}
	others()
	s.take(t, strings.Repeat("y", more*16384))
	p.send(data(1, true, part))
	s.take(t, part)
	s.read <- false
	for got := p.next(); got != "head 1 200"; got = p.next() {
		if !strings.HasPrefix(got, "window 1 ") {
			t.Fatal(got)
		}
	}
}

// At most Config.MaxLarge requests have a large window. The others go on with the window of the beginning.
func TestHTTP2UploadLarge(t *testing.T) {
	t.Parallel()
	p := dialH2(t, serveAllUploads(t, gather, wandler.Config{MaxLarge: 1, MaxWindow: 100000}), setting(4, 1<<20),
		headers(1, false, "POST", "/a"), headers(3, false, "POST", "/b"))
	p.expect(hello, grown, "settings ack")
	part := strings.Repeat("x", 16384)
	p.send(data(1, false, part), data(1, false, part))
	p.expect("window 1 67233")
	for range 3 {
		p.send(data(3, false, part), data(3, false, part))
		p.expect("window 3 32768")
	}
	p.send(data(1, true, ""))
	p.expect("head 1 200")
}

// A client that sends more than a large window breaks the rules too.
func TestHTTP2UploadOverLargeWindow(t *testing.T) {
	t.Parallel()
	s := newSteps()
	p := dialH2(t, serveAllUploads(t, s.serve, wandler.Config{MaxWindow: 80000}), setting(4, 65535), headers(1, false, "POST", "/steps"))
	p.expect(hello, grown, "settings ack")
	part := strings.Repeat("x", 16000)
	p.send(data(1, false, part), data(1, false, part), data(1, false, part), pingFrame())
	p.expect(ping8)
	s.take(t, part+part+part)
	p.expect("window 1 62465")
	p.send(data(1, false, part), data(1, false, part), data(1, false, part), data(1, false, part), data(1, false, part), pingFrame())
	p.expect(ping8)
	p.send(data(1, false, "x"))
	p.expect("reset 1 3")
	s.read <- true
	s.expect(t, "cut")
}

// A client that sends more than the window breaks the rules.
func TestHTTP2UploadOverWindow(t *testing.T) {
	t.Parallel()
	s := newSteps()
	p := dialH2(t, serveAllUploads(t, s.serve, wandler.Config{}), setting(4, 65535), headers(1, false, "POST", "/steps"))
	p.expect(hello, grown, "settings ack")
	part := strings.Repeat("x", 16384)
	p.send(data(1, false, part), data(1, false, part), data(1, false, part), data(1, false, part))
	p.expect("reset 1 3")
	s.read <- true
	s.expect(t, "cut")
	p.send(data(1, true, part), headers(3, true, "GET", "/"))
	p.expect("head 3 200", `data 3 "GET / " end`)
}

// Padding counts for the window, and the client gets it back though the handler gets nothing.
func TestHTTP2UploadPadding(t *testing.T) {
	t.Parallel()
	s := newSteps()
	p := dialH2(t, serveAllUploads(t, s.serve, wandler.Config{}), setting(4, 65535), headers(1, false, "POST", "/steps"))
	p.expect(hello, grown, "settings ack")
	s.read <- true
	for range 128 {
		p.send(padded(1, false, "", 256))
	}
	p.expect("window 1 1015809")
	p.send(padded(1, true, "a", 100))
	s.expect(t, "a")
	s.read <- false
	p.expect("head 1 200", `data 1 "read a" end`)
}

// The handler answers before the body has arrived. The client hears that it need not send the rest, and the
// connection goes on.
func TestHTTP2UploadRefusedByHandler(t *testing.T) {
	t.Parallel()
	s := newSteps()
	p := dialH2(t, serveAllUploads(t, s.serve, wandler.Config{}), setting(4, 65535), headers(1, false, "POST", "/steps"))
	p.expect(hello, grown, "settings ack")
	s.read <- false
	p.expect("head 1 200", `data 1 "read " end`, "reset 1 0")
	p.send(data(1, false, "late"), headers(3, false, "POST", "/steps"), data(3, false, "abc"))
	s.read <- true
	s.expect(t, "abc")
	s.read <- false
	p.expect("head 3 200", `data 3 "read abc" end`, "reset 3 0")
	p.send(data(3, true, "late"), headers(5, false, "POST", "/a"), data(5, true, "b"))
	p.expect("head 5 200", `data 5 "POST /a b" end`)
}

// What the server answers itself, or refuses without a response.
func TestHTTP2UploadRefusals(t *testing.T) {
	t.Parallel()
	addr := serveAllUploads(t, gather, wandler.Config{MaxBody: 10})
	p := dialH2(t, addr, setting(4, 65535))
	p.expect(hello, grown, "settings ack")
	stream := uint64(1)
	answer := func(status string, code string, frames ...string) {
		t.Helper()
		p.send(frames...)
		text := map[string]string{"413": "Content Too Large\n", "400": "Bad Request\n", "431": "Request Header Fields Too Large\n"}[status]
		if status != "" {
			p.expect(fmt.Sprintf("head %d %s", stream, status), fmt.Sprintf("data %d %q end", stream, text))
		}
		if code != "" {
			p.expect(fmt.Sprintf("reset %d %s", stream, code))
		}
		stream += 2
	}
	// too long, with the end of the content and without
	answer("413", "0", headers(stream, false, "POST", "/"), data(stream, false, "12345678901"))
	answer("413", "", headers(stream, false, "POST", "/"), data(stream, false, "1234567890"), data(stream, true, "1"))
	answer("", "8", headers(stream, false, "POST", "/", length(11)))
	// other lengths than the client has said
	answer("400", "", headers(stream, false, "POST", "/", length(5)), data(stream, true, "1234"))
	answer("400", "", headers(stream, false, "POST", "/", length(5)), data(stream, true, "123456"))
	answer("", "1", headers(stream, false, "POST", "/", length(5)), data(stream, false, "123456"))
	answer("", "1", headers(stream, false, "POST", "/", hpack.Field{Name: "content-length", Value: "x"}))
	answer("400", "", headers(stream, false, "POST", "/", length(5)), data(stream, false, "1234"), section(stream, true, hpack.Field{Name: "a", Value: "b"}))
	// no request
	answer("", "1", headers(stream, false, "POST", "x"))
	answer("400", "", headers(stream, true, "POST", "x"))
	// trailers
	answer("400", "", headers(stream, false, "POST", "/"), section(stream, true, hpack.Field{Name: ":a", Value: "b"}))
	answer("400", "1", headers(stream, false, "POST", "/"), section(stream, false, hpack.Field{Name: "a", Value: "b"}))
	p.send(headers(stream, false, "POST", "/", length(5)), data(stream, false, "12345"), section(stream, true, hpack.Field{Name: "a", Value: "b"}))
	p.expect(fmt.Sprintf("head %d 200", stream), fmt.Sprintf("data %d %q end", stream, "POST / 12345"))
}

// The client resets the stream, or is gone.
func TestHTTP2UploadCut(t *testing.T) {
	t.Parallel()
	s := newSteps()
	p := dialH2(t, serveAllUploads(t, s.serve, wandler.Config{}), setting(4, 65535), headers(1, false, "POST", "/steps"))
	p.expect(hello, grown, "settings ack")
	s.read <- true
	p.send(rst(1))
	s.expect(t, "cut")
	p.send(headers(3, false, "POST", "/steps"), data(3, false, "ab"))
	s.read <- true
	s.expect(t, "ab")
	s.read <- true
	p.conn.Close()
	s.expect(t, "cut")
}

// A client that stops sending holds the handler for config.RequestSeconds and a few ticks.
func TestHTTP2UploadTimeout(t *testing.T) {
	t.Parallel()
	s := newSteps()
	p := dialH2(t, serveAllUploads(t, s.serve, wandler.Config{RequestSeconds: 5}), setting(4, 65535), headers(1, false, "POST", "/steps"))
	p.expect(hello, grown, "settings ack")
	for range 3 {
		s.read <- true
		time.Sleep(300 * time.Millisecond)
		p.send(data(1, false, "a"))
		s.expect(t, "a")
	}
	s.read <- true
	s.expect(t, "cut")
	p.expect("reset 1 2")
	p.send(headers(3, true, "GET", "/"))
	p.expect("head 3 200", `data 3 "GET / " end`)
}

// A handler that has read the whole body may send parts of the response. Before that, Flush does nothing.
func TestHTTP2UploadFlush(t *testing.T) {
	t.Parallel()
	addr := serveAllUploads(t, func(w *wandler.ResponseWriter, r *wandler.Request, body *wandler.Upload) {
		w.Write("a")
		if !w.Flush() {
			t.Error("Flush has failed")
		}
		for {
			part, ok := body.Read()
			if !ok || part == "" {
				break
			}
			w.Write(part)
		}
		w.Flush()
		w.Write("z")
	}, wandler.Config{})
	p := dialH2(t, addr, setting(4, 65535), headers(1, false, "POST", "/"))
	p.expect(hello, grown, "settings ack")
	p.send(data(1, true, "b"))
	p.expect("head 1 200", `data 1 "ab"`, `data 1 "z" end`)
	p.send(headers(3, true, "GET", "/"))
	p.expect("head 3 200", `data 3 "a"`, `data 3 "z" end`)
	p.send(headers(5, false, "HEAD", "/"), data(5, true, ""))
	p.expect("head 5 200 end")
}

// The server keeps little of a long body, and of many that nobody reads.
func TestHTTP2UploadMemory(t *testing.T) {
	const size = 200 << 20
	var most uint64
	addr := serveAllUploads(t, func(w *wandler.ResponseWriter, r *wandler.Request, body *wandler.Upload) {
		total, parts := 0, 0
		for {
			part, ok := body.Read()
			if !ok {
				return
			}
			if part == "" {
				break
			}
			total += len(part)
			if parts++; parts%500 == 0 {
				var m runtime.MemStats
				runtime.ReadMemStats(&m)
				most = max(most, m.HeapAlloc)
			}
		}
		w.Write(fmt.Sprint(total))
	}, wandler.Config{MaxBody: size})
	runtime.GC() // what other tests have left does not count
	begin := time.Now()
	response, err := h2Client(t).Post("http://"+addr+"/", "text/plain", io.LimitReader(zeros{}, size))
	if got := bodyOf(t, response, err); got != fmt.Sprint(size) {
		t.Fatalf("the handler has got %s", got)
	}
	t.Logf("%d MB in %v, %d MB of memory", size>>20, time.Since(begin), most>>20)
	if most > 40<<20 {
		t.Errorf("%d MB of memory", most>>20)
	}
}
