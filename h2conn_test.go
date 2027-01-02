package wandler_test

import (
	"bytes"
	"fmt"
	"io"
	"net"
	"net/http"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/h2"
	"github.com/iasakura/wandler/hpack"
	"github.com/iasakura/wandler/tcp"
)

// h2Client is a client of the standard library that speaks HTTP/2 without TLS.
func h2Client(t *testing.T) *http.Client {
	t.Helper()
	var protocols http.Protocols
	protocols.SetUnencryptedHTTP2(true)
	transport := &http.Transport{Protocols: &protocols}
	t.Cleanup(transport.CloseIdleConnections)
	return &http.Client{Transport: transport, Timeout: 20 * time.Second}
}

// serveAllWith is serveAll with a configuration.
func serveAllWith(t *testing.T, h wandler.HandlerFunc, config wandler.Config) string {
	t.Helper()
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	number := tcp.AddListener(l)
	t.Cleanup(func() { tcp.CloseListener(number) })
	go wandler.ServeAll(number, h, config)
	return l.Addr().String()
}

func bodyOf(t *testing.T, response *http.Response, err error) string {
	t.Helper()
	if err != nil {
		t.Fatal(err)
	}
	defer response.Body.Close()
	body, err := io.ReadAll(response.Body)
	if err != nil {
		t.Fatal(err)
	}
	return string(body)
}

// The HTTP/2 client of the standard library gets the responses of the handler.
func TestHTTP2Client(t *testing.T) {
	addr := serveAllWith(t, func(w *wandler.ResponseWriter, r *wandler.Request) {
		if r.Target == "/none" {
			w.WriteHeader(204)
			return
		}
		w.WriteHeader(201)
		w.AddHeader("X-Cookie", r.Cookie("b"))
		w.Write(r.Method + " " + r.Target + " " + r.Proto + " " + r.Body)
	}, wandler.Config{})
	client := h2Client(t)

	request, _ := http.NewRequest("POST", "http://"+addr+"/a?b", strings.NewReader("hello"))
	request.AddCookie(&http.Cookie{Name: "a", Value: "1"})
	request.AddCookie(&http.Cookie{Name: "b", Value: "2"})
	response, err := client.Do(request)
	if got := bodyOf(t, response, err); got != "POST /a?b HTTP/2.0 hello" {
		t.Errorf("the client received %q", got)
	}
	if response.ProtoMajor != 2 || response.StatusCode != 201 ||
		response.Header.Get("X-Cookie") != "2" || response.Header.Get("Date") == "" ||
		response.Header.Get("Content-Type") != "text/plain; charset=utf-8" {
		t.Errorf("the client received %v %v", response.Status, response.Header)
	}

	response, err = client.Head("http://" + addr + "/head")
	if got := bodyOf(t, response, err); got != "" || response.ContentLength != 20 {
		t.Errorf("HEAD: the client received %q, length %d", got, response.ContentLength)
	}
	response, err = client.Get("http://" + addr + "/none")
	if got := bodyOf(t, response, err); got != "" || response.StatusCode != 204 {
		t.Errorf("204: the client received %q, %s", got, response.Status)
	}
}

// If the handler writes no body for a HEAD request, the response does not say that the body is empty:
// the response to GET has one. The connection goes on.
func TestHTTP2HeadWithoutLength(t *testing.T) {
	addr := serveAllWith(t, func(w *wandler.ResponseWriter, r *wandler.Request) {
		if r.Method == "GET" {
			w.Write("hello")
		}
	}, wandler.Config{})
	client := h2Client(t)
	for _, test := range []struct {
		method string
		length int64
	}{{"HEAD", -1}, {"GET", 5}, {"HEAD", -1}, {"POST", 0}} {
		request, err := http.NewRequest(test.method, "http://"+addr+"/", nil)
		if err != nil {
			t.Fatal(err)
		}
		response, err := client.Do(request)
		bodyOf(t, response, err)
		if response.ProtoMajor != 2 || response.StatusCode != 200 || response.ContentLength != test.length {
			t.Errorf("%s: %s %s, Content-Length %d", test.method, response.Proto, response.Status,
				response.ContentLength)
		}
	}
}

// Bodies that are larger than the windows arrive in both directions, also on many streams at a time.
func TestHTTP2LargeBodies(t *testing.T) {
	addr := serveAllWith(t, func(w *wandler.ResponseWriter, r *wandler.Request) {
		w.Write(r.Body)
	}, wandler.Config{})
	client := h2Client(t)
	var group sync.WaitGroup
	for i := range 20 {
		group.Add(1)
		go func() {
			defer group.Done()
			body := bytes.Repeat([]byte{byte('a' + i)}, 50000*(i+1))
			response, err := client.Post("http://"+addr+"/", "text/plain", bytes.NewReader(body))
			if err != nil {
				t.Error(err)
				return
			}
			defer response.Body.Close()
			got, err := io.ReadAll(response.Body)
			if err != nil || !bytes.Equal(got, body) {
				t.Errorf("stream %d: %d of %d bytes, %v", i, len(got), len(body), err)
			}
		}()
	}
	group.Wait()
}

// The server refuses what is too long, and goes on with the connection.
func TestHTTP2Refusals(t *testing.T) {
	addr := serveAllWith(t, echo, wandler.Config{MaxHead: 2000, MaxBody: 1000})
	client := h2Client(t)
	for range 3 {
		response, err := client.Post("http://"+addr+"/", "text/plain",
			strings.NewReader(strings.Repeat("x", 1001)))
		if got := bodyOf(t, response, err); response.StatusCode != 413 {
			t.Errorf("a long body: %s %q", response.Status, got)
		}
		request, _ := http.NewRequest("GET", "http://"+addr+"/", nil)
		request.Header.Set("Long", strings.Repeat("0", 1500))
		request.Header.Set("Longer", strings.Repeat("0", 1000))
		response, err = client.Do(request)
		if got := bodyOf(t, response, err); response.StatusCode != 431 {
			t.Errorf("a long head: %s %q", response.Status, got)
		}
		response, err = client.Get("http://" + addr + "/fine")
		if got := bodyOf(t, response, err); response.StatusCode != 200 || got != "GET /fine " {
			t.Errorf("after the refusals: %s %q", response.Status, got)
		}
	}
}

// A handler that panics is answered with 500.
func TestHTTP2Panic(t *testing.T) {
	addr := serveAllWith(t, func(w *wandler.ResponseWriter, r *wandler.Request) {
		if r.Target == "/panic" {
			panic("on purpose")
		}
		w.Write("fine")
	}, wandler.Config{})
	client := h2Client(t)
	response, err := client.Get("http://" + addr + "/panic")
	if bodyOf(t, response, err); response.StatusCode != 500 {
		t.Errorf("the client received %s", response.Status)
	}
	response, err = client.Get("http://" + addr + "/")
	if got := bodyOf(t, response, err); got != "fine" {
		t.Errorf("the client received %q", got)
	}
}

// h2Peer is a client that sends the frames that a test says.
type h2Peer struct {
	t       *testing.T
	conn    net.Conn
	reader  *h2.Reader
	decoder *hpack.Decoder
}

// dialH2 connects, and sends the preface and frames.
func dialH2(t *testing.T, addr string, frames ...string) *h2Peer {
	t.Helper()
	conn, err := net.Dial("tcp", addr)
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { conn.Close() })
	conn.SetDeadline(time.Now().Add(10 * time.Second))
	p := &h2Peer{t, conn, h2.NewReader(1 << 20), hpack.NewDecoder()}
	p.send(preface + strings.Join(frames, ""))
	return p
}

func (p *h2Peer) send(frames ...string) {
	io.WriteString(p.conn, strings.Join(frames, "")) // the server may have closed the connection
}

// next describes the next frame of the server, or "closed" if there is none.
func (p *h2Peer) next() string {
	p.t.Helper()
	for {
		verdict, f, err := p.reader.Next()
		switch verdict {
		case h2.NeedMore:
			buf := make([]byte, 20000)
			n, err := p.conn.Read(buf)
			if n == 0 {
				if e, ok := err.(net.Error); ok && e.Timeout() {
					return "timeout"
				}
				return "closed"
			}
			p.reader.Add(string(buf[:n]))
			continue
		case h2.Failed:
			p.t.Fatalf("the server has sent an error: %v", err)
		}
		end := ""
		if f.EndStream {
			end = " end"
		}
		switch f.Type {
		case h2.HeadersFrame:
			fields, _, ok := p.decoder.Decode(f.Data, 1<<20)
			if !ok {
				p.t.Fatal("the server has sent a wrong block")
			}
			return fmt.Sprintf("head %d %s%s", f.Stream, fields[0].Value, end)
		case h2.DataFrame:
			return fmt.Sprintf("data %d %q%s", f.Stream, f.Data, end)
		case h2.ResetFrame:
			return fmt.Sprintf("reset %d %d", f.Stream, f.Code)
		case h2.GoawayFrame:
			return fmt.Sprintf("goaway %d %d", f.Last, f.Code)
		case h2.SettingsFrame:
			if f.Ack {
				return "settings ack"
			}
			return fmt.Sprintf("settings %v", f.Settings)
		case h2.PingFrame:
			return fmt.Sprintf("ping %v %s", f.Ack, f.Data)
		case h2.WindowUpdateFrame:
			return fmt.Sprintf("window %d %d", f.Stream, f.Increment)
		}
		return fmt.Sprintf("frame %d", f.Type)
	}
}

func (p *h2Peer) expect(frames ...string) {
	p.t.Helper()
	for _, want := range frames {
		if got := p.next(); got != want {
			p.t.Fatalf("the server has sent %s, not %s", got, want)
		}
	}
}

// headers is a HEADERS frame for a request, with more fields after the usual ones.
func headers(stream uint64, end bool, method string, path string, more ...hpack.Field) string {
	return section(stream, end, append([]hpack.Field{
		{Name: ":method", Value: method}, {Name: ":scheme", Value: "http"},
		{Name: ":path", Value: path}, {Name: ":authority", Value: "x"}}, more...)...)
}

func section(stream uint64, end bool, fields ...hpack.Field) string {
	return h2.EncodeBlock(stream, end, hpack.Encode(fields), 16384)
}

func data(stream uint64, end bool, content string) string {
	return h2.Encode(h2.Frame{Type: h2.DataFrame, Stream: stream, EndStream: end, Data: content})
}

func window(stream uint64, increment uint64) string {
	return h2.Encode(h2.Frame{Type: h2.WindowUpdateFrame, Stream: stream, Increment: increment})
}

func setting(id uint64, value uint64) string {
	return h2.Encode(h2.Frame{Type: h2.SettingsFrame, Settings: []h2.Setting{{ID: id, Value: value}}})
}

func rst(stream uint64) string {
	return h2.Encode(h2.Frame{Type: h2.ResetFrame, Stream: stream, Code: h2.Cancel})
}

const hello = "settings [{3 100}]"

// grown is what the server adds to the window of the connection: it has 1 GiB then.
const grown = "window 0 1073676289"

// turn is a step of a test with an h2Peer: the client sends frames, and waits for those of the server.
type turn struct {
	sent     []string
	received []string
}

// What the server answers to some frames, frame by frame. After the last one it waits, or it has
// closed the connection.
//
// The handlers of a connection run while the server reads on, so a test that needs a response before
// the next frame waits for it.
func TestHTTP2Frames(t *testing.T) {
	const shortPriority = "\x00\x00\x04\x02\x00\x00\x00\x00\x01\x00\x00\x00\x00" // on stream 1
	addr := serveAllWith(t, echo, wandler.Config{MaxBody: 50000})
	const ack = "settings ack"
	ping := h2.Encode(h2.Frame{Type: h2.PingFrame, Data: "12345678"})
	for name, test := range map[string][]turn{
		"a request": {{[]string{settings, headers(1, true, "GET", "/a")},
			[]string{hello, grown, ack, "head 1 200", `data 1 "GET /a " end`}}},
		"ping": {{[]string{settings, ping}, []string{hello, grown, ack, "ping true 12345678"}}},
		"interleaved streams": {
			{[]string{settings, headers(1, false, "POST", "/a"), headers(3, false, "POST", "/b"),
				data(1, false, "1"), data(3, true, "3")},
				[]string{hello, grown, ack, "head 3 200", `data 3 "POST /b 3" end`}},
			{[]string{data(1, true, "2")}, []string{"head 1 200", `data 1 "POST /a 12" end`}}},
		"trailers": {{[]string{settings, headers(1, false, "POST", "/a"), data(1, false, "1"),
			section(1, true, hpack.Field{Name: "x", Value: "y"})},
			[]string{hello, grown, ack, "head 1 200", `data 1 "POST /a 1" end`}}},
		"a client that waits for 100 Continue": {{[]string{settings, headers(1, false, "POST", "/a",
			hpack.Field{Name: "expect", Value: "100-continue"}), data(1, true, "1")},
			[]string{hello, grown, ack, "head 1 100", "head 1 200", `data 1 "POST /a 1" end`}}},
		"small windows": {
			{[]string{setting(4, 3), headers(1, true, "GET", "/a")},
				[]string{hello, grown, ack, "head 1 200", `data 1 "GET"`}},
			{[]string{window(1, 2), window(1, 1), window(1, 100)},
				[]string{`data 1 " /"`, `data 1 "a"`, `data 1 " " end`}}},
		"a window that SETTINGS opens": {
			{[]string{setting(4, 0), headers(1, true, "GET", "/a")}, []string{hello, grown, ack, "head 1 200"}},
			{[]string{headers(3, true, "GET", "/b")}, []string{"head 3 200"}},
			{[]string{setting(4, 4)}, []string{ack, `data 1 "GET "`, `data 3 "GET "`}}},
		"a reset while sending": {
			{[]string{setting(4, 1), headers(1, true, "GET", "/a")},
				[]string{hello, grown, ack, "head 1 200", `data 1 "G"`}},
			{[]string{rst(1), window(1, 9), ping}, []string{"ping true 12345678"}}},
		"malformed": {{[]string{settings, headers(1, true, "GET", "a"), headers(3, true, "GET", "/b")},
			[]string{hello, grown, ack, "head 1 400", `data 1 "Bad Request\n" end`, "head 3 200",
				`data 3 "GET /b " end`}}},
		"refused before the end": {{[]string{settings, headers(1, false, "POST", "/"),
			section(1, false, hpack.Field{Name: "x", Value: "y"}), data(1, false, "later"), data(1, true, ""), ping},
			[]string{hello, grown, ack, "head 1 400", `data 1 "Bad Request\n" end`, "reset 1 1", "ping true 12345678"}}},
		"wrong trailers before the end": {{[]string{settings, headers(1, false, "POST", "/"),
			section(1, false, hpack.Field{Name: ":path", Value: "/a"}), ping},
			[]string{hello, grown, ack, "head 1 400", `data 1 "Bad Request\n" end`, "reset 1 1", "ping true 12345678"}}},
		"wrong trailers at the end": {{[]string{settings, headers(1, false, "POST", "/"),
			section(1, true, hpack.Field{Name: ":path", Value: "/a"}), ping},
			[]string{hello, grown, ack, "head 1 400", `data 1 "Bad Request\n" end`, "ping true 12345678"}}},
		"a short PRIORITY": {
			{[]string{settings, headers(1, false, "POST", "/a"), shortPriority, ping},
				[]string{hello, grown, ack, "reset 1 6", "ping true 12345678"}},
			{[]string{headers(3, true, "GET", "/b")}, []string{"head 3 200", `data 3 "GET /b " end`}},
			// Nothing may be sent on a stream that is closed (section 5.1).
			{[]string{strings.Replace(shortPriority, "\x01", "\x03", 1), ping}, []string{"ping true 12345678"}}},
		"a long upload": {{[]string{settings, headers(1, false, "POST", "/"), data(1, false, strings.Repeat("x", 16384)),
			data(1, false, strings.Repeat("x", 16384)), data(1, false, strings.Repeat("x", 16384)),
			data(1, false, strings.Repeat("x", 16384))},
			[]string{hello, grown, ack, "window 1 1015809", "head 1 413",
				`data 1 "Content Too Large\n" end`, "reset 1 0"}}},
		"data after the end": {
			{[]string{settings, headers(1, true, "GET", "/a")},
				[]string{hello, grown, ack, "head 1 200", `data 1 "GET /a " end`}},
			{[]string{data(1, true, "x"), ping}, []string{"reset 1 5", "ping true 12345678"}}},
		"a window that is too large": {{[]string{settings, headers(1, false, "POST", "/a"),
			window(1, 1<<31-1), ping}, []string{hello, grown, ack, "reset 1 3", "ping true 12345678"}}},
		"an unknown frame": {{[]string{settings, "\x00\x00\x01\x40\x00\x00\x00\x00\x00x", ping},
			[]string{hello, grown, ack, "ping true 12345678"}}},

		"no settings":            {{[]string{ping}, []string{hello, grown, "goaway 0 1", "closed"}}},
		"wrong settings":         {{[]string{setting(5, 1)}, []string{hello, grown, "goaway 0 1", "closed"}}},
		"a wrong window setting": {{[]string{setting(4, 1<<31)}, []string{hello, grown, "goaway 0 3", "closed"}}},
		"a connection window that is too large": {{[]string{settings, window(0, 1<<31-1)},
			[]string{hello, grown, ack, "goaway 0 3", "closed"}}},
		"a wrong block": {{[]string{settings, h2.EncodeBlock(1, true, "\xff\xff\xff\xff\xff\xff", 16384)},
			[]string{hello, grown, ack, "goaway 0 9", "closed"}}},
		"an even stream": {{[]string{settings, headers(2, true, "GET", "/")},
			[]string{hello, grown, ack, "goaway 0 1", "closed"}}},
		"a stream that was skipped": {
			{[]string{settings, headers(3, true, "GET", "/")},
				[]string{hello, grown, ack, "head 3 200", `data 3 "GET / " end`}},
			{[]string{headers(1, true, "GET", "/")}, []string{"goaway 3 5", "closed"}}},
		"data on an idle stream": {{[]string{settings, data(1, true, "x")},
			[]string{hello, grown, ack, "goaway 0 1", "closed"}}},
		"a reset of an idle stream": {{[]string{settings, rst(1)}, []string{hello, grown, ack, "goaway 0 1", "closed"}}},
		"push": {{[]string{settings, "\x00\x00\x04\x05\x04\x00\x00\x00\x01\x00\x00\x00\x02"},
			[]string{hello, grown, ack, "goaway 0 1", "closed"}}},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			whole, cut := dialH2(t, addr), dialH2(t, addr)
			for _, turn := range test {
				whole.send(turn.sent...)
				whole.expect(turn.received...)
				for _, frame := range turn.sent { // and however the octets are cut
					half := len(frame) / 2
					cut.send(frame[:half])
					cut.send(frame[half:])
				}
				cut.expect(turn.received...)
			}
		})
	}
}

// The preface and the frames may arrive octet by octet.
func TestHTTP2Octets(t *testing.T) {
	conn, err := net.Dial("tcp", serveAllWith(t, echo, wandler.Config{}))
	if err != nil {
		t.Fatal(err)
	}
	defer conn.Close()
	conn.SetDeadline(time.Now().Add(10 * time.Second))
	p := &h2Peer{t, conn, h2.NewReader(1 << 20), hpack.NewDecoder()}
	for _, octet := range []byte(preface + settings + headers(1, true, "GET", "/a")) {
		p.send(string([]byte{octet}))
		time.Sleep(100 * time.Microsecond)
	}
	p.expect(hello, grown, "settings ack", "head 1 200", `data 1 "GET /a " end`)
}

// The server resets the streams that are more than it has announced, and serves the others.
func TestHTTP2ManyStreams(t *testing.T) {
	addr := serveAllWith(t, echo, wandler.Config{})
	p := dialH2(t, addr, settings)
	p.expect(hello, grown, "settings ack")
	for i := range uint64(400) {
		p.send(headers(2*i+1, false, "POST", fmt.Sprint("/", i)))
	}
	for i := range uint64(300) {
		p.expect(fmt.Sprintf("reset %d 7", 2*(i+100)+1))
	}
	for i := range uint64(100) {
		p.send(data(2*i+1, true, "x"))
		p.expect(fmt.Sprintf("head %d 200", 2*i+1), fmt.Sprintf(`data %d "POST /%d x" end`, 2*i+1, i))
	}
	p.send(headers(1001, true, "GET", "/"))
	p.expect("head 1001 200", `data 1001 "GET / " end`)
}

// When the listener is closed, ServeAll ends the connections without a request, and waits for the
// others.
func TestHTTP2Stop(t *testing.T) {
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	number := tcp.AddListener(l)
	returned := make(chan struct{})
	go func() {
		wandler.ServeAll(number, wandler.HandlerFunc(echo), wandler.Config{})
		close(returned)
	}()
	idle := dialH2(t, l.Addr().String(), settings)
	idle.expect(hello, grown, "settings ack")
	busy := dialH2(t, l.Addr().String(), settings, headers(1, false, "POST", "/a"))
	busy.expect(hello, grown, "settings ack")
	time.Sleep(50 * time.Millisecond)
	tcp.CloseListener(number)
	idle.expect("goaway 0 0", "closed")
	select {
	case <-returned:
		t.Fatal("ServeAll has returned before the last response")
	case <-time.After(50 * time.Millisecond):
	}
	busy.send(headers(3, true, "GET", "/"), data(1, true, "x"))
	busy.expect("reset 3 7", "head 1 200", `data 1 "POST /a x" end`, "goaway 3 0", "closed")
	<-returned
}

// With Config.MaxLarge 1, the client can send more of one request only: the first of which the server
// has read half a window. When that is over, the next one gets what the client has used of its window
// meanwhile. With Config.MaxWindow 1, the windows have the size that they have at first.
func TestHTTP2Windows(t *testing.T) {
	addr := serveAllWith(t, func(w *wandler.ResponseWriter, r *wandler.Request) {
		w.Write(fmt.Sprint(r.Target, len(r.Body)))
	}, wandler.Config{MaxBody: 200000, MaxLarge: 1, MaxWindow: 1})
	part := strings.Repeat("x", 16384)
	half := func(stream uint64) string { return data(stream, false, part) + data(stream, false, part) }

	p := dialH2(t, addr, settings, headers(1, false, "POST", "/a"), headers(3, false, "POST", "/b"),
		headers(5, false, "POST", "/c"), headers(7, false, "POST", "/d"))
	p.expect(hello, grown, "settings ack")
	p.send(half(3))
	p.expect("window 3 32768") // the request of stream 3 is the large one
	p.send(half(5))
	p.send(data(3, false, part))
	p.send(half(1))
	p.send(data(1, true, "x")) // it fits in the first window of stream 1
	p.expect("head 1 200", `data 1 "/a32769" end`)
	p.send(rst(3))
	p.expect("window 5 32768") // now the request of stream 5 is the large one
	p.send(half(5))
	p.expect("window 5 32768")
	p.send(data(5, true, ""))
	p.expect("head 5 200", `data 5 "/c65536" end`)
	p.send(data(7, true, ""))
	p.expect("head 7 200", `data 7 "/d0" end`)

	// A client that sends more than it may ends its request, and not the others.
	p.send(headers(9, false, "POST", "/e"), headers(11, false, "POST", "/f"), half(9))
	p.expect("window 9 32768")
	p.send(half(11))
	p.send(half(11))
	p.expect("reset 11 3")
	p.send(data(9, true, "x"))
	p.expect("head 9 200", `data 9 "/e32769" end`)
}

// With Config.MaxLarge 2, the client can send more of two requests at the same time. The third one
// waits until one of them is answered.
func TestHTTP2LargeTogether(t *testing.T) {
	addr := serveAllWith(t, func(w *wandler.ResponseWriter, r *wandler.Request) {
		w.Write(fmt.Sprint(r.Target, len(r.Body)))
	}, wandler.Config{MaxBody: 200000, MaxLarge: 2, MaxWindow: 1})
	part := strings.Repeat("x", 16384)
	half := func(stream uint64) string { return data(stream, false, part) + data(stream, false, part) }

	p := dialH2(t, addr, settings, headers(1, false, "POST", "/a"), headers(3, false, "POST", "/b"),
		headers(5, false, "POST", "/c"))
	p.expect(hello, grown, "settings ack")
	p.send(half(1))
	p.expect("window 1 32768")
	p.send(half(3))
	p.expect("window 3 32768")
	p.send(half(5))
	p.send(half(3), half(1))
	p.expect("window 3 32768", "window 1 32768")
	p.send(data(1, true, ""))
	p.expect("head 1 200", `data 1 "/a65536" end`, "window 5 32768") // now those of the streams 3 and 5
	p.send(half(5), half(3))
	p.expect("window 5 32768", "window 3 32768")
	p.send(data(3, true, ""))
	p.expect("head 3 200", `data 3 "/b98304" end`)
	p.send(data(5, true, ""))
	p.expect("head 5 200", `data 5 "/c65536" end`)
}

// until sends what frames returns again and again, until the server ends the connection. It returns
// the last frame.
// A large request has a window of Config.MaxWindow octets. The others have the window of the beginning.
func TestHTTP2LargeWindow(t *testing.T) {
	t.Parallel()
	for _, c := range []struct{ chosen, window int }{{0, 1 << 20}, {1, 1<<16 - 1}, {300000, 300000}, {1 << 40, 1<<31 - 1}} {
		addr := serveAllWith(t, func(w *wandler.ResponseWriter, r *wandler.Request) {
			w.Write(fmt.Sprint(r.Target, len(r.Body)))
		}, wandler.Config{MaxBody: 1 << 22, MaxLarge: 1, MaxWindow: uint64(c.chosen)})
		p := dialH2(t, addr, settings, headers(1, false, "POST", "/a"), headers(3, false, "POST", "/b"))
		p.expect(hello, grown, "settings ack")
		part := strings.Repeat("x", 16384)
		p.send(data(1, false, part), data(1, false, part))
		p.expect(fmt.Sprintf("window 1 %d", 32768+c.window-65535))
		p.send(data(3, false, part), data(3, false, part), data(3, false, part), data(3, false, part))
		p.expect("reset 3 3") // it is not large, and the client has sent one octet too many
		p.send(data(1, true, "x"))
		p.expect("head 1 200", `data 1 "/a32769" end`)
	}
}

func (p *h2Peer) until(frames func() string) string {
	p.t.Helper()
	done := make(chan struct{})
	var group sync.WaitGroup
	group.Add(1)
	go func() {
		defer group.Done()
		for {
			select {
			case <-done:
				return
			case <-time.After(50 * time.Millisecond):
				p.send(frames())
			}
		}
	}()
	defer group.Wait()
	defer close(done)
	last := ""
	for {
		got := p.next()
		if got == "closed" || got == "timeout" {
			return last + " " + got
		}
		last = got
	}
}

// A client that holds back the oldest request cannot keep the others waiting for ever, whatever else
// it sends.
func TestHTTP2Stall(t *testing.T) {
	t.Parallel()
	addr := serveAllWith(t, echo, wandler.Config{RequestSeconds: 1})
	p := dialH2(t, addr, settings, headers(1, false, "POST", "/a"), headers(3, false, "POST", "/b"))
	stream := uint64(3)
	last := p.until(func() string {
		stream += 2
		return headers(stream, true, "GET", "/")
	})
	if !strings.HasPrefix(last, "goaway ") || !strings.HasSuffix(last, " 0 closed") {
		t.Errorf("the server has ended with %s", last)
	}
}

// The limit of time is for requests that arrive, not for the responses and not between requests.
func TestHTTP2Slow(t *testing.T) {
	t.Parallel()
	addr := serveAllWith(t, echo, wandler.Config{RequestSeconds: 1})
	p := dialH2(t, addr, setting(4, 3), headers(1, true, "GET", "/a"))
	p.expect(hello, grown, "settings ack", "head 1 200", `data 1 "GET"`)
	time.Sleep(1500 * time.Millisecond)
	p.send(window(1, 100))
	p.expect(`data 1 " /a " end`)
	time.Sleep(1500 * time.Millisecond)
	p.send(headers(3, true, "GET", "/b"))
	p.expect("head 3 200", `data 3 "GET"`)
	p.send(window(3, 100))
	p.expect(`data 3 " /b " end`)
}

// A client that does not read its response cannot keep the server from stopping.
func TestHTTP2StopLimit(t *testing.T) {
	t.Parallel()
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	number := tcp.AddListener(l)
	returned := make(chan struct{})
	go func() {
		wandler.ServeAll(number, wandler.HandlerFunc(echo), wandler.Config{RequestSeconds: 1})
		close(returned)
	}()
	p := dialH2(t, l.Addr().String(), setting(4, 3), headers(1, true, "GET", "/a"))
	p.expect(hello, grown, "settings ack", "head 1 200", `data 1 "GET"`)
	tcp.CloseListener(number)
	if last := p.until(func() string {
		return h2.Encode(h2.Frame{Type: h2.PingFrame, Data: "12345678"})
	}); last != "goaway 1 0 closed" {
		t.Errorf("the server has ended with %s", last)
	}
	<-returned
}
