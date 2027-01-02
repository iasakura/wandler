package wandler

import (
	"context"
	"encoding/binary"
	"errors"
	"io"
	"net"
	"net/http"
	"strconv"
	"strings"
	"sync"
	"testing"
	"time"
)

// The tests in this file are about what the specification of HTTP/2 lets a server send (Sends in
// Wandler/Http/H2/Connection.lean). The theorems about a server say that it sends nothing else. If the
// specification allowed something that a client does not understand, they would hold for a server that
// does not work. So a server that is written by hand sends frames that the specification allows, also
// those that no server sends as a rule, and the client of net/http has to read the same responses from
// them. Wandler's code has no part in this either: see h2interop_test.go.

// h2Sender is the server's side of one connection. Its methods run in one goroutine, so the history
// says exactly what it has read when it sends a frame.
type h2Sender struct {
	x          *h2Exchange
	connection int
	client     net.Conn
	gone       bool // The client has closed the connection.

	settings int            // how many SETTINGS frames have arrived
	heads    []uint32       // the streams whose HEADERS frames have arrived
	requests []uint32       // the streams whose requests have arrived
	reset    []uint32       // the streams that the client has reset
	pings    []string       // the PING frames that have arrived and are no answers
	initial  int            // the last SETTINGS_INITIAL_WINDOW_SIZE
	credit   map[uint32]int // the octets by which WINDOW_UPDATE frames and DATA frames have changed the windows
}

// startSender starts a server that treats each connection as sends says, and makes a client for it.
func startSender(t *testing.T, config http.HTTP2Config, sends func(*h2Sender)) *h2Exchange {
	var protocols http.Protocols
	protocols.SetUnencryptedHTTP2(true)
	front, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	x := &h2Exchange{
		t: t, url: "http://" + front.Addr().String(), front: front, server: &http.Server{},
		transport: &http.Transport{
			Protocols: &protocols, HTTP2: &config, DisableCompression: true, ExpectContinueTimeout: time.Minute,
		},
		handlers: map[string]http.HandlerFunc{}, responses: map[string]string{}, refused: map[string]string{},
		opened: make(chan struct{}, 100),
	}
	x.relays.Go(func() {
		for {
			client, err := front.Accept()
			if err != nil {
				return
			}
			x.connections++
			s := &h2Sender{x: x, connection: x.connections, client: client, initial: 1<<16 - 1, credit: map[uint32]int{}}
			x.relays.Go(func() {
				defer client.Close()
				client.SetDeadline(time.Now().Add(20 * time.Second))
				s.read(24) // the preface (RFC 9113, 3.4)
				sends(s)
				s.until(func() bool { return false })
			})
		}
	})
	return x
}

func (s *h2Sender) read(n int) []byte {
	octets := make([]byte, n)
	if _, err := io.ReadFull(s.client, octets); err != nil {
		s.gone = true
		return octets
	}
	s.x.record(s.connection, false, octets)
	return octets
}

// until reads frames until condition holds or the client has gone.
func (s *h2Sender) until(condition func() bool) {
	for !s.gone && !condition() {
		head := s.read(9)
		payload := s.read(int(head[0])<<16 | int(head[1])<<8 | int(head[2]))
		stream := binary.BigEndian.Uint32(head[5:])
		if s.gone {
			return
		}
		switch kind, flags := head[3], head[4]; {
		case kind == 1:
			s.heads = append(s.heads, stream)
			s.x.opened <- struct{}{}
		case kind == 3:
			s.reset = append(s.reset, stream)
		case kind == h2SettingsType && flags == 0:
			s.settings++
			for ; len(payload) > 0; payload = payload[6:] {
				if binary.BigEndian.Uint16(payload) == 4 {
					s.initial = int(binary.BigEndian.Uint32(payload[2:]))
				}
			}
		case kind == 6 && flags == 0:
			s.pings = append(s.pings, string(payload))
		case kind == 8:
			s.credit[stream] += int(binary.BigEndian.Uint32(payload))
		}
		if kind := head[3]; kind <= 1 && head[4]&1 != 0 {
			s.requests = append(s.requests, stream)
		}
	}
}

// arrived waits until n requests have arrived.
func (s *h2Sender) arrived(n int) { s.until(func() bool { return len(s.requests) >= n }) }

// send sends whole frames.
func (s *h2Sender) send(frames string) {
	for len(frames) > 0 && !s.gone {
		n := 9 + (int(frames[0])<<16 | int(frames[1])<<8 | int(frames[2]))
		if frames[3] == 0 {
			s.credit[0] -= n - 9
			s.credit[binary.BigEndian.Uint32([]byte(frames[5:9]))] -= n - 9
		}
		s.x.record(s.connection, true, []byte(frames[:n]))
		io.WriteString(s.client, frames[:n])
		frames = frames[n:]
	}
}

// window is how much of the window of the stream is left, and of that of the connection.
func (s *h2Sender) window(stream uint32) int {
	return min(1<<16-1+s.credit[0], s.initial+s.credit[stream])
}

// h2Settings is a SETTINGS frame, and settingsAck the answer to one.
func h2Settings(settings ...uint32) string {
	var payload []byte
	for i := 0; i < len(settings); i += 2 {
		payload = binary.BigEndian.AppendUint16(payload, uint16(settings[i]))
		payload = binary.BigEndian.AppendUint32(payload, settings[i+1])
	}
	return h2Frame(h2SettingsType, 0, 0, string(payload))
}

var settingsAck = h2Frame(h2SettingsType, 1, 0, "")

// number is a number of 32 bits, which is the payload of some frames.
func number(n uint32) string { return string(binary.BigEndian.AppendUint32(nil, n)) }

func resetStream(stream, code uint32) string       { return h2Frame(3, 0, stream, number(code)) }
func windowUpdate(stream, increment uint32) string { return h2Frame(8, 0, stream, number(increment)) }
func goaway(last, code uint32, debug string) string {
	return h2Frame(7, 0, 0, number(last)+number(code)+debug)
}

// ok is the field block of a response.
func ok(namesAndValues ...string) string {
	return h2Block(append([]string{":status", "200"}, namesAndValues...)...)
}

// head is the HEADERS frame of a response with content after it, and bare that of one without. some is
// a DATA frame with content after it, and data one that ends the response.
func head(stream uint32, block string) string   { return h2Frame(1, 4, stream, block) }
func bare(stream uint32, block string) string   { return h2Frame(1, 5, stream, block) }
func some(stream uint32, content string) string { return h2Frame(0, 0, stream, content) }

// inPieces is a field block in a HEADERS frame and CONTINUATION frames with one octet each.
func inPieces(flags byte, stream uint32, block string) string {
	var frames strings.Builder
	frames.WriteString(h2Frame(1, flags, stream, block[:1]))
	for i := 1; i < len(block); i++ {
		flags := byte(0)
		if i == len(block)-1 {
			flags = 4
		}
		frames.WriteString(h2Frame(9, flags, stream, block[i:i+1]))
	}
	return frames.String()
}

// sendCase is what a server sends once the requests have arrived.
type sendCase struct {
	name string
	// The methods of the requests. They are on the streams 1, 3, 5...
	asks string
	sent string
	// The error of the client, if it does not read the responses. The comment says why the client is wrong.
	refuses string
}

const mostStreams = 1<<31 - 1

var sendCases = []sendCase{
	// 8.1: HEADERS, and DATA if there is content
	{"no content", "GET", bare(1, ok("a", "b")), ""},
	{"content", "GET", head(1, ok("content-length", "4")) + some(1, "ab") + data(1, "cd"), ""},
	{"content without its length", "GET", head(1, ok()) + some(1, "ab") + data(1, "cd"), ""},
	{"the end in an empty frame", "GET", head(1, ok()) + some(1, "ab") + data(1, ""), ""},
	{"only an empty frame", "GET", head(1, ok()) + data(1, ""), ""},
	{"empty frames", "GET", head(1, ok()) + strings.Repeat(some(1, ""), 50) + some(1, "ab") +
		strings.Repeat(some(1, ""), 50) + data(1, "cd"), ""},
	{"one octet in each frame", "GET", head(1, ok()) + strings.Repeat(some(1, "a"), 300) + data(1, "b"), ""},
	{"the largest frame", "GET", head(1, ok()) + data(1, strings.Repeat("a", 1<<14)), ""},
	// 6.1, 6.2: padding and priority
	{"padding of DATA", "GET", head(1, ok()) + h2Frame(0, 8, 1, "\x00ab") + h2Frame(0, 8, 1, "\x03cd\x00\x00\x00") +
		h2Frame(0, 8, 1, "\xff"+strings.Repeat("\x00", 255)) + h2Frame(0, 9, 1, "\x01ef\x00"), ""},
	{"the end in padding", "GET", head(1, ok()) + some(1, "ab") + h2Frame(0, 9, 1, "\x02\x00\x00"), ""},
	{"padding of HEADERS", "GET", h2Frame(1, 0xd, 1, "\x05"+ok("a", "b")+"\x00\x00\x00\x00\x00"), ""},
	{"priority in HEADERS", "GET", h2Frame(1, 0x25, 1, "\x80\x00\x00\x00\xff"+ok("a", "b")), ""},
	{"padding and priority", "GET", h2Frame(1, 0x2c, 1, "\x01\x00\x00\x00\x09\x00"+ok("a", "b")+"\x00") + data(1, "ab"), ""},
	// 6.10: CONTINUATION
	{"CONTINUATION", "GET", inPieces(0, 1, ok("a", "b")) + data(1, "ab"), ""},
	{"END_STREAM and CONTINUATION", "GET", inPieces(1, 1, ok("a", "b")), ""},
	{"empty pieces", "GET", h2Frame(1, 0, 1, "") + h2Frame(9, 0, 1, "") + h2Frame(9, 0, 1, ok("a", "b")) +
		h2Frame(9, 4, 1, "") + data(1, "ab"), ""},
	{"a long field", "GET", h2Frame(1, 1, 1, ok()+"\x00\x01a\x7f\x81\xff\x01"+strings.Repeat("b", 16000)) +
		h2Frame(9, 0, 1, strings.Repeat("c", 1<<14)) + h2Frame(9, 4, 1, strings.Repeat("d", 1<<15-16000-(1<<14))), ""},
	// 5: streams
	{"one after the other", "GET POST PUT", bare(5, ok("a", "1")) + head(1, ok("a", "2")) + data(1, "ab") +
		bare(3, ok("a", "3")), ""},
	{"at the same time", "GET GET GET", head(5, ok("a", "1")) + head(1, ok("a", "2")) + some(1, "ab") + some(5, "cd") +
		bare(3, ok("a", "3")) + some(5, "ef") + data(1, "gh") + data(5, ""), ""},
	// RFC 9110, 9.3.2, 15.3.5, 15.4.5: responses without content
	{"HEAD", "HEAD", bare(1, ok("content-length", "5")), ""},
	{"HEAD and no length", "HEAD", bare(1, ok()), ""},
	{"HEAD and an empty frame", "HEAD", head(1, ok("content-length", "5")) + some(1, "") + data(1, ""), ""},
	{"HEAD and a length of 2^70", "HEAD", bare(1, ok("content-length", "1180591620717411303424")), ""},
	{"204", "GET", bare(1, h2Block(":status", "204", "a", "b")), ""},
	{"204 and an empty frame", "GET", head(1, h2Block(":status", "204")) + data(1, ""), ""},
	{"304", "GET", bare(1, h2Block(":status", "304", "etag", "\"a\"")), ""},
	{"304 and an empty frame", "GET", head(1, h2Block(":status", "304")) + data(1, ""), ""},
	// RFC 9113, 8.1.1: "204 or 304 responses contain no content" and "MAY have a non-zero content-length header
	// field". net/http waits for the content. Wandler's server sends no such length.
	{"304 and a length", "GET", bare(1, h2Block(":status", "304", "content-length", "5")), "unexpected EOF"},
	// 8.3.2, 8.2: the status and the fields
	{"404", "GET", head(1, h2Block(":status", "404")) + data(1, "ab"), ""},
	{"302", "GET", bare(1, h2Block(":status", "302", "location", "/a")), ""},
	{"299", "GET", bare(1, h2Block(":status", "299")), ""},
	{"599", "GET", bare(1, h2Block(":status", "599")), ""},
	{"999", "GET", bare(1, h2Block(":status", "999")), ""},
	{"values", "GET", bare(1, ok("a", "", "b", "c\td e", "c", "\x80\xff", "!#$%&'*+-.^_`|~09az", "d")), ""},
	{"the same name", "GET", bare(1, ok("set-cookie", "a=b", "x", "1", "set-cookie", "c=d", "x", "", "x", "1")), ""},
	{"a date", "GET", bare(1, ok("date", "Fri, 01 Jan 2027 00:00:00 GMT")), ""},
	{"zeros before a length", "GET", head(1, ok("content-length", "0002")) + data(1, "ab"), ""},
	{"a length twice", "GET", head(1, ok("content-length", "2", "content-length", "02")) + data(1, "ab"), ""},
	// 6.5: SETTINGS
	{"SETTINGS in a response", "GET", head(1, ok()) + some(1, "ab") + h2Settings(3, 100, 6, 1<<20) + data(1, "cd"), ""},
	{"SETTINGS with the largest values", "GET", h2Settings(3, 1<<32-1, 6, 1<<32-1) + bare(1, ok()), ""},
	{"a setting twice", "GET GET", h2Settings(3, 0, 3, 100, 6, 1<<20, 6, 1<<21) + bare(1, ok()) + bare(3, ok()), ""},
	{"no more streams", "GET GET", h2Settings(3, 0) + bare(3, ok()) + head(1, ok()) + data(1, "ab"), ""},
	{"no long requests", "GET GET", h2Settings(6, 0) + bare(3, ok()) + head(1, ok()) + data(1, "ab"), ""},
	{"many SETTINGS", "GET", strings.Repeat(h2Settings(), 50) + bare(1, ok()), ""},
	// 6.9: WINDOW_UPDATE
	{"WINDOW_UPDATE", "GET", windowUpdate(0, 1) + windowUpdate(1, 1) + head(1, ok()) + windowUpdate(1, 70000) +
		some(1, "ab") + windowUpdate(0, 70000) + data(1, "cd"), ""},
	{"the largest windows", "GET", windowUpdate(0, mostStreams-(1<<16-1)) + windowUpdate(1, mostStreams-(1<<16-1)) +
		bare(1, ok()), ""},
	// 6.8: GOAWAY. "A server that is attempting to gracefully shut down a connection SHOULD send an initial
	// GOAWAY frame with the last stream identifier set to 2^31-1".
	{"GOAWAY", "GET GET", goaway(3, 0, "") + bare(3, ok("a", "1")) + head(1, ok()) + data(1, "ab"), ""},
	{"GOAWAY twice", "GET", goaway(mostStreams, 0, "") + head(1, ok()) + some(1, "ab") + goaway(1, 0, "a\x00b") +
		data(1, "cd"), ""},
	{"GOAWAY after the response", "GET", head(1, ok()) + data(1, "ab") + goaway(1, 0, ""), ""},
	// RFC 7541: the forms of a field, and the table
	{"fields from the table", "GET GET GET", bare(1, ok()+"\x40\x01a\x01b") + bare(5, "\x88\xbe\x7e\x01c") +
		bare(3, "\x88\xbf\xbe"), ""},
	{"field that is never in a table", "GET", bare(1, ok()+"\x10\x01a\x01b\x1f\x11\x01c"), ""},
	{"new sizes of the table", "GET GET GET", bare(1, ok()+"\x40\x01a\x01b") + bare(3, "\x20\x3f\xe1\x1f"+ok()+"\x40\x01c\x01d") +
		bare(5, "\x3f\x21"+ok()+"\xbe"), ""},
	// RFC 7541, 4.2: if the size changes more than once, "the smallest maximum table size that occurs in that
	// interval MUST be signaled", and the final one. net/http refuses the second if the table has an entry.
	// Wandler's server changes it once in a block, to 0.
	{"two sizes at once", "GET GET", bare(1, ok()+"\x40\x01a\x01b") + bare(3, "\x3f\x21\x3f\xe1\x1f"+ok()+"\xbe"),
		"COMPRESSION_ERROR"},
	{"field that is larger than the table", "GET GET", bare(1, "\x3f\x05"+ok()+"\x40\x01a\x01b\x40\x04abcd\x01e\x40\x01c\x01d\xbe") +
		bare(3, ok()+"\xbe"), ""},
	// RFC 7541, C.6: the examples of responses with Huffman codes, whose table has 256 octets.
	{"the examples of RFC 7541", "GET GET GET", bare(1, "\x3f\xe1\x01\x48\x82\x64\x02\x58\x85\xae\xc3\x77\x1a\x4b\x61\x96\xd0\x7a\xbe\x94\x10"+
		"\x54\xd4\x44\xa8\x20\x05\x95\x04\x0b\x81\x66\xe0\x82\xa6\x2d\x1b\xff\x6e\x91\x9d\x29\xad\x17\x18\x63\xc7\x8f\x0b\x97\xc8\xe9\xae\x82\xae\x43\xd3") +
		bare(3, "\x48\x83\x64\x0e\xff\xc1\xc0\xbf") +
		bare(5, "\x88\xc1\x61\x96\xd0\x7a\xbe\x94\x10\x54\xd4\x44\xa8\x20\x05\x95\x04\x0b\x81\x66\xe0\x84\xa6\x2d\x1b\xff\xc0\x5a\x83\x9b\xd9\xab"+
			"\x77\xad\x94\xe7\x82\x1d\xd7\xf2\xe6\xc7\xb3\x35\xdf\xdf\xcd\x5b\x39\x60\xd5\xaf\x27\x08\x7f\x36\x72\xc1\xab\x27\x0f\xb5\x29\x1f\x95\x87"+
			"\x31\x60\x65\xc0\x03\xed\x4e\xe5\xb1\x06\x3d\x50\x07"), ""},
}

// ask sends requests and returns their errors when all have been answered. It sends each when the HEADERS
// frame of the one before has arrived, so they are on the streams 1, 3, 5...
func (x *h2Exchange) ask(requests ...*http.Request) []error {
	errs := make([]error, len(requests))
	var asked sync.WaitGroup
	for i, r := range requests {
		asked.Go(func() { errs[i] = x.do(r, nil) })
		select {
		case <-x.opened:
		case <-time.After(10 * time.Second):
			x.t.Errorf("the request %d does not arrive", i)
		}
	}
	asked.Wait()
	return errs
}

// requestsWith makes requests with these methods.
func (x *h2Exchange) requestsWith(methods string) []*http.Request {
	var requests []*http.Request
	for method := range strings.FieldsSeq(methods) {
		ctx, cancel := context.WithTimeout(context.Background(), 10*time.Second)
		x.t.Cleanup(cancel)
		requests = append(requests, x.newRequest(method, "/", nil).WithContext(ctx))
	}
	return requests
}

// readResponses stops x and checks that the specification allows all that the server has sent. It returns
// the responses that the specification reads, and how often each request has arrived.
func (x *h2Exchange) readResponses() (map[string]string, map[string]int) {
	x.t.Helper()
	events := x.stop()
	said, streams, arrived := map[string]string{}, map[string]string{}, map[string]int{}
	for _, e := range askHistories(x.t, large, events)[0] {
		switch e.kind {
		case "req":
			streams[e.stream] = e.id
			arrived[e.id]++
		case "resp":
			said[streams[e.stream]] = e.text
		case "bad":
			x.t.Errorf("the specification refuses the request on %s", e.stream)
		case "junk":
			x.t.Errorf("the server may not send: %s", findJunk(x.t, large, events))
		}
	}
	return said, arrived
}

// started sends the first SETTINGS frame, waits for n requests, and acknowledges the client's SETTINGS.
func (s *h2Sender) started(n int) {
	s.send(h2Settings())
	s.arrived(n)
	s.send(settingsAck)
}

func TestH2Sends(t *testing.T) {
	modelPath(t)
	for _, c := range sendCases {
		t.Run(c.name, func(t *testing.T) {
			t.Parallel()
			x := startSender(t, http.HTTP2Config{}, func(s *h2Sender) {
				s.started(len(strings.Fields(c.asks)))
				s.send(c.sent)
			})
			errs := x.ask(x.requestsWith(c.asks)...)
			err := errors.Join(errs...)
			if (err == nil) != (c.refuses == "") || err != nil && !strings.Contains(err.Error(), c.refuses) {
				t.Errorf("the error %v, want %q", err, c.refuses)
			}
			said, _ := x.readResponses()
			for i, err := range errs {
				if id := strconv.Itoa(i); said[id] == "" {
					t.Errorf("the specification does not read the response %d", i)
				} else if err == nil && said[id] != x.responses[id] {
					t.Errorf("response %d\nas the specification reads it:\n%s\nas net/http does:\n%s", i, said[id], x.responses[id])
				}
			}
		})
	}
}

// one sends a request and wants its response.
func (x *h2Exchange) one(method string) {
	x.t.Helper()
	if err := errors.Join(x.ask(x.requestsWith(method)...)...); err != nil {
		x.t.Errorf("%s: %v", method, err)
	}
}

// wantSame checks that the client has read the responses that the specification reads, and as many as it has
// sent requests.
func (x *h2Exchange) wantSame() {
	x.t.Helper()
	said, _ := x.readResponses()
	for i := range len(x.handlers) {
		if id := strconv.Itoa(i); said[id] == "" || said[id] != x.responses[id] {
			x.t.Errorf("response %s\nas the specification reads it:\n%s\nas net/http does:\n%s", id, said[id], x.responses[id])
		}
	}
}

// content sends n octets on the stream, as many at a time as the windows and the largest frame allow, and
// ends it. padded gives each frame padding, which counts.
func (s *h2Sender) content(stream uint32, n, largest int, padded bool) {
	waits := 0
	for n > 0 && !s.gone {
		size := min(s.window(stream), largest)
		if !padded {
			size = min(size, n)
		}
		if size < 2 && padded || size == 0 {
			s.until(func() bool { return s.window(stream) > 1 })
			waits++
			continue
		}
		if padded {
			octets := min(n, max(size-200, 1))
			padding := min(size-octets-1, 255)
			s.send(h2Frame(0, 8, stream, string([]byte{byte(padding)})+randomContent(octets)+strings.Repeat("\x00", padding)))
			n -= octets
			continue
		}
		s.send(some(stream, randomContent(size)))
		n -= size
	}
	s.send(data(stream, ""))
	if waits == 0 {
		s.x.t.Error("the windows have never been empty")
	}
}

// TestH2SendsInTurn is about frames that depend on what the client has said.
func TestH2SendsInTurn(t *testing.T) {
	modelPath(t)
	run := func(name string, config http.HTTP2Config, sends func(*h2Sender), asks func(*h2Exchange)) {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			x := startSender(t, config, sends)
			asks(x)
			x.wantSame()
		})
	}
	get := func(x *h2Exchange) { x.one("GET") }

	// 6.9: content up to the last octet of the windows, and more when the client has made them larger
	small := http.HTTP2Config{MaxReceiveBufferPerStream: 1 << 16, MaxReceiveBufferPerConnection: 1 << 16}
	for _, padded := range []bool{false, true} {
		run("all of the windows, padded: "+strconv.FormatBool(padded), small, func(s *h2Sender) {
			s.started(1)
			s.send(head(1, ok()))
			s.content(1, 500000, 1<<14, padded)
		}, get)
	}
	run("all of the first window", http.HTTP2Config{}, func(s *h2Sender) {
		s.send(h2Settings())
		s.arrived(1)
		// The client has made the window larger. That does not count before the server has said so.
		s.initial = 1<<16 - 1
		s.credit[1], s.credit[0] = 0, 0
		s.send(head(1, ok()))
		for range 3 {
			s.send(some(1, randomContent(1<<14)))
		}
		s.send(some(1, randomContent(1<<14-1)) + data(1, "") + settingsAck)
	}, get)
	run("the end when the window is empty", small, func(s *h2Sender) {
		s.started(2)
		s.send(head(1, ok()) + head(3, ok()))
		for size := 0; s.window(1) > 0; s.send(some(1, randomContent(size))) {
			size = min(s.window(1), 1<<14)
		}
		s.send(data(1, "") + data(3, ""))
	}, func(x *h2Exchange) {
		if err := errors.Join(x.ask(x.requestsWith("GET GET")...)...); err != nil {
			x.t.Error(err)
		}
	})

	// 6.9.1: content that has arrived makes the window smaller, so the server may make it larger by as much.
	run("the largest windows after content", http.HTTP2Config{}, func(s *h2Sender) {
		s.started(1)
		s.send(windowUpdate(0, mostStreams-(1<<16-1)+1000) + bare(1, ok()))
	}, func(x *h2Exchange) {
		if err := x.do(x.newRequest("POST", "/", strings.NewReader(strings.Repeat("a", 1000))), nil); err != nil {
			x.t.Error(err)
		}
	})

	// 4.2, 6.5.3: larger frames, once the client has asked for them and the server has acknowledged it
	run("larger frames", http.HTTP2Config{MaxReadFrameSize: 1 << 20}, func(s *h2Sender) {
		s.started(1)
		long := "\x00\x01a\x7f\x81\xff\x01" + strings.Repeat("b", 1<<15)
		s.send(head(1, ok()+long) + some(1, randomContent(300000)) + data(1, ""))
	}, get)

	// 4.3.1, 6.5.3: the table of the header compression, as the client asks for it
	run("a larger table", http.HTTP2Config{MaxDecoderHeaderTableSize: 1 << 16, MaxReadFrameSize: 1 << 20}, func(s *h2Sender) {
		s.started(2)
		s.send(bare(1, "\x3f\xe1\xff\x03"+ok()+"\x40\x01a\x7f\x81\xff\x01"+strings.Repeat("b", 1<<15)) +
			bare(3, ok()+"\xbe"))
	}, func(x *h2Exchange) {
		if err := errors.Join(x.ask(x.requestsWith("GET GET")...)...); err != nil {
			x.t.Error(err)
		}
	})
	run("a smaller table", http.HTTP2Config{MaxDecoderHeaderTableSize: 64}, func(s *h2Sender) {
		s.started(2)
		s.send(bare(1, "\x3f\x21"+ok()+"\x40\x01a\x01b\x40\x01c\x01d") + bare(3, ok()+"\xbe"))
	}, func(x *h2Exchange) {
		if err := errors.Join(x.ask(x.requestsWith("GET GET")...)...); err != nil {
			x.t.Error(err)
		}
	})

	// 6.7: PING
	run("the answer to PING", http.HTTP2Config{SendPingTimeout: 20 * time.Millisecond, PingTimeout: 10 * time.Second},
		func(s *h2Sender) {
			s.started(1)
			s.send(head(1, ok()) + some(1, "ab"))
			for n := range 3 {
				s.until(func() bool { return len(s.pings) > n })
				s.send(h2Frame(6, 1, 0, s.pings[n]))
			}
			s.send(data(1, "cd"))
		}, get)

	// 8.1: 100 Continue
	for name, interim := range map[string]string{
		"100 Continue":           head(1, h2Block(":status", "100")),
		"100 Continue in pieces": inPieces(0, 1, h2Block(":status", "100")),
	} {
		run(name, http.HTTP2Config{}, func(s *h2Sender) {
			s.send(h2Settings())
			s.until(func() bool { return len(s.heads) > 0 })
			s.send(settingsAck + interim)
			s.arrived(1)
			s.send(head(1, ok()) + data(1, "ab"))
		}, func(x *h2Exchange) {
			if err := x.do(x.newRequest("POST", "/", strings.NewReader("abc"), "Expect", "100-continue"), nil); err != nil {
				x.t.Error(err)
			}
		})
	}

	// 6.8: after GOAWAY the client opens another connection
	run("requests after GOAWAY", http.HTTP2Config{}, func(s *h2Sender) {
		s.started(1)
		s.send(goaway(mostStreams, 0, "") + head(1, ok()) + some(1, "ab") + goaway(1, 0, "") + data(1, "cd"))
	}, func(x *h2Exchange) {
		for range 3 {
			x.one("GET")
		}
	})

	// 5.1: "An endpoint MUST minimally process and then discard any frames" of a stream that it has reset.
	t.Run("a response after the client has gone", func(t *testing.T) {
		t.Parallel()
		x := startSender(t, http.HTTP2Config{}, func(s *h2Sender) {
			s.started(1)
			s.until(func() bool { return len(s.reset) > 0 })
			s.send(head(1, ok()+"\x40\x01a\x01b") + some(1, "ab") + data(1, "cd"))
			s.arrived(2)
			s.send(head(3, ok()+"\xbe") + data(3, "ef")) // The table has the entry of the discarded response.
		})
		ctx, cancel := context.WithCancel(context.Background())
		go func() {
			<-x.opened
			cancel()
			x.opened <- struct{}{}
		}()
		if err := x.do(x.newRequest("GET", "/", nil).WithContext(ctx), nil); !errors.Is(err, context.Canceled) {
			t.Errorf("the error %v", err)
		}
		<-x.opened
		x.one("GET")
		said, _ := x.readResponses()
		if said["1"] == "" || said["1"] != x.responses["1"] {
			t.Errorf("as the specification reads it:\n%s\nas net/http does:\n%s", said["1"], x.responses["1"])
		}
	})
	// 5.4.2: RST_STREAM in place of a response ends one stream, and the others go on.
	t.Run("RST_STREAM", func(t *testing.T) {
		t.Parallel()
		x := startSender(t, http.HTTP2Config{}, func(s *h2Sender) {
			s.started(3)
			s.send(head(1, ok()) + some(1, "ab") + resetStream(3, 2) + head(5, ok()) + some(5, "cd") + resetStream(5, 8) +
				data(1, "ef"))
		})
		errs := x.ask(x.requestsWith("GET GET GET")...)
		if errs[0] != nil || errs[1] == nil || errs[2] == nil {
			t.Errorf("the errors %v", errs)
		}
		said, _ := x.readResponses()
		if len(said) != 1 || said["0"] != x.responses["0"] {
			t.Errorf("as the specification reads them:\n%v\nas net/http does:\n%v", said, x.responses)
		}
	})
}

// notAllowedCases are frames that the specification does not let a server send.
var notAllowedCases = []struct {
	name string
	asks string
	sent string
	junk string // the frame that the server may not send
	says string // the error of the client, or "" if it reads the responses all the same
}{
	// 8.1.1: a response is malformed if content-length "does not equal the sum of the DATA frame payload
	// lengths". No frame could end these responses.
	{"more content than the length", "GET", head(1, ok("content-length", "2")) + some(1, "abc") + resetStream(1, 8),
		"DATA with the flags 0x0 on the stream 1", "more than declared Content-Length"},
	{"more content in the second frame", "GET", head(1, ok("content-length", "2")) + some(1, "ab") + some(1, "c") + resetStream(1, 8),
		"DATA with the flags 0x0 on the stream 1", "more than declared Content-Length"},
	{"content in the response to HEAD", "HEAD", head(1, ok()) + some(1, "ab") + resetStream(1, 8),
		"DATA with the flags 0x0 on the stream 1", ""},
	{"content of a 204", "GET", head(1, h2Block(":status", "204")) + some(1, "ab") + resetStream(1, 8),
		"DATA with the flags 0x0 on the stream 1", "CANCEL"},
	// 6.9.1: "A sender MUST NOT allow a flow-control window to exceed 2^31-1 octets." A client that gets such a
	// frame "MUST terminate either the stream or the connection".
	{"too large a window of the connection", "GET", windowUpdate(0, mostStreams-(1<<16-1)+1) + bare(1, ok()),
		"WINDOW_UPDATE with the flags 0x0 on the stream 0", "FLOW_CONTROL_ERROR"},
	{"too large a window of a stream", "GET", windowUpdate(1, mostStreams-(1<<16-1)) + windowUpdate(1, 1) + bare(1, ok()),
		"WINDOW_UPDATE with the flags 0x0 on the stream 1", "FLOW_CONTROL_ERROR"},
	// 8.7: the server has processed a request whose response has begun.
	{"GOAWAY without a request that has an answer", "GET", head(1, ok()) + some(1, "ab") + goaway(0, 0, ""),
		"GOAWAY with the flags 0x0 on the stream 0", "GOAWAY"},
	{"REFUSED_STREAM for a request that has an answer", "GET", head(1, ok()) + some(1, "ab") + resetStream(1, 7),
		"RST_STREAM with the flags 0x0 on the stream 1", "REFUSED_STREAM"},
	// 8.1: the server says NO_ERROR only after a complete response.
	{"NO_ERROR before the end of a response", "GET", head(1, ok()) + some(1, "ab") + resetStream(1, 0),
		"RST_STREAM with the flags 0x0 on the stream 1", "NO_ERROR"},
	{"NO_ERROR in place of a response", "GET", resetStream(1, 0),
		"RST_STREAM with the flags 0x0 on the stream 1", "NO_ERROR"},
}

func TestH2SendsNotAllowed(t *testing.T) {
	modelPath(t)
	for _, c := range notAllowedCases {
		t.Run(c.name, func(t *testing.T) {
			t.Parallel()
			x := startSender(t, http.HTTP2Config{}, func(s *h2Sender) {
				s.started(1)
				s.send(c.sent)
			})
			err := errors.Join(x.ask(x.requestsWith(c.asks)...)...)
			if (err == nil) != (c.says == "") || err != nil && !strings.Contains(err.Error(), c.says) {
				t.Errorf("the error %v, want %q", err, c.says)
			}
			if junk := findJunk(t, large, x.stop()); junk != c.junk {
				t.Errorf("the server may not send: %q, want %q", junk, c.junk)
			}
		})
	}
}

// lenientCases are frames that the specification allows and the RFC does not. So a theorem that says that a
// server sends what the specification allows does not rule them out.
var lenientCases = []struct {
	name  string
	asks  string
	sent  string
	times int // how often the request arrives
}{
	// 8.7: "If frames that are on a stream are passed to the application layer for any stream, then
	// REFUSED_STREAM MUST NOT be used for that stream, and a GOAWAY frame MUST include a stream identifier that
	// is greater than or equal to the given stream identifier." The octets do not show whether the server has
	// called a handler. The client sends the request again, whatever its method is, so it may be served twice.
	// See "Where the rules are lenient" in Wandler/Http/H2/Connection.lean.
	{"REFUSED_STREAM for a request that has arrived", "POST", resetStream(1, 7), 2},
	{"GOAWAY without a request that has arrived", "POST", goaway(0, 0, ""), 2},
	// 5.1: "An endpoint MUST NOT send frames other than PRIORITY on a closed stream." net/http discards them.
	{"RST_STREAM on a closed stream", "GET", bare(1, ok()) + resetStream(1, 8) + resetStream(1, 8), 1},
	// 8.1: a server may say NO_ERROR if it has sent the response "prior to the client sending an entire request". A
	// server that answers before it has read the end does not know whether the end has arrived.
	{"NO_ERROR after the response to a request that has arrived", "GET", bare(1, ok()) + resetStream(1, 0), 1},
	{"WINDOW_UPDATE on a closed stream", "GET", bare(1, ok()) + windowUpdate(1, 1), 1},
}

func TestH2SendsLenient(t *testing.T) {
	modelPath(t)
	for _, c := range lenientCases {
		t.Run(c.name, func(t *testing.T) {
			t.Parallel()
			x := startSender(t, http.HTTP2Config{}, func(s *h2Sender) {
				s.started(1)
				if s.connection == 1 {
					s.send(c.sent)
					s.arrived(2)
				}
				for _, stream := range s.requests {
					if s.connection > 1 || stream > 1 {
						s.send(bare(stream, ok()))
					}
				}
			})
			if err := errors.Join(x.ask(x.requestsWith(c.asks)...)...); err != nil {
				t.Error(err)
			}
			if _, arrived := x.readResponses(); arrived["0"] != c.times {
				t.Errorf("the request arrives %d times, want %d", arrived["0"], c.times)
			}
		})
	}
}
