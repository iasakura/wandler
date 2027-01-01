package wandler

import (
	"context"
	"crypto/sha256"
	"encoding/binary"
	"encoding/hex"
	"errors"
	"fmt"
	"io"
	"maps"
	"math/rand"
	"net"
	"net/http"
	"net/http/httptrace"
	"slices"
	"strconv"
	"strings"
	"sync"
	"testing"
	"time"
)

// The tests in this file check the specification of HTTP/2 (Wandler/Http/H2 and Wandler/Http/Hpack),
// not the Go code of Wandler. The proofs say that the code does what the specification says, and a
// specification that is not that of the RFCs would make them worthless. So a client and a server that
// have nothing to do with Wandler, those of net/http, speak HTTP/2 here. A relay between them records
// the octets, and the specification has to read from them the requests that the handler got and the
// responses that the client got.

// h2Event is a piece of the octets of a connection, as the server sees it. What the server sends is
// cut into frames.
type h2Event struct {
	connection int
	sent       bool
	octets     []byte
}

// h2Exchange is a client and a server of net/http, and the relay between them.
type h2Exchange struct {
	t         *testing.T
	url       string
	transport *http.Transport
	server    *http.Server
	// rawSettings leaves the SETTINGS frame of the server as it is: see withoutSettings.
	rawSettings bool
	// silentLimit takes SETTINGS_MAX_HEADER_LIST_SIZE out of it too, so that the client sends longer
	// header sections all the same.
	silentLimit bool
	front       net.Listener
	relays      sync.WaitGroup

	mu          sync.Mutex
	connections int
	events      []h2Event
	handlers    map[string]http.HandlerFunc
	requests    map[string]string // what the handler got, of the requests that it read to their end
	responses   map[string]string // what the client got, of the responses that it read to their end
	// The requests that the specification has to refuse, and the status that it gives them. net/http
	// may serve them. A test that has some sends one request after the other on one connection.
	refused map[string]string
	// sentAgain says that the client may send a request again, because the server has reset its stream and
	// not processed it (RFC 9113, 8.7). Then it arrives twice, and is answered once.
	sentAgain bool
	// opened gets an entry for each HEADERS frame that reaches a server of h2sends_test.go.
	opened chan struct{}
}

// startH2 starts a server and a relay, and makes a client. configure may be nil.
func startH2(t *testing.T, configure func(*h2Exchange)) *h2Exchange {
	var protocols http.Protocols
	protocols.SetUnencryptedHTTP2(true)
	x := &h2Exchange{
		t: t,
		transport: &http.Transport{
			Protocols: &protocols, HTTP2: &http.HTTP2Config{},
			DisableCompression: true, ExpectContinueTimeout: time.Minute,
		},
		// The frames, the windows and the table of the header compression are as large as they are
		// without SETTINGS.
		server: &http.Server{
			Protocols:                    &protocols,
			HTTP2:                        &http.HTTP2Config{MaxReadFrameSize: 1 << 14, MaxReceiveBufferPerStream: 1<<16 - 1},
			DisableGeneralOptionsHandler: true,
		},
		handlers:  map[string]http.HandlerFunc{},
		requests:  map[string]string{},
		responses: map[string]string{},
		refused:   map[string]string{},
	}
	x.server.Handler = x
	if configure != nil {
		configure(x)
	}
	listen := func() net.Listener {
		l, err := net.Listen("tcp", "127.0.0.1:0")
		if err != nil {
			t.Fatal(err)
		}
		return l
	}
	behind := listen()
	x.front = listen()
	x.url = "http://" + x.front.Addr().String()
	go x.server.Serve(behind)
	x.relays.Go(func() {
		for {
			client, err := x.front.Accept()
			if err != nil {
				return
			}
			server, err := net.Dial("tcp", behind.Addr().String())
			if err != nil { // The client has made a connection that it did not need, and x stops.
				client.Close()
				return
			}
			x.mu.Lock()
			x.connections++
			connection := x.connections
			x.mu.Unlock()
			x.relays.Go(func() { x.relayRequests(connection, server.(*net.TCPConn), client) })
			x.relays.Go(func() { x.relayResponses(connection, client, server) })
		}
	})
	return x
}

// record adds to the history. What the server receives is recorded before it receives it, and what it
// sends after it has sent it. So the server may have known less than the history says, never more.
func (x *h2Exchange) record(connection int, sent bool, octets []byte) {
	x.mu.Lock()
	defer x.mu.Unlock()
	x.events = append(x.events, h2Event{connection, sent, slices.Clone(octets)})
}

func (x *h2Exchange) relayRequests(connection int, server *net.TCPConn, client net.Conn) {
	defer server.CloseWrite()
	buffer := make([]byte, 20000)
	for {
		// A piece ends anywhere, also in the middle of a frame.
		n, err := client.Read(buffer[:1+rand.Intn(len(buffer))])
		if n > 0 {
			x.record(connection, false, buffer[:n])
			server.Write(buffer[:n])
		}
		if err != nil {
			return
		}
	}
}

func (x *h2Exchange) relayResponses(connection int, client, server net.Conn) {
	defer client.Close()
	defer server.Close()
	for {
		frame := make([]byte, 9)
		if _, err := io.ReadFull(server, frame); err != nil {
			return
		}
		frame = append(frame, make([]byte, int(frame[0])<<16|int(frame[1])<<8|int(frame[2]))...)
		if _, err := io.ReadFull(server, frame[9:]); err != nil {
			return
		}
		if frame[3] == h2SettingsType && frame[4] == 0 && !x.rawSettings {
			frame = x.withoutSettings(frame)
		}
		x.record(connection, true, frame)
		client.Write(frame)
	}
}

// h2SettingsType is the type of a SETTINGS frame (RFC 9113, 6.5).
const h2SettingsType = 4

// withoutSettings takes the settings out of a SETTINGS frame that Wandler's server does not send.
// net/http always sends them. They either have their initial values, or belong to extensions that no
// client here uses, so the connection is the same without them.
func (x *h2Exchange) withoutSettings(frame []byte) []byte {
	initial := map[uint16]uint32{
		1: 4096,      // SETTINGS_HEADER_TABLE_SIZE
		4: 1<<16 - 1, // SETTINGS_INITIAL_WINDOW_SIZE
		5: 1 << 14,   // SETTINGS_MAX_FRAME_SIZE
	}
	kept := slices.Clone(frame[:9])
	for payload := frame[9:]; len(payload) > 0; payload = payload[6:] {
		id, value := binary.BigEndian.Uint16(payload), binary.BigEndian.Uint32(payload[2:])
		switch id {
		case 3, 6: // SETTINGS_MAX_CONCURRENT_STREAMS, SETTINGS_MAX_HEADER_LIST_SIZE
			if id == 3 || !x.silentLimit {
				kept = append(kept, payload[:6]...)
			}
		case 8, 9: // RFC 8441, 3 and RFC 9218, 2.1
		default:
			if value != initial[id] {
				x.t.Errorf("the server sends the setting %d = %d", id, value)
			}
		}
	}
	kept[2] = byte(len(kept) - 9)
	return kept
}

// message is the text by which messages are compared: the first line, the fields sorted by their
// names, and the content.
func message(first string, fields [][2]string, content string) string {
	slices.SortStableFunc(fields, func(f, g [2]string) int { return strings.Compare(f[0], g[0]) })
	var text strings.Builder
	text.WriteString(first + "\n")
	for _, f := range fields {
		fmt.Fprintf(&text, "%s: %s\n", f[0], short(f[1]))
	}
	text.WriteString(short(content))
	return text.String()
}

// short stands for a text in the message of an error.
func short(s string) string {
	if len(s) <= 100 {
		return strconv.Quote(s)
	}
	return fmt.Sprintf("%d octets with the hash %x", len(s), sha256.Sum256([]byte(s)))
}

// fieldsOf are the fields of a header of net/http, with their names as HTTP/2 writes them.
func fieldsOf(header http.Header) [][2]string {
	var fields [][2]string
	for name, values := range header {
		for _, value := range values {
			fields = append(fields, [2]string{strings.ToLower(name), value})
		}
	}
	return fields
}

// readBody is the body of a request as the handler reads it. When the handler has read all of it, the
// request has arrived.
type readBody struct {
	io.ReadCloser
	content strings.Builder
	arrived func(content string)
}

func (b *readBody) Read(p []byte) (int, error) {
	n, err := b.ReadCloser.Read(p)
	b.content.Write(p[:n])
	if err == io.EOF {
		b.arrived(b.content.String())
	}
	return n, err
}

// ServeHTTP notes the request, and lets its own handler answer it.
func (x *h2Exchange) ServeHTTP(w http.ResponseWriter, r *http.Request) {
	id := r.Header.Get("X-Id")
	r.Body = &readBody{ReadCloser: r.Body, arrived: func(content string) {
		header := r.Header.Clone()
		header.Del("Host")
		fields := append(fieldsOf(header), [2]string{"host", r.Host})
		// net/http makes another thing of this field.
		if len(r.Trailer) > 0 {
			names := strings.Join(slices.Sorted(maps.Keys(r.Trailer)), ",")
			fields = append(fields, [2]string{"trailer", names})
		}
		x.mu.Lock()
		defer x.mu.Unlock()
		x.requests[id] = message(r.Method+" "+r.RequestURI+" "+r.Proto, fields, content)
	}}
	x.mu.Lock()
	handler := x.handlers[id]
	x.mu.Unlock()
	handler(w, r)
}

// newRequest makes a request. headers are names and values.
func (x *h2Exchange) newRequest(method, path string, body io.Reader, headers ...string) *http.Request {
	r, err := http.NewRequest(method, x.url+path, body)
	if err != nil {
		x.t.Fatal(err)
	}
	for i := 0; i < len(headers); i += 2 {
		r.Header.Add(headers[i], headers[i+1])
	}
	return r
}

// do sends a request, which handler answers, and reads the response.
func (x *h2Exchange) do(r *http.Request, handler http.HandlerFunc) error {
	x.mu.Lock()
	id := strconv.Itoa(len(x.handlers))
	x.handlers[id] = handler
	x.mu.Unlock()
	r.Header.Set("X-Id", id)
	response, err := x.transport.RoundTrip(r)
	if err != nil {
		return err
	}
	defer response.Body.Close()
	content, err := io.ReadAll(response.Body)
	if err != nil {
		return err
	}
	// A server writes these fields itself, so they are not in a Response of the specification.
	response.Header.Del("Content-Length")
	response.Header.Del("Date")
	x.mu.Lock()
	defer x.mu.Unlock()
	if response.StatusCode == http.StatusRequestHeaderFieldsTooLarge {
		x.refused[id] = "431"
	}
	x.responses[id] = message(strconv.Itoa(response.StatusCode), fieldsOf(response.Header), string(content))
	return nil
}

// must is do for a request that gets its response.
func (x *h2Exchange) must(r *http.Request, handler http.HandlerFunc) {
	x.t.Helper()
	if err := x.do(r, handler); err != nil {
		x.t.Errorf("%s %s: %v", r.Method, r.URL, err)
	}
}

// stop ends the connections, and returns what the relay has recorded.
func (x *h2Exchange) stop() []h2Event {
	x.front.Close()
	x.transport.CloseIdleConnections()
	x.server.Close()
	x.relays.Wait()
	return x.events
}

// h2Said is an event that the specification reads from the octets.
type h2Said struct {
	kind   string // req, bad, resp or junk
	stream string // the connection and the stream
	id     string // of a request
	text   string // as message writes it, or the status of bad
}

func unhex(t *testing.T, digits string) string {
	octets, err := hex.DecodeString(digits)
	if err != nil {
		t.Fatal(err)
	}
	return string(octets)
}

// askHistories asks the specification for the events of histories.
func askHistories(t *testing.T, limits Config, histories ...[]h2Event) [][]h2Said {
	var queries []string
	for _, events := range histories {
		query := strings.Builder{}
		fmt.Fprintf(&query, "h2-history %d %d", limits.MaxHead, limits.MaxBody)
		for _, e := range events {
			direction := "recv"
			if e.sent {
				direction = "send"
			}
			fmt.Fprintf(&query, " %s:%d:%x", direction, e.connection, e.octets)
		}
		queries = append(queries, query.String())
	}
	var all [][]h2Said
	for _, answer := range askModel(t, queries) {
		var said []h2Said
		for event := range strings.SplitSeq(answer, ";") {
			if event == "" {
				continue
			}
			words := strings.Split(event, " ")
			e := h2Said{kind: words[0]}
			if e.kind != "junk" {
				e.stream = words[1] + "/" + words[2]
			}
			fields := func(s string) [][2]string {
				var fields [][2]string
				for field := range strings.SplitSeq(s, ",") {
					if name, value, ok := strings.Cut(field, ":"); ok {
						fields = append(fields, [2]string{unhex(t, name), unhex(t, value)})
					}
				}
				return fields
			}
			switch e.kind {
			case "req":
				all := fields(words[5])
				for _, f := range all {
					if f[0] == "x-id" {
						e.id = f[1]
					}
				}
				// net/http does not show this field to a handler.
				all = slices.DeleteFunc(all, func(f [2]string) bool { return f[0] == "expect" })
				e.text = message(unhex(t, words[3])+" "+unhex(t, words[4])+" "+unhex(t, words[7]),
					all, unhex(t, words[6]))
			case "bad":
				e.text = words[3]
			case "resp":
				e.text = message(words[3], fields(words[4]), unhex(t, words[5]))
			}
			said = append(said, e)
		}
		all = append(all, said)
	}
	return all
}

// frameTypes are the names of the types of frames (RFC 9113, 6).
var frameTypes = []string{"DATA", "HEADERS", "PRIORITY", "RST_STREAM", "SETTINGS", "PUSH_PROMISE", "PING", "GOAWAY",
	"WINDOW_UPDATE", "CONTINUATION"}

// findJunk is the frame of the server that makes the history junk.
func findJunk(t *testing.T, limits Config, events []h2Event) string {
	hasJunk := func(n int) bool {
		said := askHistories(t, limits, events[:n])[0]
		return slices.ContainsFunc(said, func(e h2Said) bool { return e.kind == "junk" })
	}
	low, high := 0, len(events) // no junk in low events, junk in high
	for high-low > 1 {
		if middle := (low + high) / 2; hasJunk(middle) {
			high = middle
		} else {
			low = middle
		}
	}
	frame := events[low].octets
	return fmt.Sprintf("%s with the flags %#x on the stream %d", frameTypes[frame[3]], frame[4],
		binary.BigEndian.Uint32(frame[5:]))
}

// check compares what the specification reads from the octets with what the handler and the client got.
// junk is the frame that the specification does not let Wandler's server send, if there is one: it
// reads no response from there on.
func (x *h2Exchange) check(limits Config, junk string) {
	t := x.t
	t.Helper()
	events := x.stop()
	requests, responses, refused := map[string]string{}, map[string]string{}, map[string]string{}
	streams := map[string]string{}
	hasJunk := false
	for _, e := range askHistories(t, limits, events)[0] {
		switch e.kind {
		case "req":
			if _, before := requests[e.id]; before && !x.sentAgain {
				t.Errorf("the specification reads the request %s twice", e.id)
			}
			requests[e.id], streams[e.stream] = e.text, e.id
		case "bad":
			var connection, stream int
			fmt.Sscanf(e.stream, "%d/%d", &connection, &stream)
			id := strconv.Itoa((stream - 1) / 2)
			refused[id], streams[e.stream] = e.text, id
			delete(x.requests, id)
		case "resp":
			responses[streams[e.stream]] = e.text
		case "junk":
			hasJunk = true
		}
	}
	compare := func(what string, said, got map[string]string, all bool) {
		for id, text := range said {
			if got[id] != text {
				t.Errorf("%s %s\nas the specification reads it:\n%s\nas net/http does:\n%s", what, id, text, got[id])
			}
		}
		for id, text := range got {
			if _, ok := said[id]; !ok && all {
				t.Errorf("the specification does not read %s %s:\n%s", what, id, text)
			}
		}
	}
	compare("request", requests, x.requests, true)
	compare("refused request", refused, x.refused, true)
	compare("response", responses, x.responses, junk == "")
	found := ""
	if hasJunk {
		found = findJunk(t, limits, events)
	}
	if found != junk {
		t.Errorf("the server may not send: %q, want %q", found, junk)
	}
	t.Logf("%d connections, %d events, %d requests and %d responses read", x.connections, len(events), len(requests),
		len(responses))
}

// answer is a handler that reads the request and then gives this response.
func answer(status int, content string, headers ...string) http.HandlerFunc {
	return func(w http.ResponseWriter, r *http.Request) {
		io.ReadAll(r.Body)
		for i := 0; i < len(headers); i += 2 {
			w.Header().Add(headers[i], headers[i+1])
		}
		w.WriteHeader(status)
		io.WriteString(w, content)
	}
}

// randomContent is n octets of any value.
func randomContent(n int) string {
	content := make([]byte, n)
	for i := range content {
		content[i] = byte(rand.Int())
	}
	return string(content)
}

// unknownLength is a body whose length the client does not know.
type unknownLength struct{ io.Reader }

// large are limits that no request here reaches.
var large = Config{MaxHead: 1 << 20, MaxBody: 1 << 24}

func TestH2Interop(t *testing.T) {
	modelPath(t)
	t.Run("Simple", func(t *testing.T) {
		x := startH2(t, nil)
		x.must(x.newRequest("GET", "/", nil), answer(200, "hello"))
		x.must(x.newRequest("GET", "/a/b%20c?d=e&f=%2F&g", nil, "Accept", "text/html, */*;q=0.1"), answer(404, ""))
		x.must(x.newRequest("DELETE", "/?", nil), answer(204, ""))
		x.must(x.newRequest("PURGE", "//a;b=c/../d", nil, "If-None-Match", `"x"`), answer(304, "", "Etag", `"x"`))
		x.must(x.newRequest("PUT", "/", strings.NewReader("")), answer(201, "", "Location", "/new"))
		x.must(x.newRequest("POST", "/", strings.NewReader("a=b")), answer(599, "c"))
		star := x.newRequest("OPTIONS", "", nil)
		star.URL.Path = "*"
		x.must(star, answer(200, "", "Allow", "GET"))
		named := x.newRequest("GET", "/", nil)
		named.Host = "example.org:8080"
		x.must(named, answer(200, "hello", "Content-Type", "text/x"))
		x.check(large, "")
	})
	t.Run("Fields", func(t *testing.T) {
		x := startH2(t, nil)
		x.must(x.newRequest("GET", "/", nil,
			"X-Twice", "1", "X-Twice", "2", "X-Empty", "", "X-Octets", "\xe9\xff\t~ !\"",
			"!#$%&'*+-.^_`|~09aZ", "name", "TE", "trailers", "User-Agent", "", "Authorization", "Basic YTpi",
			"Cookie", "a=b; c=d;e=f", "Cookie", "g=h"),
			answer(200, "", "Set-Cookie", "a=b; Path=/", "Set-Cookie", "c=d", "X-Empty", "", "X-Octets", "\xe9\xff\t~ !\"",
				"!#$%&'*+-.^_`|~09aZ", "name"))
		x.check(large, "")
	})
	t.Run("Head", func(t *testing.T) {
		x := startH2(t, nil)
		x.must(x.newRequest("HEAD", "/", nil), answer(200, ""))
		x.must(x.newRequest("HEAD", "/", nil), answer(200, "hello"))
		x.must(x.newRequest("HEAD", "/", nil), answer(200, "hello", "Content-Length", "5"))
		x.must(x.newRequest("HEAD", "/", nil), answer(200, strings.Repeat("hello", 10000)))
		x.must(x.newRequest("HEAD", "/", nil), answer(304, ""))
		x.must(x.newRequest("GET", "/", nil), answer(200, "hello"))
		x.check(large, "")
	})
	t.Run("Content", func(t *testing.T) {
		x := startH2(t, nil)
		for _, n := range []int{1, 1<<14 - 1, 1 << 14, 1<<14 + 1, 1<<16 - 1, 1 << 16, 200000} {
			body := randomContent(n)
			x.must(x.newRequest("POST", "/", strings.NewReader(body)), answer(200, randomContent(n)))
			x.must(x.newRequest("POST", "/", unknownLength{strings.NewReader(body)}),
				answer(200, randomContent(n), "Content-Length", strconv.Itoa(n)))
		}
		// The response leaves in parts.
		x.must(x.newRequest("GET", "/", nil), func(w http.ResponseWriter, r *http.Request) {
			io.ReadAll(r.Body)
			for range 5 {
				io.WriteString(w, randomContent(rand.Intn(1000)))
				w.(http.Flusher).Flush()
			}
		})
		x.check(large, "")
	})
	t.Run("Trailers", func(t *testing.T) {
		x := startH2(t, nil)
		for _, content := range []string{"", "hello", randomContent(100000)} {
			r := x.newRequest("POST", "/", unknownLength{strings.NewReader(content)})
			r.Trailer = http.Header{"X-Hash": {"1", "2"}, "X-Empty": {""}}
			x.must(r, answer(200, "hello"))
		}
		x.must(x.newRequest("GET", "/", nil), answer(200, ""))
		x.check(large, "")
	})
	t.Run("Concurrent", func(t *testing.T) {
		const requests = 20
		x := startH2(t, nil)
		x.must(x.newRequest("GET", "/", nil), answer(200, "")) // The others use its connection.
		// Every handler waits for the others before it reads its request, and before it answers.
		var started, read, done sync.WaitGroup
		started.Add(requests)
		read.Add(requests)
		for i := range requests {
			done.Go(func() {
				body := unknownLength{strings.NewReader(randomContent(1 + rand.Intn(20000)))}
				x.must(x.newRequest("POST", "/", body), func(w http.ResponseWriter, r *http.Request) {
					started.Done()
					started.Wait()
					io.ReadAll(r.Body)
					read.Done()
					read.Wait()
					answer(200+i, randomContent(rand.Intn(20000)))(w, r)
				})
			})
		}
		done.Wait()
		if x.connections != 1 {
			t.Errorf("%d connections", x.connections)
		}
		x.check(large, "")
	})
	t.Run("Connections", func(t *testing.T) {
		// The server allows few streams on a connection, so the client makes several connections.
		x := startH2(t, func(x *h2Exchange) { x.server.HTTP2.MaxConcurrentStreams, x.sentAgain = 3, true })
		var started, done sync.WaitGroup
		started.Add(8)
		for range 8 {
			done.Go(func() {
				x.must(x.newRequest("GET", "/", nil), func(w http.ResponseWriter, r *http.Request) {
					started.Done()
					started.Wait()
					answer(200, randomContent(1000))(w, r)
				})
			})
		}
		done.Wait()
		if x.connections < 2 {
			t.Errorf("%d connections", x.connections)
		}
		x.check(large, "")
	})
	t.Run("Cancelled", func(t *testing.T) {
		x := startH2(t, func(x *h2Exchange) { x.transport.HTTP2.MaxReceiveBufferPerStream = 30000 })
		cancelled := func(r *http.Request, handler func(w http.ResponseWriter, r *http.Request, cancel func())) {
			ctx, cancel := context.WithCancel(t.Context())
			defer cancel()
			ended := make(chan bool)
			err := x.do(r.WithContext(ctx), func(w http.ResponseWriter, r *http.Request) {
				defer close(ended)
				handler(w, r, cancel)
				<-r.Context().Done() // the RST_STREAM frame has arrived
			})
			if !errors.Is(err, context.Canceled) {
				t.Errorf("the request is not cancelled: %v", err)
			}
			<-ended
		}
		// The request has arrived, and the server has sent nothing.
		cancelled(x.newRequest("GET", "/", nil), func(w http.ResponseWriter, r *http.Request, cancel func()) {
			io.ReadAll(r.Body)
			cancel()
		})
		// Half of the request has arrived.
		content, more := io.Pipe()
		go io.WriteString(more, "hello")
		cancelled(x.newRequest("POST", "/", content), func(w http.ResponseWriter, r *http.Request, cancel func()) {
			io.ReadFull(r.Body, make([]byte, 5))
			cancel()
		})
		// Half of the response has left: the rest does not fit in the window of the client.
		cancelled(x.newRequest("GET", "/", nil), func(w http.ResponseWriter, r *http.Request, cancel func()) {
			io.ReadAll(r.Body)
			time.AfterFunc(50*time.Millisecond, cancel)
			for r.Context().Err() == nil {
				io.WriteString(w, randomContent(1000))
				time.Sleep(time.Millisecond)
			}
		})
		x.must(x.newRequest("GET", "/", nil), answer(200, "hello"))
		x.check(large, "")
	})
	t.Run("Continue", func(t *testing.T) {
		x := startH2(t, nil)
		continues := func(content string) *http.Request {
			return x.newRequest("POST", "/", strings.NewReader(content), "Expect", "100-continue")
		}
		x.must(continues("hello"), answer(200, "hello"))
		x.must(continues(randomContent(100000)), answer(200, randomContent(100000)))
		x.check(large, "")
		// The client does not wait.
		x = startH2(t, func(x *h2Exchange) { x.transport.ExpectContinueTimeout = time.Nanosecond })
		x.must(continues("hello"), func(w http.ResponseWriter, r *http.Request) {
			time.Sleep(20 * time.Millisecond)
			answer(200, "hello")(w, r)
		})
		x.check(large, "")
	})
	t.Run("ManyFields", func(t *testing.T) {
		// The field blocks do not fit in one frame.
		many := func(n int) []string {
			var fields []string
			for i := range n {
				fields = append(fields, fmt.Sprintf("X-%d", i), fmt.Sprintf("%x", randomContent(rand.Intn(100))))
			}
			return append(fields, "X-Long", strings.Repeat("\xff", 20000))
		}
		x := startH2(t, nil)
		for _, n := range []int{10, 100, 400} {
			x.must(x.newRequest("GET", "/", nil, many(n)...), answer(200, "hello", many(n)...))
		}
		x.check(large, "")
	})
	t.Run("Table", func(t *testing.T) {
		// The sizes of the tables that the client and the server allow each other. Each is the smaller
		// one of the two that they are made with.
		for _, size := range []struct{ requests, responses, allowed int }{
			{4096, 4096, 4096}, {1, 1, 4096}, {100, 4096, 100}, {500, 500, 500}, {300, 20000, 20000}, {4096, 1000, 20000},
		} {
			t.Run(fmt.Sprint(size), func(t *testing.T) {
				x := startH2(t, func(x *h2Exchange) {
					x.transport.HTTP2.MaxEncoderHeaderTableSize = size.requests
					x.transport.HTTP2.MaxDecoderHeaderTableSize = size.allowed
					x.server.HTTP2.MaxEncoderHeaderTableSize = size.responses
				})
				// Fields come again, with the same value, with another one, and after they have left the
				// table.
				fields := func() []string {
					var fields []string
					for range rand.Intn(8) {
						i := rand.Intn(30)
						fields = append(fields, fmt.Sprint("X-", i), strings.Repeat(fmt.Sprint(rand.Intn(3)), i*i))
					}
					return fields
				}
				for range 60 {
					x.must(x.newRequest("GET", fmt.Sprint("/", rand.Intn(5)), nil, fields()...),
						answer(200+rand.Intn(5), "", fields()...))
				}
				x.check(large, "")
			})
		}
	})
	t.Run("SmallWindows", func(t *testing.T) {
		// The window of a stream is the first limit in one case, and that of the connection in the other.
		for _, window := range []int{1000, 1 << 20} {
			x := startH2(t, func(x *h2Exchange) {
				x.transport.HTTP2.MaxReceiveBufferPerStream = window
				x.transport.HTTP2.MaxReceiveBufferPerConnection = 1<<16 - 1
			})
			x.must(x.newRequest("GET", "/", nil), answer(200, "")) // The others use its connection.
			var done sync.WaitGroup
			for range 4 {
				done.Go(func() {
					x.must(x.newRequest("GET", "/", nil), answer(200, randomContent(50000)))
				})
			}
			done.Wait()
			x.check(large, "")
		}
	})
	t.Run("LargeFrames", func(t *testing.T) {
		x := startH2(t, func(x *h2Exchange) { x.transport.HTTP2.MaxReadFrameSize = 1 << 17 })
		x.must(x.newRequest("GET", "/", nil), answer(200, randomContent(200000)))
		x.must(x.newRequest("GET", "/", nil), answer(200, "", "X-Long", strings.Repeat("\xff", 20000)))
		x.check(large, "")
	})
	t.Run("Ping", func(t *testing.T) {
		x := startH2(t, func(x *h2Exchange) { x.transport.HTTP2.SendPingTimeout = 5 * time.Millisecond })
		for range 2 {
			x.must(x.newRequest("GET", "/", nil), func(w http.ResponseWriter, r *http.Request) {
				time.Sleep(50 * time.Millisecond)
				answer(200, "hello")(w, r)
			})
		}
		x.check(large, "")
	})
	t.Run("Shutdown", func(t *testing.T) {
		// The server sends GOAWAY, and then the response.
		x := startH2(t, nil)
		ended := make(chan error)
		x.must(x.newRequest("GET", "/", nil), func(w http.ResponseWriter, r *http.Request) {
			go func() { ended <- x.server.Shutdown(t.Context()) }()
			time.Sleep(50 * time.Millisecond)
			answer(200, "hello")(w, r)
		})
		if err := <-ended; err != nil {
			t.Error(err)
		}
		x.check(large, "")
	})
}

// TestH2InteropNotSent sends what Wandler's server never sends. The specification says what Wandler may
// do, which is less than the RFCs allow, so it does not let it send these frames either. The requests
// are read all the same.
func TestH2InteropNotSent(t *testing.T) {
	modelPath(t)
	t.Run("Settings", func(t *testing.T) {
		x := startH2(t, func(x *h2Exchange) { x.rawSettings = true })
		x.must(x.newRequest("POST", "/", strings.NewReader("hello")), answer(200, "hello"))
		x.check(large, "SETTINGS with the flags 0x0 on the stream 0")
	})
	t.Run("Trailers", func(t *testing.T) {
		x := startH2(t, nil)
		x.must(x.newRequest("GET", "/", nil), answer(200, "hello"))
		x.must(x.newRequest("GET", "/", nil), func(w http.ResponseWriter, r *http.Request) {
			w.Header().Set("Trailer", "X-Hash")
			answer(200, "hello")(w, r)
			w.Header().Set("X-Hash", "1")
		})
		x.check(large, "HEADERS with the flags 0x5 on the stream 3")
	})
	t.Run("EarlyHints", func(t *testing.T) {
		x := startH2(t, nil)
		x.must(x.newRequest("GET", "/", nil), func(w http.ResponseWriter, r *http.Request) {
			io.ReadAll(r.Body)
			w.WriteHeader(http.StatusEarlyHints)
			answer(200, "hello")(w, r)
		})
		x.check(large, "HEADERS with the flags 0x4 on the stream 1")
	})
	t.Run("ContinueWithoutContent", func(t *testing.T) {
		// A client must not ask for 100 Continue here (RFC 9110, 10.1.1). net/http lets it, and answers it.
		x := startH2(t, nil)
		x.must(x.newRequest("GET", "/", nil, "Expect", "100-continue"), answer(200, "hello"))
		x.check(large, "HEADERS with the flags 0x4 on the stream 1")
	})
	t.Run("EarlyResponse", func(t *testing.T) {
		x := startH2(t, nil)
		content, more := io.Pipe()
		r := x.newRequest("POST", "/", content)
		// The client sends the content when it has the start of the response.
		r = r.WithContext(httptrace.WithClientTrace(t.Context(), &httptrace.ClientTrace{GotFirstResponseByte: func() {
			go func() {
				io.WriteString(more, "hello")
				more.Close()
			}()
		}}))
		x.must(r, func(w http.ResponseWriter, r *http.Request) {
			w.WriteHeader(200)
			w.(http.Flusher).Flush()
			io.ReadAll(r.Body)
		})
		x.check(large, "HEADERS with the flags 0x4 on the stream 1")
	})
	t.Run("Ping", func(t *testing.T) {
		x := startH2(t, func(x *h2Exchange) { x.server.HTTP2.SendPingTimeout = 20 * time.Millisecond })
		x.must(x.newRequest("GET", "/", nil), func(w http.ResponseWriter, r *http.Request) {
			time.Sleep(50 * time.Millisecond)
			answer(200, "hello")(w, r)
		})
		x.check(large, "PING with the flags 0x0 on the stream 0")
	})
}

// TestH2InteropRefused sends requests that Wandler refuses.
func TestH2InteropRefused(t *testing.T) {
	modelPath(t)
	t.Run("Requests", func(t *testing.T) {
		x := startH2(t, nil)
		// Wandler does not support CONNECT. net/http does.
		x.must(x.newRequest("CONNECT", "", nil), answer(200, "hello"))
		x.refused["0"] = "400"
		// RFC 9113, 8.2.1: "A field value MUST NOT start or end with an ASCII whitespace character". Neither
		// side of net/http minds.
		x.must(x.newRequest("GET", "/", nil, "X-A", " a"), answer(200, "hello"))
		x.refused["1"] = "400"
		x.must(x.newRequest("GET", "/", nil), answer(200, "hello"))
		x.check(large, "")
	})
	t.Run("LongHead", func(t *testing.T) {
		// net/http adds 320 octets to this limit, and measures the header section as the RFC says.
		x := startH2(t, func(x *h2Exchange) { x.server.MaxHeaderBytes, x.silentLimit = 680, true })
		limits := Config{MaxHead: 1000, MaxBody: 1 << 20}
		for n := range 200 {
			for _, content := range []io.Reader{nil, unknownLength{strings.NewReader("hello")}} {
				r := x.newRequest("POST", "/", content, "X-Long", strings.Repeat("a", 500+n))
				x.must(r, answer(200, "hello"))
			}
		}
		if refused := len(x.refused); refused == 0 || refused == 400 {
			t.Errorf("%d of 400 requests are too long", refused)
		}
		x.check(limits, "")
	})
}
