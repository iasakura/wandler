package wandler

import (
	"sync"

	"github.com/iasakura/wandler/h2"
	"github.com/iasakura/wandler/hpack"
	"github.com/iasakura/wandler/tcp"
)

// The connections of HTTP/2 (RFC 9113). One goroutine reads a connection: it reads the frames of the
// client one after the other, and when the last frame of a request has arrived, it starts a goroutine
// that calls the handler and sends the response (handle). So the handlers of a connection run at the
// same time, and the server goes on reading while they run.
//
// These goroutines share the connection under a lock (h2Link). Whoever holds it sends whole frames.
// The goroutine that reads waits for octets without the lock (tcp.Wait), and takes them with it. Only
// this goroutine refuses a stream or ends the connection (RST_STREAM with REFUSED_STREAM, GOAWAY), and
// never a stream whose request a handler has got.
//
// What the server keeps of a connection is Serial in Wandler/Http/H2/Serial.lean.
//
// Requests may arrive at the same time, each on its stream. The client can send the first firstWindow
// octets of the content of each. It can send more of config.MaxLarge of them only, the large ones
// (advance), and another one is large only when the handler of one of them has returned. So a
// connection keeps at most maxBody octets for each of these requests, and firstWindow for each of the
// others.
//
// The windows of the streams limit what the server keeps, and the window of the connection does not: the server
// reads all that arrives, and gives the client its octets back at once (consume), whatever the handlers do.
// So the connection begins with a window of connWindow octets, and a request does not wait for another one
// because of it. The window of a large request has largeWindow octets.

// maxStreams is how many streams a client may have open at a time. The server announces it as
// SETTINGS_MAX_CONCURRENT_STREAMS, and resets a stream that is one too many.
const maxStreams uint64 = 100

// maxDiscarding is how many streams the server remembers on which the client may still send.
const maxDiscarding uint64 = 100

// maxWindow is the largest size of a flow-control window (section 6.9.1).
const maxWindow uint64 = 1<<31 - 1

// firstWindow is the size of the windows of a new connection and of a new stream (section 6.9.2). The server
// does not announce another one with SETTINGS_INITIAL_WINDOW_SIZE, which the client would hear of only after it
// may have sent content. It makes windows larger with WINDOW_UPDATE.
const firstWindow uint64 = 65535

// grantAfter is how many octets of content the server reads before it lets the client send as many
// more on the stream of a large request.
const grantAfter uint64 = 32768

// connWindow is how large the server makes the window of the connection, as soon as it has sent its settings.
const connWindow uint64 = 1 << 30

// h2ReadSize is the most that the server reads at once. It is more than a few DATA frames, which have up to 16393
// octets each, since every read is a call of the operating system.
const h2ReadSize uint64 = 65536

// refillAfter is how many octets of content the server reads before it lets the client send as many more on the
// connection.
const refillAfter uint64 = 1 << 20

// noDeadline stands for no limit: package tcp makes over a century of it.
const noDeadline uint64 = 1 << 32

// idleSeconds is for how long a client may send nothing: the limit of package tcp on a connection for
// which SetIdleTimeout was not called.
const idleSeconds uint64 = 60

// How far the server is with a stream: Progress in Wandler/Http/H2/Serial.lean.
const (
	// The request is arriving.
	receiving uint64 = 0
	// The header section of the response has left, and a part of its content has not.
	sending uint64 = 1
	// The server has nothing more to do with the stream, but the client may still send on it.
	discarding uint64 = 2
	// The server forgets the stream.
	closed uint64 = 3
	// A handler has got the request, and has not returned. If it has called Flush, a part of the response
	// has left.
	handling uint64 = 4
)

// An h2Stream is a stream that the client or the server has not ended.
type h2Stream struct {
	id       uint64
	progress uint64
	ended    bool   // the client has sent END_STREAM
	credit   uint64 // how many octets of DATA the client has allowed with WINDOW_UPDATE
	sent     uint64 // how many octets of DATA the server has sent
	consumed uint64 // how many octets of DATA the server has read since it last let the client send more
	// The request, while progress is receiving.
	fields  []hpack.Field
	content []byte
	// What has not left of the content of the response, while progress is sending. While progress is
	// handling, what has not left of the part that the handler has given to Flush.
	rest string
	// The request that a handler is answering, while progress is handling.
	job *h2Job
	// large says that the server has let the client send more of the content of the request than
	// firstWindow octets. The window of the stream has largeWindow octets then.
	large bool
	// malformed says that the request is malformed, and the response a 400.
	malformed bool
}

// An h2Job is a request that a handler is answering. It does not change.
type h2Job struct {
	stream   uint64   // on which the response goes
	headOnly bool     // the request is a HEAD request, whose response is sent without its content
	entry    LogEntry // what startEntry has returned for the request
	body     *h2Body  // the body of the request, if the handler reads it while it arrives, or nil
}

// An h2Link is what the goroutines of a connection of HTTP/2 share: the one that reads it, and those
// of its handlers.
type h2Link struct {
	server *server
	c      *conn
	number uint64 // for package tcp
	conn   *h2Conn
	log    *h2Log
	// uploads is the handler of ServeAllUploads, which is called when the head of a request has arrived
	// (h2upload.go). It is nil for ServeAll.
	uploads UploadHandler
	mu      sync.Mutex
	// mu protects conn and what follows.
	//
	// dead says that nothing is sent on the connection any more: a write has failed, or the server has
	// sent GOAWAY.
	dead bool
	// deaf says that the server reads no more of the connection, so the windows do not grow.
	deaf bool
	// waiting is how many handlers wait in Flush until more may leave. While there are some, ticks grows
	// as time passes, and a goroutine is ticking (tick in h2flush.go).
	waiting uint64
	ticking bool
	ticks   uint64
	// jobs are the requests whose handlers have not returned, also those of streams that are over.
	jobs  map[*h2Job]bool
	ended *sync.Cond // signalled when jobs becomes empty
	moved *sync.Cond // the same as in conn
}

// An h2Conn is a connection of HTTP/2. Its methods return false if the server has to close the
// connection.
type h2Conn struct {
	number         uint64 // for package tcp
	addr           string // of the client
	maxHead        uint64
	maxBody        uint64
	maxLarge       uint64 // how many requests may be large at the same time (advance)
	largeWindow    uint64 // the window of a large request, from firstWindow to maxWindow
	requestSeconds uint64
	decoder        *hpack.Decoder
	dates          *dateCache
	log            *h2Log
	stopping       bool   // the server stops, and answers only the requests that have begun
	patient        bool   // the client may send nothing for as long as it likes (allowSilence)
	oldest         uint64 // the stream of the request that has to arrive in time (advance), or 0
	started        bool   // the client's first SETTINGS frame has arrived
	last           uint64 // the greatest stream that the client has opened
	window         uint64 // how many octets of DATA the client allows on the connection
	consumed       uint64 // as in h2Stream, for the connection
	initial        uint64 // SETTINGS_INITIAL_WINDOW_SIZE of the client
	maxFrame       uint64 // SETTINGS_MAX_FRAME_SIZE of the client
	streams        []*h2Stream
	// moved is signalled, with the lock of the link, when something has happened that a handler in Flush
	// may wait for: what it has given to Flush has left, or its stream is over.
	moved *sync.Cond
}

// serveHTTP2 answers the requests that arrive on c, until the client or the server ends the
// connection. received is what has arrived after clientPreface, and nothing was sent. The caller closes
// c. When serveHTTP2 returns, no handler of the connection is running.
//
// The request that advance lets the client go on with has to arrive within config.RequestSeconds. If
// there is none, only the limit of package tcp on a client that sends nothing holds, and not even that
// while the client waits for a handler.
//
// If the server stops, it goes on with the requests that have begun, and ends the connection when there
// are none. They have config.RequestSeconds together to arrive. Handlers have no limit.
//
// uploads is nil, or the handler for the requests whose bodies arrive after their heads. Then h is called for the
// others only.
func (s *server) serveHTTP2(c *conn, h Handler, uploads UploadHandler, config Config, received string) {
	log := newH2Log(config.Log)
	p := &h2Conn{
		number:         c.number,
		addr:           tcp.RemoteAddr(c.number),
		maxHead:        config.MaxHead,
		maxBody:        config.MaxBody,
		maxLarge:       config.MaxLarge,
		largeWindow:    windowWithin(config.MaxWindow),
		requestSeconds: config.RequestSeconds,
		decoder:        hpack.NewDecoder(),
		dates:          &dateCache{},
		log:            log,
		window:         firstWindow,
		initial:        firstWindow,
		maxFrame:       16384,
	}
	tcp.SetReadDeadline(c.number, noDeadline) // until a request begins
	if !p.write(h2.Encode(h2.Frame{
		Type:     h2.SettingsFrame,
		Settings: []h2.Setting{{ID: 0x03, Value: maxStreams}},
	})) {
		return
	}
	if !p.grant(0, connWindow-firstWindow) {
		return
	}
	reader := h2.NewReader(config.MaxHead)
	reader.Add(received)
	l := &h2Link{server: s, c: c, number: c.number, conn: p, log: log, uploads: uploads, jobs: make(map[*h2Job]bool)}
	l.ended = sync.NewCond(&l.mu)
	l.moved = sync.NewCond(&l.mu)
	p.moved = l.moved
	l.mu.Lock()
	l.frames(reader, h)
	// The server reads no more. The handlers that run can still send their responses, unless the
	// connection is dead. Those in Flush do not wait any more until a window grows.
	l.deaf = true
	l.moved.Broadcast()
	for len(l.jobs) > 0 {
		l.ended.Wait()
	}
	if !l.dead {
		// The server stops, or the client takes too long, or is gone. The client can send the requests
		// again whose streams are after p.last (section 6.8).
		p.goaway(h2.NoError)
		l.dead = true
	}
	l.mu.Unlock()
	log.endAll()
}

// windowWithin returns size, or the size next to it that a window of a stream may have.
func windowWithin(size uint64) uint64 {
	if size < firstWindow {
		return firstWindow
	}
	if size > maxWindow {
		return maxWindow
	}
	return size
}

// frames reads the frames of the client and does what they demand, until the server reads no more of
// the connection: the client sends no more, or takes too long, or the server stops, or the connection
// is dead. Its caller holds l.mu.
func (l *h2Link) frames(reader *h2.Reader, h Handler) {
	p := l.conn
	for !l.dead {
		verdict, frame, why := reader.Next()
		if verdict == h2.NeedMore {
			if !l.read(reader) {
				break
			}
			continue
		}
		if verdict == h2.Part {
			continue
		}
		if verdict == h2.Failed {
			if !p.fail(why) || !p.advance() {
				l.dead = true
			}
			continue
		}
		if !l.receive(frame, h) || !p.advance() {
			l.dead = true
		}
	}
}

// read waits for octets of the client and gives them to reader. It returns false if the server reads
// no more. Its caller holds l.mu, and read gives it up while it waits.
func (l *h2Link) read(reader *h2.Reader) bool {
	if l.isIdle() && !l.server.setIdle(l.c, true) {
		return false // the server stops, and the connection has nothing to do
	}
	over := l.log.take()
	l.mu.Unlock()
	l.log.tell(over)
	tcp.Wait(l.number, h2ReadSize)
	l.mu.Lock()
	running := l.server.setIdle(l.c, false)
	if l.dead {
		return false // a handler could not send its response
	}
	if !running {
		// The server stops. If the connection has nothing to do, what has arrived meanwhile is not read,
		// and the client can send it again.
		if l.isIdle() {
			return false
		}
		l.conn.noteStop()
	}
	return l.take(reader)
}

// take gives reader the octets that have arrived. tcp.Wait has returned, so tcp.Read does not wait.
func (l *h2Link) take(reader *h2.Reader) bool {
	data, ok := tcp.Read(l.number, h2ReadSize)
	if !ok {
		return false
	}
	reader.Add(data)
	return true
}

// noteStop has the connection end when the requests that have begun are answered: the server stops.
// They have requestSeconds together to arrive.
func (p *h2Conn) noteStop() {
	if !p.stopping {
		p.limit(p.requestSeconds)
		p.stopping = true
	}
}

// isIdle says that no request is arriving or being answered, and that no handler is running.
func (l *h2Link) isIdle() bool {
	return l.conn.active() == 0 && len(l.jobs) == 0
}

// handle calls the handler for the request r of job, and sends the response if the stream still waits
// for it. It is the goroutine of a handler.
func (l *h2Link) handle(job *h2Job, h Handler, r *Request) {
	w := &ResponseWriter{status: 200}
	// If the body is arriving, parts of the response may leave when the handler has read it (readHTTP2).
	if !job.headOnly && job.body == nil {
		w.link = l
		w.job = job
	}
	returned := callHandler(h, w, r)
	l.mu.Lock()
	l.conclude(job, w, returned)
	over := l.log.take()
	if len(over) > 0 {
		// The job is among the others until Config.Log has returned, so that the connection does not
		// end before that. But it does not count as a request (open), as the client has the response.
		if l.log.enter() {
			l.mu.Unlock()
			l.log.tell(over)
			l.mu.Lock()
			l.log.leave()
		} else {
			l.log.tell(over)
		}
	}
	l.leave(job)
	l.mu.Unlock()
}

// conclude sends the response of a handler that has returned, unless nothing is sent on the connection
// any more. Its caller holds l.mu.
func (l *h2Link) conclude(job *h2Job, w *ResponseWriter, returned bool) {
	if !w.begun {
		status := w.status
		if !returned {
			status = 500
		}
		l.log.begin(job.stream, job.entry, status)
	}
	if l.dead {
		l.log.end(job.stream, true)
		return
	}
	if !l.conn.deliver(job, w, returned) {
		l.fail()
	}
}

// leave notes that the goroutine of job ends. Its caller holds l.mu.
func (l *h2Link) leave(job *h2Job) {
	delete(l.jobs, job)
	if len(l.jobs) == 0 {
		l.ended.Signal()
	}
	if !l.dead && l.isIdle() && !l.server.settle(l.c) {
		tcp.SetReadDeadline(l.number, 0) // the server stops, and the connection has nothing to do
	}
}

// deliver sends the response of the handler of job, which is what w holds, or 500 if the handler has
// panicked. If the handler has called Flush, it sends what is left of it. It sends nothing if the
// stream does not wait for the handler any more.
func (p *h2Conn) deliver(job *h2Job, w *ResponseWriter, returned bool) bool {
	st := p.answering(job)
	if st == nil || w.lost {
		p.log.end(job.stream, true)
		return true
	}
	if w.begun {
		if !p.end(st, w, returned) {
			return false
		}
		return p.advance()
	}
	if !returned {
		if !p.respond(st, 500, nil, "Internal Server Error\n", job.headOnly) {
			return false
		}
		return p.advance()
	}
	if !p.respond(st, w.status, w.fields, w.content(), job.headOnly) {
		return false
	}
	return p.advance()
}

func (p *h2Conn) write(octets string) bool {
	return tcp.Write(p.number, octets)
}

// writeData sends octets and then data, which is not copied if it is large.
func (p *h2Conn) writeData(octets string, data string) bool {
	return tcp.WriteParts(p.number, octets, data, "")
}

// goaway ends the connection with an error code (section 5.4.1). It returns false.
func (p *h2Conn) goaway(code uint64) bool {
	p.write(h2.Encode(h2.Frame{Type: h2.GoawayFrame, Last: p.last, Code: code}))
	return false
}

// reset ends a stream with an error code (section 5.4.2). What the client still sends on it is
// discarded.
func (p *h2Conn) reset(st *h2Stream, code uint64) bool {
	p.drop(st)
	return p.write(h2.Encode(h2.Frame{Type: h2.ResetFrame, Stream: st.id, Code: code}))
}

// drop ends what the server does with a stream. It forgets the stream if the client cannot send
// anything more on it.
func (p *h2Conn) drop(st *h2Stream) {
	p.log.end(st.id, true) // unless finish has said that the whole response has been sent
	if st.progress == handling {
		p.moved.Broadcast()
	}
	st.fields = nil
	st.content = nil
	st.rest = ""
	st.job = nil
	if st.ended {
		st.progress = closed
	} else {
		st.progress = discarding
	}
}

// find returns the stream with this number, or nil if the server does not keep it.
func (p *h2Conn) find(id uint64) *h2Stream {
	for _, st := range p.streams {
		if st.id == id {
			return st
		}
	}
	return nil
}

// active is how many requests are arriving, or have a response of which a part has not left. Those
// that handlers have are not among them.
func (p *h2Conn) active() uint64 {
	n := uint64(0)
	for _, st := range p.streams {
		if st.progress == receiving || st.progress == sending {
			n++
		}
	}
	return n
}

// advance does what is due after a frame of the client, and after a response. It forgets the streams
// that are over, and lets the client send more of some requests than their first windows: the large
// ones. A request is large from when the server first lets the client send more of it, until it is
// answered. At most maxLarge requests are large at the same time. While fewer are, each request that is
// arriving may become one, when the server has read grantAfter octets of it. While maxLarge are, the
// client has to wait with what is left of the others, and all that fit in their first windows arrive
// and are answered meanwhile.
//
// A client could hold back a request for ever, and have others answered all the time. So the oldest
// request that is arriving and that the client can send more of has requestSeconds from when it is
// that one, and if it has not arrived by then, the server ends the connection.
func (p *h2Conn) advance() bool {
	p.forget()
	for {
		st := p.due()
		if st == nil {
			break
		}
		if !p.more(st) {
			return false
		}
	}
	st := p.oldestOf(receiving, p.larges() >= p.maxLarge)
	if st != nil {
		p.goOn(st)
		return true
	}
	return p.rest(p.oldestOf(handling, false) != nil)
}

// larges is how many requests are large: they are arriving, or a handler has them.
func (p *h2Conn) larges() uint64 {
	n := uint64(0)
	for _, st := range p.streams {
		if st.large && (st.progress == receiving || st.progress == handling) {
			n++
		}
	}
	return n
}

// due returns the oldest request that is arriving, of which the server has read grantAfter octets
// since it last let the client send more, and that is large or may become large. It returns nil if
// there is none.
func (p *h2Conn) due() *h2Stream {
	room := p.larges() < p.maxLarge
	for _, st := range p.streams {
		if st.progress == receiving && st.consumed >= grantAfter && (st.large || room) {
			return st
		}
	}
	return nil
}

// more lets the client send as many octets more of the request of st as the server has read since it
// last did. The request is large from here on.
func (p *h2Conn) more(st *h2Stream) bool {
	octets := st.consumed + p.enlarge(st)
	st.consumed = 0
	return p.grant(st.id, octets)
}

// enlarge makes the request of st large, and returns by how many octets its window has to grow for that.
func (p *h2Conn) enlarge(st *h2Stream) uint64 {
	if st.large {
		return 0
	}
	st.large = true
	return p.largeWindow - firstWindow
}

// windowOf returns the size of the window of st.
func (p *h2Conn) windowOf(st *h2Stream) uint64 {
	if st.large {
		return p.largeWindow
	}
	return firstWindow
}

// goOn is advance when st has the oldest request that the client can send more of: that request has
// to arrive in time.
func (p *h2Conn) goOn(st *h2Stream) {
	p.allowSilence(false)
	if st.id != p.oldest {
		p.oldest = st.id
		p.limit(p.requestSeconds)
	}
}

// rest is advance when there is no request that the client has to go on with. Then no request has a
// limit of time. patient says that the client waits for a handler.
func (p *h2Conn) rest(patient bool) bool {
	if p.oldest != 0 {
		p.oldest = 0
		p.limit(noDeadline)
	}
	p.allowSilence(patient)
	return true
}

// allowSilence says whether the client may send nothing for as long as it likes. It may while it
// waits for a handler and has no request that it has to go on with: the response is the server's to
// send. Otherwise package tcp ends a connection whose client sends nothing for idleSeconds.
func (p *h2Conn) allowSilence(long bool) {
	if long == p.patient {
		return
	}
	p.patient = long
	if long {
		tcp.SetIdleTimeout(p.number, noDeadline)
	} else {
		tcp.SetIdleTimeout(p.number, idleSeconds)
	}
}

// limit has the server read for seconds more, and then end the connection. If the server stops, the
// limit that it set then stays.
func (p *h2Conn) limit(seconds uint64) {
	if !p.stopping {
		tcp.SetReadDeadline(p.number, seconds)
	}
}

// oldestOf returns the oldest stream with this progress, or nil if there is none. If large is true, it
// looks at the streams of large requests only.
func (p *h2Conn) oldestOf(progress uint64, large bool) *h2Stream {
	for _, st := range p.streams {
		if st.progress == progress && (st.large || !large) {
			return st
		}
	}
	return nil
}

// forget removes the streams that are closed. It also removes the oldest of those on which the client
// may still send, if there are too many: the client need not send anything more on them, so they would
// stay as long as the connection. If it does after that, receiveHeaders closes the connection.
func (p *h2Conn) forget() {
	left := p.active() + maxDiscarding
	n := uint64(len(p.streams))
	found := n > left
	for _, st := range p.streams {
		if st.progress == closed {
			found = true
		}
	}
	if !found {
		return
	}
	var streams []*h2Stream
	for _, st := range p.streams {
		if st.progress == closed || (st.progress == discarding && n > left) {
			n--
		} else {
			streams = append(streams, st)
		}
	}
	p.streams = streams
}

// isIdle says whether a stream is idle (section 5.1): one that the client has not opened yet, or one
// of the server, which opens none.
func (p *h2Conn) isIdle(id uint64) bool {
	return id%2 == 0 || id > p.last
}

// fail does what an error of the client demands that the reader of the frames has found.
func (p *h2Conn) fail(why h2.Error) bool {
	if why.Stream == 0 || p.isIdle(why.Stream) {
		return p.goaway(why.Code)
	}
	st := p.find(why.Stream)
	if st == nil || st.progress == discarding {
		return true
	}
	return p.reset(st, why.Code)
}

// receive does what a frame of the client demands.
func (p *h2Conn) receive(f h2.Frame, l *h2Link, h Handler) bool {
	if f.Type == h2.SettingsFrame && !f.Ack {
		return p.receiveSettings(f.Settings)
	}
	if !p.started {
		return p.goaway(h2.ProtocolError) // the first frame must be SETTINGS (section 3.4)
	}
	if f.Type == h2.HeadersFrame {
		return p.receiveHeaders(f, l, h)
	}
	if f.Type == h2.DataFrame {
		return p.receiveData(f, l, h)
	}
	if f.Type == h2.WindowUpdateFrame {
		return p.receiveWindowUpdate(f)
	}
	if f.Type == h2.ResetFrame {
		return p.receiveReset(f)
	}
	if f.Type == h2.PingFrame && !f.Ack {
		return p.write(h2.Encode(h2.Frame{Type: h2.PingFrame, Ack: true, Data: f.Data}))
	}
	// A client cannot push (section 8.4).
	if f.Type == h2.PushPromiseFrame {
		return p.goaway(h2.ProtocolError)
	}
	// The others change nothing: GOAWAY, PRIORITY, the answers to SETTINGS and PING, and types that the
	// RFC does not define. After GOAWAY the client opens no more streams, and closes the connection when
	// it has all responses.
	return true
}

// receiveSettings applies the settings of the client and acknowledges them (section 6.5.3). The
// windows of the streams may have become larger, so more of the responses may leave.
func (p *h2Conn) receiveSettings(settings []h2.Setting) bool {
	initial, maxFrame, code := applySettings(settings, p.initial, p.maxFrame)
	if code != h2.NoError {
		return p.goaway(code)
	}
	p.started = true
	p.initial = initial
	p.maxFrame = maxFrame
	if !p.write(h2.Encode(h2.Frame{Type: h2.SettingsFrame, Ack: true})) {
		return false
	}
	return p.sendAll()
}

// applySettings returns SETTINGS_INITIAL_WINDOW_SIZE and SETTINGS_MAX_FRAME_SIZE of the client after
// a SETTINGS frame, which were initial and maxFrame before it, or the error that a value is (section
// 6.5.2). The server does not need the other settings: it does not push, its HPACK encoder does not use
// the table, and the limits on streams and header lists do not bind a server that opens no streams.
func applySettings(settings []h2.Setting, initial uint64, maxFrame uint64) (uint64, uint64, uint64) {
	for _, setting := range settings {
		if setting.ID == 0x02 && setting.Value > 1 {
			return 0, 0, h2.ProtocolError // SETTINGS_ENABLE_PUSH
		}
		if setting.ID == 0x04 {
			if setting.Value > maxWindow {
				return 0, 0, h2.FlowControlError
			}
			initial = setting.Value
		}
		if setting.ID == 0x05 {
			if setting.Value < 16384 || setting.Value > 16777215 {
				return 0, 0, h2.ProtocolError
			}
			maxFrame = setting.Value
		}
	}
	return initial, maxFrame, h2.NoError
}

// receiveHeaders reads a header section: one that opens a stream, or the trailers of a request.
func (p *h2Conn) receiveHeaders(f h2.Frame, l *h2Link, h Handler) bool {
	// The block is decoded whatever its stream is, as the next blocks need the table (section 4.3).
	fields, long, ok := p.decoder.Decode(f.Data, p.maxHead)
	if !ok {
		return p.goaway(h2.CompressionError)
	}
	if f.Stream%2 == 0 {
		return p.goaway(h2.ProtocolError) // section 5.1.1
	}
	if f.Stream > p.last {
		return p.open(f, fields, long, l, h)
	}
	st := p.find(f.Stream)
	if st == nil {
		// The client has ended the stream, or never opened it (sections 5.1 and 5.1.1).
		return p.goaway(h2.StreamClosed)
	}
	if st.progress != receiving {
		return p.ignore(st, f.EndStream)
	}
	st.ended = f.EndStream
	// Trailers end the request (section 8.1). The server drops them.
	if !f.EndStream {
		return p.refuse(st, malformed)
	}
	if long {
		return p.refuse(st, headTooLong)
	}
	if !isH2Trailer(fields) {
		return p.refuse(st, malformed)
	}
	return p.answer(st, l, h)
}

// ignore reads a header section or content on a stream whose request the server does not wait for. All
// that matters of it is whether the client ends the stream.
func (p *h2Conn) ignore(st *h2Stream, endStream bool) bool {
	if st.ended {
		return p.reset(st, h2.StreamClosed) // section 5.1
	}
	st.ended = endStream
	if st.progress == discarding {
		p.drop(st)
	}
	return true
}

// open opens the stream of f, whose header section has the fields that Decode has returned.
func (p *h2Conn) open(f h2.Frame, fields []hpack.Field, long bool, l *h2Link, h Handler) bool {
	// The handlers of streams that the client has reset count until they return: the client cannot
	// have more of them run by opening streams and resetting them. Those that have returned, and only
	// wait for Config.Log, do not count.
	count := p.active() + uint64(len(l.jobs)) - p.log.inside()
	st := &h2Stream{id: f.Stream, progress: receiving, ended: f.EndStream, fields: fields}
	p.last = f.Stream
	p.streams = append(p.streams, st)
	if p.stopping || count >= maxStreams {
		return p.reset(st, h2.RefusedStream)
	}
	if long {
		return p.refuse(st, headTooLong)
	}
	if f.EndStream {
		return p.answer(st, l, h)
	}
	if h2ExpectsContinue(fields) {
		// 100 Continue (RFC 9110, section 10.1.1)
		block := hpack.Encode([]hpack.Field{{Name: ":status", Value: "100"}})
		return p.write(h2.EncodeBlock(f.Stream, false, block, p.maxFrame))
	}
	return true
}

// receiveData reads content.
func (p *h2Conn) receiveData(f h2.Frame, l *h2Link, h Handler) bool {
	if p.isIdle(f.Stream) {
		return p.goaway(h2.ProtocolError)
	}
	// The padding counts for the windows too (section 6.1).
	length := uint64(len(f.Data)) + f.Padding
	if !p.consume(length) {
		return false
	}
	st := p.find(f.Stream)
	if st == nil {
		return p.write(h2.Encode(h2.Frame{Type: h2.ResetFrame, Stream: f.Stream, Code: h2.StreamClosed}))
	}
	if st.progress != receiving {
		return p.ignore(st, f.EndStream)
	}
	st.ended = f.EndStream
	st.consumed = st.consumed + length
	if st.consumed > p.windowOf(st) {
		return p.reset(st, h2.FlowControlError)
	}
	if uint64(len(f.Data)) > p.maxBody-uint64(len(st.content)) {
		return p.refuse(st, bodyTooLong)
	}
	st.content = append(st.content, f.Data...)
	if f.EndStream {
		return p.answer(st, l, h)
	}
	return true
}

// consume counts length octets of content for the window of the connection. If that is enough for a frame, it
// lets the client send as many again.
func (p *h2Conn) consume(length uint64) bool {
	p.consumed = p.consumed + length
	if p.consumed < refillAfter {
		return true
	}
	octets := p.consumed
	p.consumed = 0
	return p.grant(0, octets)
}

// grant lets the client send more octets of content, on a stream or, if id is 0, on the connection.
func (p *h2Conn) grant(id uint64, octets uint64) bool {
	return p.write(h2.Encode(h2.Frame{Type: h2.WindowUpdateFrame, Stream: id, Increment: octets}))
}

// receiveWindowUpdate lets the server send more content (section 6.9).
func (p *h2Conn) receiveWindowUpdate(f h2.Frame) bool {
	if f.Stream == 0 {
		if f.Increment > maxWindow-p.window {
			return p.goaway(h2.FlowControlError)
		}
		p.window = p.window + f.Increment
		return p.sendAll()
	}
	if p.isIdle(f.Stream) {
		return p.goaway(h2.ProtocolError)
	}
	st := p.find(f.Stream)
	if st == nil || st.progress == discarding {
		return true
	}
	if p.initial+st.credit+f.Increment > maxWindow+st.sent {
		return p.reset(st, h2.FlowControlError)
	}
	st.credit = st.credit + f.Increment
	return p.send(st, "")
}

// receiveReset ends a stream (section 6.4).
func (p *h2Conn) receiveReset(f h2.Frame) bool {
	if p.isIdle(f.Stream) {
		return p.goaway(h2.ProtocolError)
	}
	st := p.find(f.Stream)
	if st != nil {
		st.ended = true
		p.drop(st)
	}
	return true
}

// answer has the request of st answered, which is complete: it starts a goroutine for the handler. If
// the message is no request that the server serves, it refuses it.
func (p *h2Conn) answer(st *h2Stream, l *h2Link, h Handler) bool {
	verdict, r := readH2Request(st.fields, false, string(st.content), p.maxBody)
	if verdict != complete {
		return p.refuse(st, verdict)
	}
	// The request belongs to the handler from here on, and the server does not refuse it any more. A
	// HEAD request is answered as any other, and the response is sent without its content.
	r.RemoteAddr = p.addr
	entry := startEntry(p.log.log, r.Method, r.Target, r.Proto)
	job := &h2Job{stream: st.id, headOnly: r.Method == "HEAD", entry: entry}
	st.progress = handling
	st.fields = nil
	st.content = nil
	st.rest = ""
	st.job = job
	l.jobs[job] = true
	go l.handle(job, h, r)
	return true
}

// refuse answers a message that is no request that the server serves. verdict is the status.
func (p *h2Conn) refuse(st *h2Stream, verdict uint64) bool {
	p.log.begin(st.id, refusedEntry(p.log.log, "HTTP/2.0"), verdict)
	st.malformed = verdict == malformed
	return p.respond(st, verdict, nil, refusal(verdict), false)
}

// respond sends the response on st, as much of it as the windows allow. If the handler has written no
// body for a HEAD request, the response does not say its length, as in renderResponse.
func (p *h2Conn) respond(st *h2Stream, status uint64, fields []Field, body string, headOnly bool) bool {
	sized := !headOnly || len(body) != 0
	block := hpack.Encode(h2ResponseFields(status, fields, uint64(len(body)), sized, p.dates.at(unixTime())))
	content := ""
	if !headOnly && !noBody(status) {
		content = body
	}
	st.progress = sending
	st.fields = nil
	st.content = nil
	st.rest = content
	st.job = nil
	head := h2.EncodeBlock(st.id, content == "", block, p.maxFrame)
	if content != "" {
		return p.send(st, head)
	}
	if !p.write(head) {
		return false
	}
	return p.finish(st)
}

// finish ends st after the last frame of its response. If the client has not ended its message, the
// server asks it to stop (section 8.1). That a message is malformed is an error of the stream, also if it got a
// response (section 8.1.1).
func (p *h2Conn) finish(st *h2Stream) bool {
	p.log.end(st.id, false)
	if st.ended {
		p.drop(st)
		return true
	}
	if st.malformed {
		return p.reset(st, h2.ProtocolError)
	}
	return p.reset(st, h2.NoError)
}

// sendAll sends as much of all responses as the windows allow.
func (p *h2Conn) sendAll() bool {
	for _, st := range p.streams {
		if !p.send(st, "") {
			return false
		}
	}
	return true
}

// send sends as much of the response of st as the windows allow, or of the part of it that the handler
// has given to Flush. It does nothing if there is none. head is the header section of the response, if
// that has not left yet, or "". It leaves in one write with the first content, if the windows allow any.
func (p *h2Conn) send(st *h2Stream, head string) bool {
	for st.progress == sending || st.progress == handling {
		size := p.sendable(st)
		if size == 0 {
			break
		}
		all := size == uint64(len(st.rest))
		last := all && st.progress == sending
		data := st.rest[:size]
		p.window = p.window - size
		st.sent = st.sent + size
		st.rest = st.rest[size:]
		if !p.writeData(head+h2.DataHeader(st.id, last, size), data) {
			return false
		}
		head = ""
		p.log.sent(st.id, size)
		if last && !p.finish(st) {
			return false
		}
		if all && !last {
			p.moved.Broadcast() // the handler goes on
		}
	}
	if head != "" {
		return p.write(head)
	}
	return true
}

// sendable is how many octets of the response of st may leave in one frame (section 6.9.1).
func (p *h2Conn) sendable(st *h2Stream) uint64 {
	allowed := p.initial + st.credit
	if allowed <= st.sent {
		return 0 // the client may also make the window negative (section 6.9.2)
	}
	size := allowed - st.sent
	if size > p.window {
		size = p.window
	}
	if size > p.maxFrame {
		size = p.maxFrame
	}
	if size > uint64(len(st.rest)) {
		size = uint64(len(st.rest))
	}
	return size
}
