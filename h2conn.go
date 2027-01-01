package wandler

import (
	"github.com/iasakura/wandler/h2"
	"github.com/iasakura/wandler/hpack"
	"github.com/iasakura/wandler/tcp"
)

// The connections of HTTP/2 (RFC 9113). One goroutine serves a connection: it reads the frames of the
// client one after the other, and calls the handler when the last frame of a request has arrived. So
// at most one handler runs for each connection. While it runs, the server reads nothing.
//
// What the server keeps of a connection is Serial in Wandler/Http/H2/Serial.lean.
//
// Requests may arrive at the same time, each on its stream. The client can send the first firstWindow
// octets of the content of each. It can send more of the oldest one only (advance). So a connection
// keeps at most maxBody octets for that request, and firstWindow for each of the others, and the client
// never has to wait before it can send the rest of the oldest request.

// maxStreams is how many streams a client may have open at a time. The server announces it as
// SETTINGS_MAX_CONCURRENT_STREAMS, and resets a stream that is one too many.
const maxStreams uint64 = 100

// maxDiscarding is how many streams the server remembers on which the client may still send.
const maxDiscarding uint64 = 100

// maxWindow is the largest size of a flow-control window (section 6.9.1).
const maxWindow uint64 = 1<<31 - 1

// firstWindow is the size of the windows of a new connection and of a new stream (section 6.9.2).
const firstWindow uint64 = 65535

// grantAfter is how many octets of content the server reads before it lets the client send as many
// more, on the connection and on the stream of the oldest request.
const grantAfter uint64 = 32768

// noDeadline stands for no limit: package tcp makes over a century of it.
const noDeadline uint64 = 1 << 32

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
	// What has not left of the content of the response, while progress is sending.
	rest string
}

// An h2Conn is a connection of HTTP/2. Its methods return false if the server has to close the
// connection.
type h2Conn struct {
	number         uint64 // for package tcp
	addr           string // of the client
	maxHead        uint64
	maxBody        uint64
	requestSeconds uint64
	decoder        *hpack.Decoder
	dates          *dateCache
	stopping       bool   // the server stops, and answers only the requests that have begun
	oldest         uint64 // the stream of the oldest request that is arriving, or 0
	started        bool   // the client's first SETTINGS frame has arrived
	last           uint64 // the greatest stream that the client has opened
	window         uint64 // how many octets of DATA the client allows on the connection
	consumed       uint64 // as in h2Stream, for the connection
	initial        uint64 // SETTINGS_INITIAL_WINDOW_SIZE of the client
	maxFrame       uint64 // SETTINGS_MAX_FRAME_SIZE of the client
	streams        []*h2Stream
}

// serveHTTP2 answers the requests that arrive on c, until the client or the server ends the
// connection. received is what has arrived after clientPreface, and nothing was sent. The caller closes
// c.
//
// The oldest request that is arriving has to arrive within config.RequestSeconds (advance). If there is
// none, only the limit of package tcp on a client that sends nothing holds.
//
// If the server stops, it goes on with the requests that have begun, and ends the connection when there
// are none. They have config.RequestSeconds together.
func (s *server) serveHTTP2(c *conn, h Handler, config Config, received string) {
	p := &h2Conn{
		number:         c.number,
		addr:           tcp.RemoteAddr(c.number),
		maxHead:        config.MaxHead,
		maxBody:        config.MaxBody,
		requestSeconds: config.RequestSeconds,
		decoder:        hpack.NewDecoder(),
		dates:          &dateCache{},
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
	reader := h2.NewReader(config.MaxHead)
	reader.Add(received)
	for {
		verdict, frame, why := reader.Next()
		if verdict == h2.NeedMore {
			data, ok := s.read(c, p.active() == 0)
			if !ok {
				// The server stops, or the client takes too long, or is gone. The client can send the
				// requests again whose streams are after p.last (section 6.8).
				p.goaway(h2.NoError)
				break
			}
			reader.Add(data)
			if !p.stopping && s.isStopping() {
				p.limit(p.requestSeconds)
				p.stopping = true
			}
			continue
		}
		if verdict == h2.Part {
			continue
		}
		if verdict == h2.Failed {
			if !p.fail(why) || !p.advance() {
				break
			}
			continue
		}
		if !p.receive(frame, h) || !p.advance() {
			break
		}
	}
}

func (p *h2Conn) write(octets string) bool {
	return tcp.Write(p.number, octets)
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
	st.fields = nil
	st.content = nil
	st.rest = ""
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

// active is how many requests are arriving or being answered.
func (p *h2Conn) active() uint64 {
	n := uint64(0)
	for _, st := range p.streams {
		if st.progress == receiving || st.progress == sending {
			n++
		}
	}
	return n
}

// advance does what is due between two frames. It forgets the streams that are over, and lets the
// client send more of the oldest request that is arriving.
//
// The other requests wait for their turn. A client could hold back the oldest one for ever, and have
// small ones answered all the time. So the oldest request has requestSeconds from when it became the
// oldest, and if it has not arrived by then, the server ends the connection.
func (p *h2Conn) advance() bool {
	p.forget()
	st := p.first()
	if st == nil {
		if p.oldest != 0 {
			p.oldest = 0
			p.limit(noDeadline)
		}
		return true
	}
	if st.id != p.oldest {
		p.oldest = st.id
		p.limit(p.requestSeconds)
	}
	if st.consumed < grantAfter {
		return true
	}
	octets := st.consumed
	st.consumed = 0
	return p.grant(st.id, octets)
}

// limit has the server read for seconds more, and then end the connection. If the server stops, the
// limit that it set then stays.
func (p *h2Conn) limit(seconds uint64) {
	if !p.stopping {
		tcp.SetReadDeadline(p.number, seconds)
	}
}

// first returns the stream of the oldest request that is arriving, or nil if there is none.
func (p *h2Conn) first() *h2Stream {
	for _, st := range p.streams {
		if st.progress == receiving {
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
func (p *h2Conn) receive(f h2.Frame, h Handler) bool {
	if f.Type == h2.SettingsFrame && !f.Ack {
		return p.receiveSettings(f.Settings)
	}
	if !p.started {
		return p.goaway(h2.ProtocolError) // the first frame must be SETTINGS (section 3.4)
	}
	if f.Type == h2.HeadersFrame {
		return p.receiveHeaders(f, h)
	}
	if f.Type == h2.DataFrame {
		return p.receiveData(f, h)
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
func (p *h2Conn) receiveHeaders(f h2.Frame, h Handler) bool {
	// The block is decoded whatever its stream is, as the next blocks need the table (section 4.3).
	fields, long, ok := p.decoder.Decode(f.Data, p.maxHead)
	if !ok {
		return p.goaway(h2.CompressionError)
	}
	if f.Stream%2 == 0 {
		return p.goaway(h2.ProtocolError) // section 5.1.1
	}
	if f.Stream > p.last {
		return p.open(f, fields, long, h)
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
	return p.answer(st, h)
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
func (p *h2Conn) open(f h2.Frame, fields []hpack.Field, long bool, h Handler) bool {
	count := p.active()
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
		return p.answer(st, h)
	}
	if h2ExpectsContinue(fields) {
		// 100 Continue (RFC 9110, section 10.1.1)
		block := hpack.Encode([]hpack.Field{{Name: ":status", Value: "100"}})
		return p.write(h2.EncodeBlock(f.Stream, false, block, p.maxFrame))
	}
	return true
}

// receiveData reads content.
func (p *h2Conn) receiveData(f h2.Frame, h Handler) bool {
	if p.isIdle(f.Stream) {
		return p.goaway(h2.ProtocolError)
	}
	// The padding counts for the windows too (section 6.1).
	length := uint64(len(f.Data)) + f.Padding
	p.consumed = p.consumed + length
	if p.consumed >= grantAfter {
		if !p.grant(0, p.consumed) {
			return false
		}
		p.consumed = 0
	}
	st := p.find(f.Stream)
	if st == nil {
		return p.write(h2.Encode(h2.Frame{Type: h2.ResetFrame, Stream: f.Stream, Code: h2.StreamClosed}))
	}
	if st.progress != receiving {
		return p.ignore(st, f.EndStream)
	}
	st.ended = f.EndStream
	// advance has not let the client send more on this stream, unless it is the oldest.
	st.consumed = st.consumed + length
	if st.consumed > firstWindow {
		return p.reset(st, h2.FlowControlError)
	}
	if uint64(len(f.Data)) > p.maxBody-uint64(len(st.content)) {
		return p.refuse(st, bodyTooLong)
	}
	st.content = append(st.content, f.Data...)
	if f.EndStream {
		return p.answer(st, h)
	}
	return true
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
	return p.send(st)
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

// answer answers the request of st, which is complete.
func (p *h2Conn) answer(st *h2Stream, h Handler) bool {
	verdict, r := readH2Request(st.fields, false, string(st.content), p.maxBody)
	if verdict != complete {
		return p.refuse(st, verdict)
	}
	// The request belongs to the handler from its call on. A HEAD request is answered as any other, and
	// the response is sent without its content.
	r.RemoteAddr = p.addr
	headOnly := r.Method == "HEAD"
	w := &ResponseWriter{status: 200}
	if !callHandler(h, w, r) {
		return p.respond(st, 500, nil, []byte("Internal Server Error\n"), headOnly)
	}
	return p.respond(st, w.status, w.fields, w.body, headOnly)
}

// refuse answers a message that is no request that the server serves. verdict is the status.
func (p *h2Conn) refuse(st *h2Stream, verdict uint64) bool {
	return p.respond(st, verdict, nil, []byte(refusal(verdict)), false)
}

// respond sends the response on st, as much of it as the windows allow.
func (p *h2Conn) respond(st *h2Stream, status uint64, fields []Field, body []byte, headOnly bool) bool {
	block := hpack.Encode(h2ResponseFields(status, fields, uint64(len(body)), p.dates.at(unixTime())))
	content := ""
	if !headOnly && !noBody(status) {
		content = string(body)
	}
	st.progress = sending
	st.fields = nil
	st.content = nil
	st.rest = content
	if !p.write(h2.EncodeBlock(st.id, content == "", block, p.maxFrame)) {
		return false
	}
	if content == "" {
		return p.finish(st)
	}
	return p.send(st)
}

// finish ends st after the last frame of its response. If the client has not ended its message, the
// server asks it to stop (section 8.1).
func (p *h2Conn) finish(st *h2Stream) bool {
	if st.ended {
		p.drop(st)
		return true
	}
	return p.reset(st, h2.NoError)
}

// sendAll sends as much of all responses as the windows allow.
func (p *h2Conn) sendAll() bool {
	for _, st := range p.streams {
		if !p.send(st) {
			return false
		}
	}
	return true
}

// send sends as much of the response of st as the windows allow. It does nothing if there is none.
func (p *h2Conn) send(st *h2Stream) bool {
	for st.progress == sending {
		size := p.sendable(st)
		if size == 0 {
			break
		}
		last := size == uint64(len(st.rest))
		data := st.rest[:size]
		p.window = p.window - size
		st.sent = st.sent + size
		st.rest = st.rest[size:]
		if !p.write(h2.Encode(h2.Frame{Type: h2.DataFrame, Stream: st.id, EndStream: last, Data: data})) {
			return false
		}
		if last && !p.finish(st) {
			return false
		}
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
