package wandler

import (
	"github.com/iasakura/wandler/h2"
	"github.com/iasakura/wandler/hpack"
)

// Requests over HTTP/2 whose bodies the handlers read while they arrive (ServeAllUploads).
//
// When the header section of a request has arrived and its content has not, begin has the handler called. The
// stream is then as one whose request a handler has got (handling in h2conn.go), and has an h2Body: the
// goroutine that reads the connection puts the content there (receiveBody), and the handler takes it out
// (Upload.Read).
//
// The client may send as much as its windows allow. The window of the connection grows when content has
// arrived, so that the other streams go on, whatever the handler does. The window of the stream grows when the
// handler has taken the content out (giveBack). So an h2Body has at most as many octets as that window: largeWindow
// if the request is large, as at most maxLarge are, and firstWindow otherwise. Unlike in advance, the others
// do not wait: they go on with the smaller window.

// smallPart is how many octets a part of an h2Body has at least, or two neighbours together have more.
const smallPart uint64 = 1024

// tickSeconds is how long a tick of an h2Link takes (pause).
const tickSeconds uint64 = 10

// An h2Body is the content of a request that arrives while a handler reads it. The lock of the connection
// protects it.
type h2Body struct {
	// state is needMore while the content arrives, and complete when all of it has. It is cutOff if the
	// server has taken the request back from the handler (takeBack).
	state uint64
	// parts is what has arrived, and the handler has not taken. Each call of Read takes one part, which is the
	// content of a DATA frame, or of several small ones. So the server copies no content here. No part is empty.
	// held is how many octets they have together.
	parts []string
	held  uint64
	// total is how many octets have arrived. If sized is true, the client has said that there are length.
	total  uint64
	sized  bool
	length uint64
}

// receive does what a frame of the client demands. Its caller holds l.mu.
func (l *h2Link) receive(f h2.Frame, h Handler) bool {
	if l.uploads == nil || (f.Type != h2.HeadersFrame && f.Type != h2.DataFrame) {
		return l.conn.receive(f, l, h)
	}
	st := l.conn.find(f.Stream)
	if st != nil && st.progress == handling && st.job.body != nil && st.job.body.state == needMore {
		return l.receiveBody(f, st, st.job.body)
	}
	if !l.conn.receive(f, l, h) {
		return false
	}
	st = l.conn.find(f.Stream)
	if st != nil && st.progress == receiving {
		return l.begin(st)
	}
	return true
}

// begin has the handler called for the request on st. Its header section has just arrived. Content that has
// arrived with it goes to the body.
func (l *h2Link) begin(st *h2Stream) bool {
	p := l.conn
	verdict, r, sized, length := h2Head(st.fields, p.maxBody)
	if verdict != complete {
		// The response would have to wait for the end of the content, or until it is too long.
		p.log.begin(st.id, refusedEntry(p.log.log, "HTTP/2.0"), verdict)
		if verdict == bodyTooLong {
			return p.reset(st, h2.Cancel)
		}
		return p.reset(st, h2.ProtocolError)
	}
	r.RemoteAddr = p.addr
	entry := startEntry(p.log.log, r.Method, r.Target, r.Proto)
	body := &h2Body{total: uint64(len(st.content)), sized: sized, length: length}
	body.add(string(st.content))
	job := &h2Job{stream: st.id, headOnly: r.Method == "HEAD", entry: entry, body: body}
	st.progress = handling
	st.fields = nil
	st.content = nil
	st.rest = ""
	st.job = job
	l.jobs[job] = true
	go l.handle(job, &arrivingUpload{h: l.uploads, link: l, job: job, seconds: p.requestSeconds}, r)
	return true
}

// receiveBody reads content, or the trailers, of a request that a handler has got. They go to body.
func (l *h2Link) receiveBody(f h2.Frame, st *h2Stream, body *h2Body) bool {
	p := l.conn
	if f.Type == h2.HeadersFrame {
		fields, long, ok := p.decoder.Decode(f.Data, p.maxHead)
		if !ok {
			return p.goaway(h2.CompressionError)
		}
		st.ended = f.EndStream
		return l.endBody(st, body, trailersVerdict(f.EndStream, fields, long, body))
	}
	length := uint64(len(f.Data)) + f.Padding
	if !p.consume(length) {
		return false
	}
	st.ended = f.EndStream
	st.consumed = st.consumed + length
	if st.consumed > p.windowOf(st) {
		l.takeBack(st, body)
		return p.reset(st, h2.FlowControlError)
	}
	if uint64(len(f.Data)) > p.maxBody-body.total {
		return l.endBody(st, body, bodyTooLong)
	}
	body.total = body.total + uint64(len(f.Data))
	if body.sized && body.total > body.length {
		if f.EndStream {
			return l.endBody(st, body, malformed)
		}
		// The client sends more than it has said. The response to that would have to wait for the end.
		l.takeBack(st, body)
		return p.reset(st, h2.ProtocolError)
	}
	body.add(f.Data)
	if f.EndStream {
		return l.endBody(st, body, body.verdict())
	}
	l.moved.Broadcast()
	return l.giveBack(st, body)
}

// trailersVerdict says whether trailers end the request of body, as in receiveHeaders.
func trailersVerdict(endStream bool, fields []hpack.Field, long bool, body *h2Body) uint64 {
	if !endStream {
		return malformed
	}
	if long {
		return headTooLong
	}
	if !isH2Trailer(fields) {
		return malformed
	}
	return body.verdict()
}

// verdict is complete if what has arrived may be the whole content, and malformed if the client has said that
// there is more.
func (b *h2Body) verdict() uint64 {
	if b.sized && b.total != b.length {
		return malformed
	}
	return complete
}

// add puts content at the end of the body. It joins small parts, since each part needs memory of its own, and a
// client may send frames of one octet.
func (b *h2Body) add(data string) {
	if data == "" {
		return
	}
	b.held = b.held + uint64(len(data))
	n := uint64(len(b.parts))
	if n != 0 && uint64(len(b.parts[n-1]))+uint64(len(data)) <= smallPart {
		b.parts[n-1] = b.parts[n-1] + data
		return
	}
	b.parts = append(b.parts, data)
}

// take takes the first part out of the body, which has one.
func (b *h2Body) take() string {
	part := b.parts[0]
	b.parts[0] = "" // so that the slice does not keep it
	b.parts = b.parts[1:]
	b.held = b.held - uint64(len(part))
	return part
}

// endBody ends the body: the whole content has arrived if verdict is complete. Otherwise the server answers
// with this status itself, and the handler gets no more of the body.
func (l *h2Link) endBody(st *h2Stream, body *h2Body, verdict uint64) bool {
	if verdict == complete {
		body.state = complete
		l.moved.Broadcast()
		return true
	}
	l.takeBack(st, body)
	return l.conn.refuse(st, verdict)
}

// takeBack takes the request on st from its handler, so that the server can refuse it, or reset the stream.
// Read returns false from then on, and the response of the handler is not sent.
func (l *h2Link) takeBack(st *h2Stream, body *h2Body) {
	body.state = cutOff
	body.parts = nil
	body.held = 0
	st.progress = receiving
	st.job = nil
	l.moved.Broadcast()
}

// giveBack lets the client send as much again on st as the handler has taken out of body, if that is enough for a
// frame. What counts for the window of st is in body, or the handler has taken it, or it was padding. If one more
// request may be large, this one is from here on.
func (l *h2Link) giveBack(st *h2Stream, body *h2Body) bool {
	p := l.conn
	room := p.larges() < p.maxLarge
	left := body.held
	if st.consumed < left || st.consumed-left < grantAfter {
		return true
	}
	octets := st.consumed - left
	if room {
		octets = octets + p.enlarge(st)
	}
	st.consumed = left
	return p.grant(st.id, octets)
}

// readHTTP2 is Read for a request that came over HTTP/2.
func (u *Upload) readHTTP2() (string, bool) {
	if u.state == needMore {
		u.state, u.ready = u.link.takeBody(u.job, u.seconds)
	}
	if len(u.ready) != 0 {
		data := u.ready
		u.ready = ""
		return data, true
	}
	if u.state != complete {
		// Nothing is sent of the response, and Config.Log does not hear of it.
		u.writer.begun = true
		u.writer.lost = true
		return "", false
	}
	if u.job != nil && !u.job.headOnly {
		u.writer.link = u.link
		u.writer.job = u.job
	}
	return "", true
}

// takeBody waits until content of the request of job arrives, and takes it out of the h2Body. Then the state is
// needMore. Otherwise it returns the state at the end of the content: complete, or cutOff if the rest will not
// come, or does not come within seconds.
func (l *h2Link) takeBody(job *h2Job, seconds uint64) (uint64, string) {
	body := job.body
	l.mu.Lock()
	l.await(job, body, seconds/tickSeconds+1)
	state := body.state
	content := ""
	if body.held != 0 {
		state = needMore
		content = body.take()
		if body.state == needMore && !l.dead {
			st := l.conn.answering(job)
			if st != nil && !l.giveBack(st, body) {
				l.fail()
			}
		}
	} else if state == needMore {
		// Nothing more is received on the connection, or the stream is over.
		state = cutOff
	}
	over := l.log.take()
	l.mu.Unlock()
	l.log.tell(over)
	return state, content
}

// await waits until body has content, or is at its end. If that takes more than patience ticks, or cannot be any
// more, the server resets the stream, unless it is over. Its caller holds l.mu, and await gives it up while it
// waits.
func (l *h2Link) await(job *h2Job, body *h2Body, patience uint64) {
	since := l.ticks
	for body.state == needMore && body.held == 0 {
		if l.dead {
			break
		}
		st := l.conn.answering(job)
		if st == nil {
			break
		}
		if l.deaf || l.ticks-since > patience {
			l.takeBack(st, body)
			l.giveUp(st)
			break
		}
		l.wait()
	}
}

// An arrivingUpload is the Handler that handle calls for a request whose body is arriving.
type arrivingUpload struct {
	h       UploadHandler
	link    *h2Link
	job     *h2Job
	seconds uint64
}

// ServeHTTP calls the UploadHandler.
func (a *arrivingUpload) ServeHTTP(w *ResponseWriter, r *Request) {
	a.h.ServeUpload(w, r, &Upload{overHTTP2: true, writer: w, link: a.link, job: a.job, seconds: a.seconds})
}

// A wholeUploads is the Handler for requests over HTTP/2 that have arrived when the handler is called.
type wholeUploads struct {
	h UploadHandler
}

// ServeHTTP calls the UploadHandler with the body of r as an Upload.
func (a *wholeUploads) ServeHTTP(w *ResponseWriter, r *Request) {
	body := &Upload{overHTTP2: true, state: complete, ready: r.Body}
	r.Body = ""
	a.h.ServeUpload(w, r, body)
}
