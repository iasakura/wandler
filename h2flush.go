package wandler

import (
	"github.com/iasakura/wandler/h2"
	"github.com/iasakura/wandler/hpack"
	"github.com/iasakura/wandler/tcp"
)

// Flush over HTTP/2. The goroutine of a handler sends what the handler has written, as much of it as
// the windows of the client allow. Then it waits, without the lock of the connection, until the rest
// has left too: the goroutine that reads the connection sends more when a window grows (send). So the
// server keeps at most one part of a response, and a client that does not read holds the handler back.
//
// The wait ends with false if the rest cannot leave any more: the stream or the connection is over, or
// the server reads no more of it, and the windows do not grow. It also ends if the client lets nothing
// leave for a minute (stallTicks). Then the server ends the stream, and the connection goes on.

const (
	// For how many ticks of the connection (tick) a client may let nothing of a part leave.
	stallTicks uint64 = 6
	// More than the server sends on one stream, so that the number of octets does not overflow. At 1 GB
	// per second it would take 292 years.
	maxSent uint64 = 1 << 63
)

// flush sends what the handler of job has written to w since it last called Flush, and waits until all
// of it has left. It returns false if that cannot be.
func (l *h2Link) flush(job *h2Job, w *ResponseWriter) bool {
	l.mu.Lock()
	sent := l.sendPart(job, w) && l.drain(job)
	w.lost = !sent
	over := l.log.take()
	l.mu.Unlock()
	l.log.tell(over)
	return sent
}

// sendPart sends what w has, as much of it as the windows allow, and takes the body out of it. It
// returns false if nothing may leave. Its caller holds l.mu.
func (l *h2Link) sendPart(job *h2Job, w *ResponseWriter) bool {
	if l.dead {
		return false
	}
	st := l.conn.answering(job)
	if st == nil {
		return false
	}
	if st.sent+uint64(len(w.body)) >= maxSent {
		l.giveUp(st)
		return false
	}
	if !w.begun {
		l.log.begin(job.stream, job.entry, w.status)
	}
	if !l.conn.part(st, w) {
		l.fail()
		return false
	}
	return true
}

// drain waits until all has left that job has given to sendPart. It returns false if that cannot be.
// Its caller holds l.mu, and drain gives it up while it waits.
func (l *h2Link) drain(job *h2Job) bool {
	left := uint64(0)
	since := l.ticks
	for !l.dead {
		st := l.conn.answering(job)
		if st == nil {
			return false
		}
		if st.rest == "" {
			return true
		}
		if uint64(len(st.rest)) != left {
			left = uint64(len(st.rest))
			since = l.ticks
		}
		if l.deaf || l.ticks-since > stallTicks {
			l.giveUp(st)
			return false
		}
		l.wait()
	}
	return false
}

// giveUp ends a stream whose response does not become complete. Its caller holds l.mu.
func (l *h2Link) giveUp(st *h2Stream) {
	if !l.conn.reset(st, h2.InternalError) || !l.conn.advance() {
		l.fail()
	}
}

// wait waits until something has happened that a handler in drain may wait for. Its caller holds l.mu,
// and wait gives it up meanwhile.
func (l *h2Link) wait() {
	l.waiting = l.waiting + 1
	if !l.ticking {
		l.ticking = true
		go l.tick()
	}
	l.moved.Wait()
	l.waiting = l.waiting - 1
}

// tick counts time for the handlers that wait in drain, and wakes them, until none waits. One
// goroutine of the connection does this at a time.
func (l *h2Link) tick() {
	l.mu.Lock()
	for l.waiting > 0 {
		l.mu.Unlock()
		pause()
		l.mu.Lock()
		l.ticks = l.ticks + 1
		l.moved.Broadcast()
	}
	l.ticking = false
	l.mu.Unlock()
}

// fail is for when a write has failed: nothing more is sent on the connection, and the goroutine that
// reads it ends it. Its caller holds l.mu.
func (l *h2Link) fail() {
	l.dead = true
	tcp.SetReadDeadline(l.number, 0)
}

// answering returns the stream whose request the handler of job has, or nil if the stream does not
// wait for the handler any more: the client or the server has reset it.
func (p *h2Conn) answering(job *h2Job) *h2Stream {
	st := p.find(job.stream)
	if st == nil || st.progress != handling || st.job != job {
		return nil
	}
	return st
}

// part sends what w has as the next part of the response on st, as much of it as the windows allow.
// The rest of the part before has left. The header section leaves with the first part.
func (p *h2Conn) part(st *h2Stream, w *ResponseWriter) bool {
	if !w.begun {
		if !p.head(st, w.status, w.fields) {
			return false
		}
		w.begun = true
	}
	st.rest = string(w.body)
	w.body = nil
	return p.send(st, "")
}

// head sends the header section of a response of which nobody knows how long it is.
func (p *h2Conn) head(st *h2Stream, status uint64, fields []Field) bool {
	block := hpack.Encode(h2ResponseFields(status, fields, 0, false, p.dates.at(unixTime())))
	return p.write(h2.EncodeBlock(st.id, false, block, p.maxFrame))
}

// end sends the rest of a response of which parts have left. If the handler has panicked, the client
// has a response that does not become complete, and the server says so (section 5.4.2).
func (p *h2Conn) end(st *h2Stream, w *ResponseWriter, returned bool) bool {
	if !returned || st.sent+uint64(len(w.body)) >= maxSent {
		return p.reset(st, h2.InternalError)
	}
	st.progress = sending
	st.rest = string(w.body)
	st.job = nil
	if st.rest != "" {
		return p.send(st, "")
	}
	// A frame without content ends the stream, whatever the windows are (section 6.9.1).
	if !p.write(h2.Encode(h2.Frame{Type: h2.DataFrame, Stream: st.id, EndStream: true})) {
		return false
	}
	return p.finish(st)
}
