package wandler

import "github.com/iasakura/wandler/tcp"

// Flush sends what the handler has written so far, and the handler goes on. The first call sends the
// status and the header fields, so WriteHeader and AddHeader panic after it. A response of which
// Flush has sent a part has no Content-Length: its body is sent in chunks (RFC 9112, section 7.1).
//
// Flush returns false if the client is gone. Then nothing more is sent, whatever the handler writes, and
// the handler should return.
//
// Some responses cannot be sent in parts: one to a client that speaks HTTP/1.0, which does not know
// chunks, one to a HEAD request, and one with the status 204 or 304. For these Flush sends nothing and
// returns true, and the whole response is sent when the handler returns.
//
// Flush returns when all has left. Over HTTP/2 a client says how much may leave (RFC 9113, section 5.2).
// If it lets nothing leave for a minute, Flush gives up and returns false.
//
// If ServeHTTP panics after a part was sent, the server cannot answer 500 any more. It closes the
// connection, or over HTTP/2 it resets the stream, and the client sees that the response is not
// complete.
func (w *ResponseWriter) Flush() bool {
	w.flushed = true
	if w.link != nil && !noBody(w.status) {
		return w.link.flush(w.job, w)
	}
	if w.stream == nil || noBody(w.status) {
		return true
	}
	return w.stream.sendPart(w)
}

// A responseStream sends the parts of the responses on one connection of HTTP/1.1, for one request
// after the other.
type responseStream struct {
	conn    uint64
	dates   *dateCache
	closing bool // the connection is closed after the response
	started bool // the head has left, and the body follows in chunks
	lost    bool // not all of a part was sent, so nothing may follow it
	// What Config.Log hears of a response that has started: its status, and how much of its body has
	// been sent.
	status uint64
	sent   uint64
}

// start makes st ready for the response to the next request.
func (st *responseStream) start(closing bool) {
	st.closing = closing
	st.started = false
	st.lost = false
	st.sent = 0
}

// sendPart sends what w has, and takes the body out of it. It returns false if the client is gone.
func (st *responseStream) sendPart(w *ResponseWriter) bool {
	if st.lost {
		return false
	}
	head, data, tail := "", "", ""
	if !st.started {
		head = renderHead(w.status, w.fields, "\r\nTransfer-Encoding: chunked", st.closing,
			st.dates.at(unixTime())) + "\r\n\r\n"
		st.started = true
		st.status = w.status
	}
	size := w.size()
	if size != 0 {
		head = head + hexDigits(size) + "\r\n"
		data = w.take()
		tail = "\r\n"
	}
	if head == "" {
		return true
	}
	if !tcp.WriteParts(st.conn, head, data, tail) {
		st.lost = true
		return false
	}
	st.sent = st.sent + size
	return true
}

// finish sends the rest of a response that has started. It returns false if the client is gone.
func (st *responseStream) finish(w *ResponseWriter) bool {
	if st.lost {
		return false
	}
	head, data, tail := "", "", lastChunk
	size := w.size()
	if size != 0 {
		head = hexDigits(size) + "\r\n"
		data = w.content()
		tail = "\r\n" + lastChunk
	}
	if !tcp.WriteParts(st.conn, head, data, tail) {
		return false
	}
	st.sent = st.sent + size
	return true
}

// lastChunk ends a chunked body: a chunk without content, and no trailer fields.
const lastChunk = "0\r\n\r\n"

// hexDigits writes n in hexadecimal.
func hexDigits(n uint64) string {
	digits := "0123456789abcdef"
	if n < 16 {
		return digits[n : n+1]
	}
	return hexDigits(n/16) + digits[n%16:n%16+1]
}
