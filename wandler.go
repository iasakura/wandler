// Package wandler is an HTTP/1.1 server meant to be verified: a small copy of the shape of
// net/http (Handler, ResponseWriter, Serve) whose Go code is translated to Lean by goose.
//
// What Serve guarantees, for any handler, is stated in Wandler/Framework/Contract.lean and
// Wandler/Spec.
package wandler

import (
	"log"
	"runtime/debug"

	"github.com/iasakura/wandler/tcp"
)

// A Handler answers requests. ServeHTTP is called once for each request: on the goroutine of its
// connection, or, for a request of a connection of HTTP/2, on a goroutine of its own. So it is called
// for several requests at the same time, with ServeAll also for those of one connection. The response
// is sent after it returns, except what it sends before with Flush. The handler may keep and change r,
// but not use w after it returns.
//
// If ServeHTTP panics, the server logs the panic, answers 500 instead of what w holds, and closes
// the connection, unless it is one of HTTP/2, which goes on. Other connections go on. A mutex that
// the handler has locked stays locked, unless the handler unlocks it with defer.
type Handler interface {
	ServeHTTP(w *ResponseWriter, r *Request)
}

// HandlerFunc is a function as a Handler.
type HandlerFunc func(w *ResponseWriter, r *Request)

// ServeHTTP calls f.
func (f HandlerFunc) ServeHTTP(w *ResponseWriter, r *Request) {
	f(w, r)
}

// Match returns what follows prefix in the target of r. It returns false if r has another method, or
// its target does not start with prefix.
func (r *Request) Match(method string, prefix string) (string, bool) {
	n := uint64(len(prefix))
	if r.Method != method || uint64(len(r.Target)) < n || r.Target[:n] != prefix {
		return "", false
	}
	return r.Target[n:], true
}

// Cookie returns the value of the first cookie of r with this name, or "" if there is none.
func (r *Request) Cookie(name string) string {
	rest, _ := lookup(r.Fields, "cookie")
	for {
		pair, after, more := cutByte(rest, ';')
		if !more {
			pair = rest
		}
		key, value, ok := cutByte(trim(pair), '=')
		if ok && key == name {
			return value
		}
		if !more {
			return ""
		}
		rest = after
	}
}

// A ResponseWriter collects the response to one request.
type ResponseWriter struct {
	status uint64
	fields []Field
	// first and then body are what was written and not sent. first is the string of the first Write, as the
	// handler gave it. So a body that is written at once is not copied.
	first   string
	body    []byte
	flushed bool            // the handler has called Flush
	stream  *responseStream // where Flush sends parts of the response, or nil if it cannot
	link    *h2Link         // the same on a connection of HTTP/2, for the request job
	job     *h2Job
	// Over HTTP/2: begun says that the header section of the response has left, and lost that Flush has
	// returned false, and nothing more is sent of the response. If Upload.Read has returned false, both are true.
	begun bool
	lost  bool
}

// WriteHeader sets the status. It is 200 if the handler does not call WriteHeader. The status
// must be final: from 200 to 599. A response with the status 204 or 304 has no body: what the
// handler writes with Write is not sent. WriteHeader panics after Flush.
func (w *ResponseWriter) WriteHeader(status uint64) {
	if status < 200 || status > 599 {
		panic("wandler: invalid status")
	}
	if w.flushed {
		panic("wandler: WriteHeader after Flush")
	}
	w.status = status
}

// AddHeader adds a header field after those added before. A name may be added more than once, as
// Set-Cookie often is. The name must be a token, and not Content-Length, Transfer-Encoding,
// Connection or Date, which the server writes itself, nor Keep-Alive, Proxy-Connection, TE or
// Upgrade, which are about the connection too and not allowed in HTTP/2 (RFC 9113, 8.2.2). The value
// must have no control characters and no blanks at its ends. AddHeader panics on any other field, so
// a handler that takes a name or a value from the client must ask ValidHeader first. It also panics
// after Flush.
//
// If the handler adds no Content-Type, the server sends "text/plain; charset=utf-8", unless the
// status is 204 or 304. So a handler that writes HTML has to say so.
//
// The name is kept and sent in lower case. The case of a name has no meaning (RFC 9110, 5.1), and
// HTTP/2 allows lower case only (RFC 9113, 8.2), so a response is the same in every version.
func (w *ResponseWriter) AddHeader(name string, value string) {
	f := Field{Name: lower(name), Value: value}
	if !isAddable(f) {
		panic("wandler: invalid header field")
	}
	if w.flushed {
		panic("wandler: AddHeader after Flush")
	}
	w.fields = append(w.fields, f)
}

// ValidHeader says whether AddHeader accepts this name and this value.
func ValidHeader(name string, value string) bool {
	return isAddable(Field{Name: name, Value: value})
}

// Write appends p to the body. The body is not sent if the status is 204 or 304.
func (w *ResponseWriter) Write(p string) {
	if w.first == "" && len(w.body) == 0 {
		w.first = p
		return
	}
	w.body = append(w.body, p...)
}

// size returns the length of what was written and not sent.
func (w *ResponseWriter) size() uint64 {
	return uint64(len(w.first)) + uint64(len(w.body))
}

// content returns what was written and not sent. It is the string of Write itself if there was one only.
func (w *ResponseWriter) content() string {
	return w.first + string(w.body)
}

// take is content for a caller that sends it: w does not have it any more.
func (w *ResponseWriter) take() string {
	content := w.content()
	w.first = ""
	w.body = nil
	return content
}

// readSize is the most Serve reads at once, unless it knows that more of a body is coming.
const readSize uint64 = 16384

// Serve answers the requests that arrive on the connections to l, until l is closed
// (tcp.CloseListener). Then it closes the connections that wait for a request, and returns when the
// others have ended: each of them ends after the response to the request that it is receiving or
// handling. So when Serve returns, no handler is running, and none will be called.
//
// Serve waits as long as a handler runs. A program that does not want that can end before Serve
// returns.
//
// config has the limits on the requests and on the clients. What is not a request is answered with 400,
// a request with a head that is too long with 431, and one with a body that is too long with 413. Then
// the connection is closed. h does not see them.
func Serve(l uint64, h Handler, config Config) {
	limits := config.withDefaults()
	s := newServer()
	for {
		number, ok := tcp.Accept(l, limits.MaxConns)
		if !ok {
			break
		}
		c := s.start(number)
		go s.serveConn(c, h, limits)
	}
	s.stop()
}

// serveConn answers the requests that arrive on c one after the other, until the client or
// the server ends the connection.
func (s *server) serveConn(c *conn, h Handler, config Config) {
	defer s.finish(c)
	tcp.SetReadDeadline(c.number, config.RequestSeconds)
	s.serveRequests(c, h, config, newReader(config))
}

// serveRequests is serveConn for a connection on which bytes may have arrived: reader has them, and
// nothing was sent. The time of the first request is running (tcp.SetReadDeadline). The caller
// closes c.
func (s *server) serveRequests(c *conn, h Handler, config Config, reader *requestReader) {
	addr := tcp.RemoteAddr(c.number)
	var dates dateCache
	stream := &responseStream{conn: c.number, dates: &dates}
	// checked says that the server has seen the head of the next request, and has sent
	// continueResponse if the client expects it.
	checked := false
	for {
		verdict, r := reader.next()
		if verdict == needMore {
			next := reader.waiting()
			if !checked && next != nil {
				checked = true
				if expectsContinue(next) && !tcp.Write(c.number, continueResponse) {
					break
				}
			}
			missing := reader.missing()
			if missing > readSize {
				data, ok := tcp.ReadFull(c.number, missing)
				if !ok {
					break
				}
				reader.add(data)
				continue
			}
			data, ok := s.read(c, reader.isEmpty())
			if !ok {
				break
			}
			reader.add(data)
			continue
		}
		if verdict != complete {
			e := refusedEntry(config.Log, "")
			text := refusal(verdict)
			head, body := renderResponse(verdict, nil, text, true, false, dates.at(unixTime()))
			sent := tcp.WriteParts(c.number, head, body, "")
			conclude(config.Log, e, verdict, sentBytes(sent, verdict, uint64(len(text)), false), !sent)
			break
		}
		// The request belongs to the handler from its call on. A HEAD request is answered as any
		// other, and the response is sent without its body.
		closing := wantsClose(r)
		r.RemoteAddr = addr
		headOnly := r.Method == "HEAD"
		e := startEntry(config.Log, r.Method, r.Target, r.Proto)
		w := &ResponseWriter{status: 200}
		stream.start(closing)
		if !headOnly && r.Proto == "HTTP/1.1" {
			w.stream = stream
		}
		returned := callHandler(h, w, r)
		if stream.started {
			finished := returned && stream.finish(w)
			conclude(config.Log, e, stream.status, stream.sent, !finished)
			if !finished || closing || s.isStopping() {
				break
			}
			checked = false
			tcp.SetReadDeadline(c.number, config.RequestSeconds)
			continue
		}
		if !returned {
			text := "Internal Server Error\n"
			head, body := renderResponse(500, nil, text, true, headOnly, dates.at(unixTime()))
			sent := tcp.WriteParts(c.number, head, body, "")
			conclude(config.Log, e, 500, sentBytes(sent, 500, uint64(len(text)), headOnly), !sent)
			break
		}
		closing = closing || s.isStopping()
		head, body := renderResponse(w.status, w.fields, w.content(), closing, headOnly, dates.at(unixTime()))
		sent := tcp.WriteParts(c.number, head, body, "")
		conclude(config.Log, e, w.status, sentBytes(sent, w.status, w.size(), headOnly), !sent)
		if !sent || closing {
			break
		}
		checked = false
		// The next request may have begun to arrive, but it gets its own time.
		tcp.SetReadDeadline(c.number, config.RequestSeconds)
	}
}

// callHandler calls h, and says whether it returned. If it panics, callHandler logs the panic and
// returns false.
func callHandler(h Handler, w *ResponseWriter, r *Request) (returned bool) {
	defer func() {
		if p := recover(); p != nil {
			logPanic(p)
		}
	}()
	h.ServeHTTP(w, r)
	return true
}

// logPanic logs the value p of a panic, and the stack of the goroutine. It is not translated: in
// the model a call of logPanic is stuck, so the proofs show that a verified handler never leads to
// one.
func logPanic(p any) {
	log.Printf("wandler: a handler panicked: %v\n%s", p, debug.Stack())
}
