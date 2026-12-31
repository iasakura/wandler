// Package wandler is an HTTP/1.1 server meant to be verified: a small copy of the shape of
// net/http (Handler, ResponseWriter, Serve) whose Go code is translated to Lean by goose.
//
// What Serve guarantees, for any handler, is stated in Wandler/Framework/Contract.lean and
// Wandler/Spec.
package wandler

import "github.com/iasakura/wandler/tcp"

// A Handler answers requests. ServeHTTP is called once for each request, on the goroutine of
// its connection. The response is sent after it returns. The handler may keep and change r, but not
// use w after it returns.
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
	body   string
}

// WriteHeader sets the status. It is 200 if the handler does not call WriteHeader. The status
// must be final: from 200 to 599. A response with the status 204 or 304 has no body: what the
// handler writes with Write is not sent.
func (w *ResponseWriter) WriteHeader(status uint64) {
	if status < 200 || status > 599 {
		panic("wandler: invalid status")
	}
	w.status = status
}

// AddHeader adds a header field after those added before. A name may be added more than once, as
// Set-Cookie often is. The name must be a token, and not Content-Length, Transfer-Encoding or
// Connection, which the server writes itself. The value must have no control characters and no
// blanks at its ends. AddHeader panics on any other field, so a handler that takes a name or a
// value from the client must ask ValidHeader first.
func (w *ResponseWriter) AddHeader(name string, value string) {
	f := Field{Name: name, Value: value}
	if !isAddable(f) {
		panic("wandler: invalid header field")
	}
	w.fields = append(w.fields, f)
}

// ValidHeader says whether AddHeader accepts this name and this value.
func ValidHeader(name string, value string) bool {
	return isAddable(Field{Name: name, Value: value})
}

// Write appends p to the body. The body is not sent if the status is 204 or 304.
func (w *ResponseWriter) Write(p string) {
	w.body = w.body + p
}

// readSize is the most Serve reads at once.
const readSize uint64 = 16384

// Serve accepts connections on l and serves each on its own goroutine, forever.
func Serve(l uint64, h Handler) {
	for {
		c := tcp.Accept(l)
		go serveConn(c, h)
	}
}

// serveConn answers the requests that arrive on c one after the other, until the client or
// the server ends the connection.
func serveConn(c uint64, h Handler) {
	buf := ""
	for {
		verdict, r, rest := parseRequest(buf)
		if verdict == needMore {
			data, ok := tcp.Read(c, readSize)
			if !ok {
				break
			}
			buf = buf + data
			continue
		}
		if verdict == refused {
			tcp.Write(c, renderResponse(400, nil, "Bad Request\n", true, false))
			break
		}
		// The request belongs to the handler from its call on. A HEAD request is answered as any
		// other, and the response is sent without its body.
		closing := wantsClose(r)
		headOnly := r.Method == "HEAD"
		w := &ResponseWriter{status: 200}
		h.ServeHTTP(w, r)
		if !tcp.Write(c, renderResponse(w.status, w.fields, w.body, closing, headOnly)) || closing {
			break
		}
		buf = rest
	}
	tcp.Close(c)
}
