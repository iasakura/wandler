package wandler

import "github.com/iasakura/wandler/tcp"

// An UploadHandler answers requests whose bodies it reads while they arrive, so that a body may be
// longer than the memory. ServeUpload is called when the head of the request has arrived. r.Body is
// empty: the handler gets the body from body.Read.
//
// The response is sent after ServeUpload returns. A handler that has read the whole body may send parts
// of it before, with w.Flush. While the body is arriving, Flush sends nothing and returns true.
//
// The handler may return without having read the whole body, to refuse it: with a 403, or with a 413 when it
// has read more than it takes. Then the server sends the response at once, and closes the connection,
// unless the rest of the body has arrived already. Over HTTP/2 it only tells the client not to send the rest, and
// the connection goes on.
//
// The handler may keep and change r, but not use w or body after it returns. The other rules are those
// of Handler.
type UploadHandler interface {
	ServeUpload(w *ResponseWriter, r *Request, body *Upload)
}

// An Upload is the body of a request, which may still be arriving.
type Upload struct {
	conn   uint64 // for package tcp
	reader *requestReader
	// seconds and maxBody are RequestSeconds and MaxBody of Config.
	seconds uint64
	maxBody uint64
	// waits says that the client may wait for continueResponse before it sends the body.
	waits bool
	// state is needMore until the end of the body was read, and complete after that. If the rest of the body
	// will not come, it is the verdict that refuses what has arrived, or cutOff.
	state uint64
	// stream is where writer sends parts of the response, when the whole body was read, or nil.
	writer *ResponseWriter
	stream *responseStream
	// Over HTTP/2 conn and reader are not used. ready is what has arrived and Read has not returned. If job is
	// not nil, the rest comes from job.body, under the lock of link (h2upload.go).
	overHTTP2 bool
	ready     string
	link      *h2Link
	job       *h2Job
}

// cutOff is the state of an Upload if the client is gone, or takes too long. It is not a verdict of a
// requestReader.
const cutOff uint64 = 1

// uploadSize is the most that Upload reads at once. It is the most that tcp.Read returns.
const uploadSize uint64 = 65536

// Read returns the next part of the body: at least one byte, and over HTTP/1.1 as much as has arrived, up to
// 64 KiB. Over HTTP/2 it is the content of one DATA frame, up to 16 KiB, or of several small ones. Read waits until
// something arrives. After the end of the body it returns "" and true.
//
// Read returns false if the rest of the body will not come: the client is gone, or nothing has come from it
// for too long, or what it has sent is not a body (RFC 9112), or is longer than Config.MaxBody. Then the
// handler should return. The server does not send its response: it answers 400 or 413 itself if the
// client is still there.
func (u *Upload) Read() (string, bool) {
	if u.overHTTP2 {
		return u.readHTTP2()
	}
	for u.state == needMore {
		verdict, part := u.reader.part()
		if part != "" {
			return part, true
		}
		if verdict == complete {
			u.reader.end(u.maxBody)
			u.writer.stream = u.stream
		}
		if verdict != needMore {
			u.state = verdict
			break
		}
		data, ok := u.receive()
		if !ok {
			u.state = cutOff
			break
		}
		if u.reader.passes(data) {
			return data, true
		}
		u.reader.add(data)
	}
	return "", u.state == complete
}

// receive waits for more of the body. Each call gives the client the time Config.RequestSeconds.
func (u *Upload) receive() (string, bool) {
	if u.waits {
		u.waits = false
		if !tcp.Write(u.conn, continueResponse) {
			return "", false
		}
	}
	tcp.SetReadDeadline(u.conn, u.seconds)
	return tcp.Read(u.conn, uploadSize)
}

// drop drops what has arrived of the body and the handler has not read. It returns the state, which is
// needMore if the end of the body has not arrived.
func (u *Upload) drop() uint64 {
	if u.state != needMore {
		return u.state
	}
	for {
		verdict, part := u.reader.part()
		if part == "" {
			if verdict == complete {
				u.reader.end(u.maxBody)
			}
			return verdict
		}
	}
}

// ServeUploads is Serve for a handler that reads the bodies of requests while they arrive.
//
// config.MaxBody is the length of the longest body that the server lets a client send. It does not
// limit the memory: the server keeps at most about 64 KiB of a body, and a line of a chunked one. A
// handler that takes less has to count what it reads. config.RequestSeconds is for the head of a request, and
// then for each part of its body that the handler waits for.
//
// ServeUploads speaks HTTP/1.1 only, as Serve does. config.Log hears nothing of a request whose body
// did not arrive, unless the handler has answered it before.
func ServeUploads(l uint64, h UploadHandler, config Config) {
	limits := config.withDefaults()
	s := newServer()
	for {
		number, ok := tcp.Accept(l, limits.MaxConns)
		if !ok {
			break
		}
		c := s.start(number)
		go s.serveUploadConn(c, h, limits)
	}
	s.stop()
}

// serveUploadConn is serveConn for an UploadHandler.
func (s *server) serveUploadConn(c *conn, h UploadHandler, config Config) {
	defer s.finish(c)
	tcp.SetReadDeadline(c.number, config.RequestSeconds)
	s.serveUploadRequests(c, h, config, newReader(config))
}

// serveUploadRequests is serveRequests for an UploadHandler.
func (s *server) serveUploadRequests(c *conn, h UploadHandler, config Config, reader *requestReader) {
	addr := tcp.RemoteAddr(c.number)
	var dates dateCache
	stream := &responseStream{conn: c.number, dates: &dates}
	for {
		verdict, r := reader.head()
		if verdict == needMore {
			data, ok := s.read(c, reader.isEmpty())
			if !ok {
				break
			}
			reader.add(data)
			continue
		}
		if verdict != complete {
			refuse(c.number, config.Log, verdict, &dates)
			break
		}
		r.RemoteAddr = addr
		if !s.serveUpload(c, h, config, reader, stream, r) {
			break
		}
		tcp.SetReadDeadline(c.number, config.RequestSeconds)
	}
}

// serveUpload answers the request r, of which reader has read the head. It returns false if no other
// request may follow on c.
func (s *server) serveUpload(c *conn, h UploadHandler, config Config, reader *requestReader, stream *responseStream, r *Request) bool {
	closing := wantsClose(r)
	headOnly := r.Method == "HEAD"
	e := startEntry(config.Log, r.Method, r.Target, r.Proto)
	w := &ResponseWriter{status: 200}
	stream.start(closing)
	u := &Upload{conn: c.number, reader: reader, seconds: config.RequestSeconds, maxBody: config.MaxBody, waits: expectsContinue(r), writer: w}
	if !headOnly && r.Proto == "HTTP/1.1" {
		u.stream = stream
	}
	returned := callUpload(h, w, r, u)
	if stream.started {
		finished := returned && stream.finish(w)
		conclude(config.Log, e, stream.status, stream.sent, !finished)
		return finished && !closing && !s.isStopping()
	}
	state := u.drop()
	if state == cutOff {
		return false
	}
	if state != needMore && state != complete {
		refuse(c.number, config.Log, state, stream.dates)
		return false
	}
	if !returned {
		failed := &ResponseWriter{status: 500}
		failed.Write("Internal Server Error\n")
		respond(c.number, config.Log, e, failed, true, headOnly, stream.dates)
		return false
	}
	closing = closing || state == needMore || s.isStopping()
	return respond(c.number, config.Log, e, w, closing, headOnly, stream.dates) && !closing
}

// respond sends the whole response of w to the request of e. It returns false if the client is gone.
func respond(number uint64, log func(LogEntry), e LogEntry, w *ResponseWriter, closing bool, headOnly bool, dates *dateCache) bool {
	head, body := renderResponse(w.status, w.fields, w.content(), closing, headOnly, dates.at(unixTime()))
	sent := tcp.WriteParts(number, head, body, "")
	conclude(log, e, w.status, sentBytes(sent, w.status, w.size(), headOnly), !sent)
	return sent
}

// refuse answers what is not a request, or is too long, with the status verdict.
func refuse(number uint64, log func(LogEntry), verdict uint64, dates *dateCache) {
	e := refusedEntry(log, "")
	text := refusal(verdict)
	head, body := renderResponse(verdict, nil, text, true, false, dates.at(unixTime()))
	sent := tcp.WriteParts(number, head, body, "")
	conclude(log, e, verdict, sentBytes(sent, verdict, uint64(len(text)), false), !sent)
}

// callUpload is callHandler for an UploadHandler.
func callUpload(h UploadHandler, w *ResponseWriter, r *Request, body *Upload) (returned bool) {
	defer func() {
		if p := recover(); p != nil {
			logPanic(p)
		}
	}()
	h.ServeUpload(w, r, body)
	return true
}

// The methods of a requestReader for a server that calls the handler before the whole body has
// arrived: head, then part until the end of the body, and end. They keep in buf what has arrived and
// was not returned. While the body is read, request is nil, and maxBody is less by the length of the
// data that part has returned of a chunked body.

// head reads the head of the next request, as next does. If the verdict is complete, it returns the
// request without its body.
func (in *requestReader) head() (uint64, *Request) {
	verdict := in.readHead()
	if verdict != complete {
		return verdict, nil
	}
	r := in.request
	in.request = nil
	return complete, r
}

// part returns what has arrived of the body and was not returned yet, or a part of it. If that is "", the
// verdict is needMore if more data must arrive first, and complete if this is the end of the body.
// Otherwise it refuses the request.
func (in *requestReader) part() (uint64, string) {
	if in.chunked {
		return in.chunkPart()
	}
	if in.length == 0 {
		return complete, ""
	}
	n := uint64(len(in.buf))
	if n > in.length {
		n = in.length
	}
	in.length -= n
	return needMore, in.cut(n)
}

// cut takes the first n bytes out of buf.
func (in *requestReader) cut(n uint64) string {
	data := string(in.buf[:n])
	in.buf = in.buf[n:]
	return data
}

// passes says whether data, which has just arrived, is the next part of the body as it is. Then the
// reader does not get it, and it is not copied.
func (in *requestReader) passes(data string) bool {
	n := uint64(len(data))
	if in.chunked || n == 0 || len(in.buf) != 0 || n > in.length {
		return false
	}
	in.length -= n
	return true
}

// end is called after the end of the body, before head reads the next request. maxBody is that of
// Config.
func (in *requestReader) end(maxBody uint64) {
	in.maxBody = maxBody
	in.body = nil
	if len(in.buf) == 0 {
		in.buf = nil // so that a connection does not keep the memory of its last request
	}
}

// chunkPart is part for a chunked body.
func (in *requestReader) chunkPart() (uint64, string) {
	for !in.ended {
		if in.size != 0 {
			return in.dataPart()
		}
		verdict := in.readSize()
		if verdict != complete {
			return verdict, ""
		}
	}
	return in.readTrailers(), ""
}

// dataPart is part for the data of a chunk. It drops the CRLF after the chunk together with its last byte.
// So size is not 0 before the CRLF has arrived.
func (in *requestReader) dataPart() (uint64, string) {
	n := uint64(len(in.buf))
	if n < in.size || n-in.size < 2 {
		if n >= in.size {
			n = in.size - 1
		}
		in.size -= n
		in.maxBody -= n
		return needMore, in.cut(n)
	}
	if in.buf[in.size] != '\r' || in.buf[in.size+1] != '\n' {
		return malformed, ""
	}
	if in.left < 2 {
		return bodyTooLong, ""
	}
	in.left -= 2
	in.maxBody -= in.size
	data := string(in.buf[:in.size])
	in.buf = in.buf[in.size+2:]
	in.size = 0
	return needMore, data
}

// readTrailers reads the trailer fields of a chunked body, and the empty line after them. It checks
// the fields and drops them.
func (in *requestReader) readTrailers() uint64 {
	for {
		verdict, line := in.readLine()
		if verdict != complete {
			return verdict
		}
		if line == "" {
			return complete
		}
		_, ok := parseField(line)
		if !ok {
			return malformed
		}
	}
}
