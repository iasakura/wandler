package wandler

import "github.com/iasakura/wandler/tcp"

// This file reads what another server answers. Wandler/Http/Answer.lean says what a response is
// there: IsAnswer, and readAnswer, which the functions here compute.

// An answerReader reads the response on a connection that the program opened. It looks at the bytes
// of a head, a line or a body once, however the other server cuts them into pieces.
type answerReader struct {
	conn uint64
	// buf holds the bytes that have arrived and are not read yet.
	buf []byte
	// left is how many bytes the heads may still have and, in a chunked body, the bytes that are not
	// data.
	left uint64
}

// readAnswer reads the response to a request with this method. The last result is false if the other
// server does not send one, or sends one that is not valid, or is larger than config allows.
//
// The second result says whether the connection can be used for another request (LeavesOpen in
// Wandler/Http/KeepAlive.lean): the response says where it ends, nothing has arrived after that, and the
// server goes on with the connection. It is false if the last one is.
//
// Interim responses, which a server may send before the response without being asked (RFC 9110,
// section 15.2), are dropped.
func (in *answerReader) readAnswer(method string, config AskConfig) (*Answer, bool, bool) {
	in.left = config.MaxHead
	for {
		head, ok := in.readHead()
		if !ok {
			return nil, false, false
		}
		version, status, fields, ok := parseAnswerHead(head)
		if !ok {
			return nil, false, false
		}
		if status < 100 || status > 199 {
			body, ends, ok := in.readBody(method, version, status, fields, config)
			if !ok {
				return nil, false, false
			}
			open := ends && len(in.buf) == 0 && staysOpen(version, fields)
			return &Answer{Status: status, Fields: otherFields(fields), Body: body}, open, true
		}
	}
}

// receive waits for more bytes, and adds them to buf. It returns false if there are none.
func (in *answerReader) receive() bool {
	data, ok := tcp.ReadDialed(in.conn, 16384)
	if !ok {
		return false
	}
	in.buf = append(in.buf, data...)
	return true
}

// wait receives until buf has n bytes or more.
func (in *answerReader) wait(n uint64) bool {
	for uint64(len(in.buf)) < n {
		if !in.receive() {
			return false
		}
	}
	return true
}

// readHead takes a head, and returns it without the empty line that ends it. With that it has at most
// left bytes.
func (in *answerReader) readHead() (string, bool) {
	searched := uint64(0) // no empty line starts in the first searched bytes of buf
	for {
		n := uint64(len(in.buf))
		end, found := headEnd(in.buf, searched)
		if found {
			if end+4 > in.left {
				return "", false
			}
			head := string(in.buf[:end])
			in.left -= end + 4
			in.buf = in.buf[end+4:]
			return head, true
		}
		if n >= in.left {
			return "", false
		}
		if n > 3 {
			searched = n - 3
		}
		if !in.receive() {
			return "", false
		}
	}
}

// readLine takes a line of a chunked body, and returns it without its CRLF. With that it has at most
// left bytes.
func (in *answerReader) readLine() (string, bool) {
	searched := uint64(0) // no CRLF starts in the first searched bytes of buf
	for {
		n := uint64(len(in.buf))
		end, found := lineEnd(in.buf, searched)
		if found {
			if end+2 > in.left {
				return "", false
			}
			line := string(in.buf[:end])
			in.left -= end + 2
			in.buf = in.buf[end+2:]
			return line, true
		}
		if n >= in.left {
			return "", false
		}
		if n > 1 {
			searched = n - 1
		}
		if !in.receive() {
			return "", false
		}
	}
}

// readBody takes the body of a response with this head, to a request with this method, and returns it. How
// it is delimited is in RFC 9112, section 6.3. The second result says whether the response says where its
// body ends. If not, the body ends with the connection.
func (in *answerReader) readBody(method string, version string, status uint64, fields []Field, config AskConfig) (string, bool, bool) {
	if method == "HEAD" || noBody(status) {
		return "", true, true
	}
	digits, chunked, ok := bodyLength(fields)
	if !ok || chunked && version != "HTTP/1.1" {
		return "", false, false
	}
	if chunked {
		in.left = config.MaxOverhead
		body, ok := in.readChunks(config.MaxBody)
		return body, true, ok
	}
	_, lengths := lookup(fields, "content-length")
	if lengths == 0 {
		body, ok := in.readToEnd(config.MaxBody)
		return body, false, ok
	}
	length, ok := parseLength(digits, config.MaxBody)
	if !ok || !in.wait(length) {
		return "", false, false
	}
	body := string(in.buf[:length])
	in.buf = in.buf[length:]
	return body, true, true
}

// readChunks returns the data of a chunked body, as readChunks of a requestReader does.
func (in *answerReader) readChunks(maxBody uint64) (string, bool) {
	body := []byte("")
	for {
		line, ok := in.readLine()
		if !ok {
			return "", false
		}
		digits, ok := chunkSize(line)
		if !ok {
			return "", false
		}
		size, ok := parseSize(digits, maxBody-uint64(len(body)))
		if !ok {
			return "", false
		}
		if size == 0 {
			return string(body), in.readTrailers()
		}
		if !in.wait(size) {
			return "", false
		}
		body = append(body, in.buf[:size]...)
		in.buf = in.buf[size:]
		line, ok = in.readLine() // the CRLF after the data
		if !ok || line != "" {
			return "", false
		}
	}
}

// readTrailers reads the trailer fields of a chunked body, which are checked and dropped, and the
// empty line after them.
func (in *answerReader) readTrailers() bool {
	for {
		line, ok := in.readLine()
		if !ok {
			return false
		}
		if line == "" {
			return true
		}
		_, ok = parseField(line)
		if !ok {
			return false
		}
	}
}

// readToEnd returns all that the other server sends until it ends the connection. It returns false if
// the connection ends in another way, when a part of the body may be missing (RFC 9112, section 8).
func (in *answerReader) readToEnd(maxBody uint64) (string, bool) {
	for uint64(len(in.buf)) <= maxBody {
		if !in.receive() {
			return string(in.buf), tcp.EndedDialed(in.conn)
		}
	}
	return "", false
}

// parseAnswerHead reads the status line and the fields of a response: its version, its status and its
// fields.
func parseAnswerHead(head string) (string, uint64, []Field, bool) {
	line, rest, more, ok := cutLine(head)
	if !ok {
		return "", 0, nil, false
	}
	version, status, ok := parseStatusLine(line)
	if !ok {
		return "", 0, nil, false
	}
	var fields []Field
	for more {
		line, rest, more, ok = cutLine(rest)
		if !ok {
			return "", 0, nil, false
		}
		f, ok := parseField(line)
		if !ok {
			return "", 0, nil, false
		}
		fields = append(fields, f)
	}
	return version, status, fields, true
}

// parseStatusLine reads "HTTP/1.1 200 reason", where the reason may be empty, or the same of HTTP/1.0:
// the version and the status.
func parseStatusLine(line string) (string, uint64, bool) {
	version, rest, ok := cutByte(line, ' ')
	if !ok || version != "HTTP/1.1" && version != "HTTP/1.0" {
		return "", 0, false
	}
	digits, reason, ok := cutByte(rest, ' ')
	if !ok || len(digits) != 3 || !isDigits(digits) || !isFieldValue(reason) {
		return "", 0, false
	}
	status, ok := parseLength(digits, 999)
	return version, status, ok
}

// staysOpen says whether the server goes on with a connection after a response with this version and these
// fields (RFC 9112, section 9.3): it speaks HTTP/1.1 and does not say close. To be sure of that, any value
// of the field connection but keep-alive counts as close.
func staysOpen(version string, fields []Field) bool {
	if version != "HTTP/1.1" {
		return false
	}
	for _, f := range fields {
		if equalLower(f.Name, "connection") && !equalLower(f.Value, "keep-alive") {
			return false
		}
	}
	return true
}

// otherFields returns fields without those that only matter for the connection (isReserved).
func otherFields(fields []Field) []Field {
	var others []Field
	for _, f := range fields {
		if !isReserved(f.Name) {
			others = append(others, f)
		}
	}
	return others
}
