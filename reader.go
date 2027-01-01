package wandler

// A requestReader reads the requests that arrive on a connection. It reads a head once, and a line
// and the data of a chunk once. It does not look at the data of a body or of a chunk before all of
// it has arrived. So its time is proportional to the number of bytes, however they are cut into
// pieces.
type requestReader struct {
	// The limits of Config. Longer requests are refused.
	maxHead     uint64
	maxBody     uint64
	maxOverhead uint64
	// buf and then rest hold the bytes that have arrived and are not read yet.
	buf []byte
	// rest is "", or what was missing of the body of request: that and nothing more, as it arrived. So the
	// body is copied once, when buf and rest are joined.
	rest string
	// If request is nil, buf starts with the head of the next request, and no empty line starts in
	// its first searched bytes. If a line of a chunked body is next, no CRLF starts in them.
	searched uint64
	// If request is not nil, it is the next request, without its body. Unless chunked, the body has
	// length bytes, and is at the start of buf.
	request *Request
	length  uint64
	// If chunked, body is the data of the chunks that have been read, and the rest of the chunked
	// body may have left bytes that are not data.
	chunked bool
	body    []byte
	left    uint64
	// What buf starts with in a chunked body: the trailer fields if ended, else the data of a chunk
	// if size is not 0, which is its length, else the first line of a chunk.
	ended bool
	size  uint64
}

// newReader returns a reader that has received nothing. config has no 0 that stands for a default.
func newReader(config Config) *requestReader {
	return &requestReader{maxHead: config.MaxHead, maxBody: config.MaxBody, maxOverhead: config.MaxOverhead}
}

// add adds data that has arrived.
func (in *requestReader) add(data string) {
	n := in.missing()
	if n != 0 && uint64(len(data)) == n {
		in.rest = data
		return
	}
	in.buf = append(in.buf, in.rest...)
	in.rest = ""
	in.buf = append(in.buf, data...)
}

// missing returns how many bytes of the body of the next request have not arrived. It returns 0 if none is
// missing, or if the reader does not know: before it has read the head, and in a chunked body.
func (in *requestReader) missing() uint64 {
	n := uint64(len(in.buf))
	if in.request == nil || in.chunked || in.rest != "" || n >= in.length {
		return 0
	}
	return in.length - n
}

// isEmpty says whether no byte of the next request has arrived.
func (in *requestReader) isEmpty() bool {
	return in.request == nil && len(in.buf) == 0
}

// waiting returns the next request, without its body, if next has read its head but not its body, and
// nil otherwise.
func (in *requestReader) waiting() *Request {
	return in.request
}

// next reads the next request, which it returns if the verdict is complete. If the verdict is
// needMore, more data must arrive first. It computes parseRequest of Wandler/Http/Message.lean on
// the bytes that have arrived after the last request that it returned.
func (in *requestReader) next() (uint64, *Request) {
	if in.request == nil {
		verdict := in.readHead()
		if verdict != complete {
			return verdict, nil
		}
	}
	if in.chunked {
		return in.readChunks()
	}
	return in.readBody()
}

// readHead sets request, length and chunked if the verdict is complete.
func (in *requestReader) readHead() uint64 {
	n := uint64(len(in.buf))
	end, found := headEnd(in.buf, in.searched)
	if !found {
		if n > in.maxHead {
			return headTooLong
		}
		if n > 3 {
			in.searched = n - 3
		}
		return needMore
	}
	if end+4 > in.maxHead {
		return headTooLong
	}
	r, digits, chunked, ok := parseHead(string(in.buf[:end]))
	if !ok {
		return malformed
	}
	length, ok := parseLength(digits, in.maxBody)
	if !ok {
		return bodyTooLong
	}
	in.buf = in.buf[end+4:]
	in.searched = 0
	in.request = r
	in.length = length
	in.chunked = chunked
	in.left = in.maxOverhead
	in.ended = false
	in.size = 0
	return complete
}

// readBody returns request with its body if the verdict is complete.
func (in *requestReader) readBody() (uint64, *Request) {
	if in.rest != "" {
		body := string(in.buf) + in.rest
		in.rest = ""
		return complete, in.finish(body, nil)
	}
	if uint64(len(in.buf)) < in.length {
		return needMore, nil
	}
	return complete, in.finish(string(in.buf[:in.length]), in.buf[in.length:])
}

// readChunks reads what has arrived of a chunked body (RFC 9112, section 7.1). Chunk extensions and
// trailer fields are checked and dropped. It returns request with its body if the verdict is
// complete.
func (in *requestReader) readChunks() (uint64, *Request) {
	for !in.ended {
		verdict := in.readChunk()
		if verdict != complete {
			return verdict, nil
		}
	}
	for {
		verdict, line := in.readLine()
		if verdict != complete {
			return verdict, nil
		}
		if line == "" {
			return complete, in.finish(string(in.body), in.buf)
		}
		_, ok := parseField(line)
		if !ok {
			return malformed, nil
		}
	}
}

// readChunk reads the next part of a chunk: its first line, or its data.
func (in *requestReader) readChunk() uint64 {
	if in.size == 0 {
		return in.readSize()
	}
	return in.readData()
}

// readSize reads the first line of a chunk, and sets ended and size.
func (in *requestReader) readSize() uint64 {
	verdict, line := in.readLine()
	if verdict != complete {
		return verdict
	}
	digits, ok := chunkSize(line)
	if !ok {
		return malformed
	}
	size, ok := parseSize(digits, in.maxBody-uint64(len(in.body)))
	if !ok {
		return bodyTooLong
	}
	in.ended = size == 0
	in.size = size
	return complete
}

// readData moves the data of a chunk from buf to body, and drops the CRLF after it.
func (in *requestReader) readData() uint64 {
	n := uint64(len(in.buf))
	if n < in.size || n-in.size < 2 {
		return needMore
	}
	if in.buf[in.size] != '\r' || in.buf[in.size+1] != '\n' {
		return malformed
	}
	if in.left < 2 {
		return bodyTooLong
	}
	in.left -= 2
	in.body = append(in.body, in.buf[:in.size]...)
	in.buf = in.buf[in.size+2:]
	in.size = 0
	return complete
}

// readLine takes a line of a chunked body from buf, and returns it without its CRLF. With the CRLF
// it has at most left bytes: the verdict is bodyTooLong for a longer one, and for bytes that can only
// be the start of a longer one.
func (in *requestReader) readLine() (uint64, string) {
	n := uint64(len(in.buf))
	end, found := lineEnd(in.buf, in.searched)
	if !found {
		if n >= in.left {
			return bodyTooLong, ""
		}
		if n > 1 {
			in.searched = n - 1
		}
		return needMore, ""
	}
	if end+2 > in.left {
		return bodyTooLong, ""
	}
	line := string(in.buf[:end])
	in.left -= end + 2
	in.buf = in.buf[end+2:]
	in.searched = 0
	return complete, line
}

// finish returns request with this body. The bytes after the request are rest.
func (in *requestReader) finish(body string, rest []byte) *Request {
	r := in.request
	r.Body = body
	in.request = nil
	in.body = nil
	in.buf = rest
	if len(rest) == 0 {
		in.buf = nil // so that a connection does not keep the memory of its last request
	}
	return r
}

// headEnd finds the first empty line (CRLF CRLF) of buf that starts at i or later.
func headEnd(buf []byte, i uint64) (uint64, bool) {
	n := uint64(len(buf))
	for ; i+4 <= n; i++ {
		if buf[i] == '\r' && buf[i+1] == '\n' && buf[i+2] == '\r' && buf[i+3] == '\n' {
			return i, true
		}
	}
	return 0, false
}

// lineEnd finds the first CRLF of buf that starts at i or later.
func lineEnd(buf []byte, i uint64) (uint64, bool) {
	n := uint64(len(buf))
	for ; i+2 <= n; i++ {
		if buf[i] == '\r' && buf[i+1] == '\n' {
			return i, true
		}
	}
	return 0, false
}
