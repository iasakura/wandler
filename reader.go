package wandler

// A requestReader reads the requests that arrive on a connection. It reads a head once, and a chunk
// of a chunked body once, and does not look at the data of a body or of a chunk before all of it has
// arrived. So its time is proportional to the number of bytes, however they are cut into pieces.
type requestReader struct {
	// The limits of Config. Longer requests are refused.
	maxHead uint64
	maxBody uint64
	// buf holds the bytes that have arrived and are not read yet.
	buf []byte
	// If request is nil, buf starts with the head of the next request, and no empty line starts in
	// its first searched bytes.
	searched uint64
	// If request is not nil, it is the next request, without its body. Unless chunked, the body has
	// length bytes, and is at the start of buf.
	request *Request
	length  uint64
	// If chunked, body is the data of the chunks that have been read, and buf starts with the next
	// chunk.
	chunked bool
	body    []byte
}

// newReader returns a reader that has received nothing. config has no 0 that stands for a default.
func newReader(config Config) *requestReader {
	return &requestReader{maxHead: config.MaxHead, maxBody: config.MaxBody}
}

// add adds data that has arrived.
func (in *requestReader) add(data string) {
	in.buf = append(in.buf, data...)
}

// isEmpty says whether no byte of the next request has arrived.
func (in *requestReader) isEmpty() bool {
	return in.request == nil && len(in.buf) == 0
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
			return refused
		}
		if n > 3 {
			in.searched = n - 3
		}
		return needMore
	}
	if end+4 > in.maxHead {
		return refused
	}
	r, digits, chunked, ok := parseHead(string(in.buf[:end]))
	if !ok {
		return refused
	}
	length, ok := parseLength(digits, in.maxBody)
	if !ok {
		return refused
	}
	in.buf = in.buf[end+4:]
	in.searched = 0
	in.request = r
	in.length = length
	in.chunked = chunked
	return complete
}

// readBody returns request with its body if the verdict is complete.
func (in *requestReader) readBody() (uint64, *Request) {
	if uint64(len(in.buf)) < in.length {
		return needMore, nil
	}
	return complete, in.finish(string(in.buf[:in.length]), in.buf[in.length:])
}

// readChunks reads the chunks that have arrived. It returns request with its body if the verdict is
// complete.
func (in *requestReader) readChunks() (uint64, *Request) {
	for {
		verdict, size, start := chunkSize(in.buf)
		if verdict != complete {
			return verdict, nil
		}
		rest := in.buf[start:]
		if size == 0 {
			verdict := chunkedEnd(rest)
			if verdict != complete {
				return verdict, nil
			}
			return complete, in.finish(string(in.body), rest[2:])
		}
		if size > in.maxBody-uint64(len(in.body)) {
			return refused, nil
		}
		if uint64(len(rest)) < size+2 {
			return needMore, nil
		}
		if rest[size] != '\r' || rest[size+1] != '\n' {
			return refused, nil
		}
		in.body = append(in.body, rest[:size]...)
		in.buf = rest[size+2:]
	}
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
