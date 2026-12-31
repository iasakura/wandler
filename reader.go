package wandler

// A requestReader reads the requests that arrive on a connection. It reads a head once, and does
// not look at a body before all of it has arrived. So its time grows with the number of bytes, and
// not with how many pieces they arrive in.
type requestReader struct {
	// buf holds the bytes that have arrived and are not read yet.
	buf []byte
	// If request is nil, buf starts with a request, and no empty line starts in its first searched
	// bytes.
	searched uint64
	// If request is not nil, it is the request whose head was read last, without its body, which
	// has length bytes and is at the start of buf.
	request *Request
	length  uint64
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
	return in.readBody()
}

// readHead sets request and length if the verdict is complete.
func (in *requestReader) readHead() uint64 {
	n := uint64(len(in.buf))
	end, found := headEnd(in.buf, in.searched)
	if !found {
		if n >= maxHead {
			return refused
		}
		if n > 3 {
			in.searched = n - 3
		}
		return needMore
	}
	if end+4 > maxHead {
		return refused
	}
	r, length, ok := parseHead(string(in.buf[:end]))
	if !ok {
		return refused
	}
	in.buf = in.buf[end+4:]
	in.searched = 0
	in.request = r
	in.length = length
	return complete
}

// readBody returns request with its body if the verdict is complete.
func (in *requestReader) readBody() (uint64, *Request) {
	if uint64(len(in.buf)) < in.length {
		return needMore, nil
	}
	r := in.request
	r.Body = string(in.buf[:in.length])
	in.request = nil
	in.buf = in.buf[in.length:]
	if len(in.buf) == 0 {
		in.buf = nil // so that a connection does not keep the memory of its last request
	}
	return complete, r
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
