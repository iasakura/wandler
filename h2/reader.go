package h2

// MaxFrame is the longest payload that a client may send. A server that does not send
// SETTINGS_MAX_FRAME_SIZE has announced it (RFC 9113, section 6.5.2).
const MaxFrame uint64 = 16384

// Verdicts of Reader.Next.
const (
	// NeedMore: the next frame has not arrived. More octets must arrive first.
	NeedMore uint64 = 0
	// Part: Next has read a part of a field block, and frames are missing that it goes on in. There
	// may be more frames to read.
	Part uint64 = 1
	// Complete: Next has read a frame, or the last part of a field block.
	Complete uint64 = 2
	// Failed: the client has made an error. If it is one of a stream, there may be more frames to
	// read. If it is one of the connection, the reader must not be used any more.
	Failed uint64 = 3
)

// A Reader reads the frames that one client sends on one connection, after the connection preface.
// It looks at the header of a frame, and at a payload when all of it has arrived, and keeps what it
// has read of a field block. So its time is proportional to the number of octets, however they are
// cut into pieces.
type Reader struct {
	// The longest field block, in octets. The client has made an error if it sends a longer one.
	maxBlock uint64
	// buf holds the octets that have arrived and are not read yet.
	buf []byte
	// If inBlock, block is what has been read of a field block that has not ended. It is for stream,
	// and endStream says whether its HEADERS frame ends the stream.
	inBlock   bool
	stream    uint64
	endStream bool
	block     []byte
}

// NewReader returns a reader that has received nothing. maxBlock limits the octets of a field block,
// not its frames: a client may send CONTINUATION frames with no octets without end, and the caller must
// count the verdict Part to stop it.
func NewReader(maxBlock uint64) *Reader {
	return &Reader{maxBlock: maxBlock}
}

// Add adds octets that have arrived.
func (r *Reader) Add(octets string) {
	r.buf = append(r.buf, octets...)
}

// Next reads the next frame. If the verdict is Complete, it returns the frame. For a field block, this
// is a HEADERS frame with the whole block and EndHeaders, also if the client has sent the block in
// several frames. If the verdict is Failed, Next returns the error.
//
// Any frame that is longer than MaxFrame is an error of the connection, which Next finds as soon as
// the header of the frame has arrived. So the reader never holds more than one frame that is not
// complete, one field block, and what the last call of Add has added.
func (r *Reader) Next() (uint64, Frame, Error) {
	verdict, raw := r.cut()
	if verdict == NeedMore {
		return NeedMore, Frame{}, Error{}
	}
	if verdict == Failed {
		return Failed, Frame{}, Error{Code: FrameSizeError}
	}
	frame, err, ok := parse(raw)
	if !ok {
		if r.inBlock && err.Stream != 0 {
			// Only CONTINUATION may come here (6.2), and that frame has no errors of a stream.
			return Failed, Frame{}, Error{Code: ProtocolError}
		}
		return Failed, Frame{}, err
	}
	return r.assemble(frame)
}

// cut takes the next frame from buf if the verdict is Complete. The verdict is Failed if the frame is
// too long.
func (r *Reader) cut() (uint64, rawFrame) {
	n := uint64(len(r.buf))
	if n < 9 {
		return NeedMore, rawFrame{}
	}
	header := string(r.buf[:9])
	length := number(header[:3])
	if length > MaxFrame {
		return Failed, rawFrame{}
	}
	if n-9 < length {
		return NeedMore, rawFrame{}
	}
	raw := rawFrame{
		kind:    uint64(header[3]),
		flags:   header[4],
		stream:  number31(header[5:]),
		payload: string(r.buf[9 : 9+length]),
	}
	r.buf = r.buf[9+length:]
	if len(r.buf) == 0 {
		r.buf = nil // so that a connection does not keep the memory of its last frame
	}
	return Complete, raw
}

// assemble adds a frame to the frames before it (4.3).
func (r *Reader) assemble(f Frame) (uint64, Frame, Error) {
	if !r.inBlock {
		if f.Type == ContinuationFrame {
			return Failed, Frame{}, Error{Code: ProtocolError}
		}
		if f.Type != HeadersFrame {
			return Complete, f, Error{}
		}
		if uint64(len(f.Data)) > r.maxBlock {
			return Failed, Frame{}, Error{Code: EnhanceYourCalm}
		}
		if f.EndHeaders {
			return Complete, f, Error{}
		}
		r.inBlock = true
		r.stream = f.Stream
		r.endStream = f.EndStream
		r.block = []byte(f.Data)
		return Part, Frame{}, Error{}
	}
	if f.Type != ContinuationFrame || f.Stream != r.stream {
		return Failed, Frame{}, Error{Code: ProtocolError}
	}
	if uint64(len(f.Data)) > r.maxBlock-uint64(len(r.block)) {
		return Failed, Frame{}, Error{Code: EnhanceYourCalm}
	}
	r.block = append(r.block, f.Data...)
	if !f.EndHeaders {
		return Part, Frame{}, Error{}
	}
	whole := Frame{
		Type:       HeadersFrame,
		Stream:     r.stream,
		EndStream:  r.endStream,
		EndHeaders: true,
		Data:       string(r.block),
	}
	r.inBlock = false
	r.block = nil
	return Complete, whole, Error{}
}
