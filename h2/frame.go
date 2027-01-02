// Package h2 reads and writes the frames of HTTP/2 (RFC 9113, sections 4 and 6).
//
// What a frame is is defined in Wandler/Http/H2/Frame.lean, and how frames make a field block in
// Wandler/Http/H2/Connection.lean (assemble). Reader and Encode are proved to follow them
// (Wandler/Proof/H2.lean).
package h2

// Types of frames.
const (
	DataFrame         uint64 = 0x00
	HeadersFrame      uint64 = 0x01
	PriorityFrame     uint64 = 0x02
	ResetFrame        uint64 = 0x03 // RST_STREAM
	SettingsFrame     uint64 = 0x04
	PushPromiseFrame  uint64 = 0x05
	PingFrame         uint64 = 0x06
	GoawayFrame       uint64 = 0x07
	WindowUpdateFrame uint64 = 0x08
	ContinuationFrame uint64 = 0x09
)

// Flags of frames.
const (
	flagEndStream  byte = 0x01
	flagAck        byte = 0x01
	flagEndHeaders byte = 0x04
	flagPadded     byte = 0x08
	flagPriority   byte = 0x20
)

// Error codes (section 7).
const (
	NoError            uint64 = 0x00
	ProtocolError      uint64 = 0x01
	InternalError      uint64 = 0x02
	FlowControlError   uint64 = 0x03
	SettingsTimeout    uint64 = 0x04
	StreamClosed       uint64 = 0x05
	FrameSizeError     uint64 = 0x06
	RefusedStream      uint64 = 0x07
	Cancel             uint64 = 0x08
	CompressionError   uint64 = 0x09
	ConnectError       uint64 = 0x0a
	EnhanceYourCalm    uint64 = 0x0b
	InadequateSecurity uint64 = 0x0c
	HTTP11Required     uint64 = 0x0d
)

// A Setting is a parameter of a SETTINGS frame.
type Setting struct {
	ID    uint64
	Value uint64
}

// A Frame is a frame. It has the fields that its type says; the others are zero. It does not have
// the priority of HEADERS and PRIORITY, nor the promised stream of PUSH_PROMISE: a server ignores
// the first, and refuses the frame with the second.
type Frame struct {
	Type   uint64
	Stream uint64 // 0 for the connection

	EndStream  bool // DATA, HEADERS
	EndHeaders bool // HEADERS, PUSH_PROMISE, CONTINUATION
	Ack        bool // SETTINGS, PING

	// DATA: the content, without padding. HEADERS, PUSH_PROMISE, CONTINUATION: the fragment of a
	// field block. PING: the 8 octets to send back. GOAWAY: the debug data. A type that the RFC does
	// not define: the payload.
	Data string
	// DATA: how many octets the padding takes, with the one that says its length. They count for flow
	// control, as Data does.
	Padding uint64

	Settings  []Setting // SETTINGS
	Code      uint64    // RST_STREAM, GOAWAY: an error code
	Last      uint64    // GOAWAY: the last stream
	Increment uint64    // WINDOW_UPDATE
}

// An Error is an error of the client. It ends the stream, or the connection if Stream is 0.
type Error struct {
	Stream uint64
	Code   uint64
}

// A rawFrame is a frame before its type gives the payload a meaning (section 4.1).
type rawFrame struct {
	kind    uint64
	flags   byte
	stream  uint64
	payload string
}

func (raw rawFrame) has(flag byte) bool {
	return raw.flags&flag != 0
}

// parse reads the payload of a frame. If it returns false, the payload does not have the layout of
// its type, or the type may not be on the stream.
func parse(raw rawFrame) (Frame, Error, bool) {
	if raw.kind == DataFrame {
		return parseData(raw)
	}
	if raw.kind == HeadersFrame {
		return parseHeaders(raw)
	}
	if raw.kind == PriorityFrame {
		return parsePriority(raw)
	}
	if raw.kind == ResetFrame {
		return parseReset(raw)
	}
	if raw.kind == SettingsFrame {
		return parseSettings(raw)
	}
	if raw.kind == PushPromiseFrame {
		return parsePushPromise(raw)
	}
	if raw.kind == PingFrame {
		return parsePing(raw)
	}
	if raw.kind == GoawayFrame {
		return parseGoaway(raw)
	}
	if raw.kind == WindowUpdateFrame {
		return parseWindowUpdate(raw)
	}
	if raw.kind == ContinuationFrame {
		return parseContinuation(raw)
	}
	return Frame{Type: raw.kind, Stream: raw.stream, Data: raw.payload}, Error{}, true
}

// refuse is what parse returns for an error of the connection.
func refuse(code uint64) (Frame, Error, bool) {
	return Frame{}, Error{Code: code}, false
}

// parseData reads DATA (6.1).
func parseData(raw rawFrame) (Frame, Error, bool) {
	if raw.stream == 0 {
		return refuse(ProtocolError)
	}
	content, code := unpad(raw)
	if code == FrameSizeError {
		return Frame{}, Error{Stream: raw.stream, Code: FrameSizeError}, false
	}
	if code != NoError {
		return refuse(code)
	}
	return Frame{
		Type:      DataFrame,
		Stream:    raw.stream,
		EndStream: raw.has(flagEndStream),
		Data:      content,
		Padding:   uint64(len(raw.payload)) - uint64(len(content)),
	}, Error{}, true
}

// parseHeaders reads HEADERS (6.2).
func parseHeaders(raw rawFrame) (Frame, Error, bool) {
	if raw.stream == 0 {
		return refuse(ProtocolError)
	}
	content, code := unpad(raw)
	if code != NoError {
		return refuse(code)
	}
	if raw.has(flagPriority) {
		if uint64(len(content)) < 5 {
			return refuse(FrameSizeError)
		}
		content = content[5:]
	}
	return Frame{
		Type:       HeadersFrame,
		Stream:     raw.stream,
		EndStream:  raw.has(flagEndStream),
		EndHeaders: raw.has(flagEndHeaders),
		Data:       content,
	}, Error{}, true
}

// parsePriority reads PRIORITY (6.3).
func parsePriority(raw rawFrame) (Frame, Error, bool) {
	if raw.stream == 0 {
		return refuse(ProtocolError)
	}
	if uint64(len(raw.payload)) != 5 {
		return Frame{}, Error{Stream: raw.stream, Code: FrameSizeError}, false
	}
	return Frame{Type: PriorityFrame, Stream: raw.stream}, Error{}, true
}

// parseReset reads RST_STREAM (6.4).
func parseReset(raw rawFrame) (Frame, Error, bool) {
	if raw.stream == 0 {
		return refuse(ProtocolError)
	}
	if uint64(len(raw.payload)) != 4 {
		return refuse(FrameSizeError)
	}
	return Frame{Type: ResetFrame, Stream: raw.stream, Code: number(raw.payload)}, Error{}, true
}

// parseSettings reads SETTINGS (6.5).
func parseSettings(raw rawFrame) (Frame, Error, bool) {
	if raw.stream != 0 {
		return refuse(ProtocolError)
	}
	if raw.has(flagAck) {
		if raw.payload != "" {
			return refuse(FrameSizeError)
		}
		return Frame{Type: SettingsFrame, Ack: true}, Error{}, true
	}
	if uint64(len(raw.payload))%6 != 0 {
		return refuse(FrameSizeError)
	}
	var settings []Setting
	for rest := raw.payload; rest != ""; rest = rest[6:] {
		settings = append(settings, Setting{ID: number(rest[:2]), Value: number(rest[2:6])})
	}
	return Frame{Type: SettingsFrame, Settings: settings}, Error{}, true
}

// parsePushPromise reads PUSH_PROMISE (6.6).
func parsePushPromise(raw rawFrame) (Frame, Error, bool) {
	if raw.stream == 0 {
		return refuse(ProtocolError)
	}
	content, code := unpad(raw)
	if code != NoError {
		return refuse(code)
	}
	if uint64(len(content)) < 4 {
		return refuse(FrameSizeError)
	}
	return Frame{
		Type:       PushPromiseFrame,
		Stream:     raw.stream,
		EndHeaders: raw.has(flagEndHeaders),
		Data:       content[4:],
	}, Error{}, true
}

// parsePing reads PING (6.7).
func parsePing(raw rawFrame) (Frame, Error, bool) {
	if raw.stream != 0 {
		return refuse(ProtocolError)
	}
	if uint64(len(raw.payload)) != 8 {
		return refuse(FrameSizeError)
	}
	return Frame{Type: PingFrame, Ack: raw.has(flagAck), Data: raw.payload}, Error{}, true
}

// parseGoaway reads GOAWAY (6.8).
func parseGoaway(raw rawFrame) (Frame, Error, bool) {
	if raw.stream != 0 {
		return refuse(ProtocolError)
	}
	if uint64(len(raw.payload)) < 8 {
		return refuse(FrameSizeError)
	}
	return Frame{
		Type: GoawayFrame,
		Last: number31(raw.payload[:4]),
		Code: number(raw.payload[4:8]),
		Data: raw.payload[8:],
	}, Error{}, true
}

// parseWindowUpdate reads WINDOW_UPDATE (6.9).
func parseWindowUpdate(raw rawFrame) (Frame, Error, bool) {
	if uint64(len(raw.payload)) != 4 {
		return refuse(FrameSizeError)
	}
	increment := number31(raw.payload)
	if increment == 0 {
		return Frame{}, Error{Stream: raw.stream, Code: ProtocolError}, false
	}
	return Frame{Type: WindowUpdateFrame, Stream: raw.stream, Increment: increment}, Error{}, true
}

// parseContinuation reads CONTINUATION (6.10).
func parseContinuation(raw rawFrame) (Frame, Error, bool) {
	if raw.stream == 0 {
		return refuse(ProtocolError)
	}
	return Frame{
		Type:       ContinuationFrame,
		Stream:     raw.stream,
		EndHeaders: raw.has(flagEndHeaders),
		Data:       raw.payload,
	}, Error{}, true
}

// unpad returns the payload without its padding, and NoError. It returns FrameSizeError if the octet
// with the length of the padding is missing, and ProtocolError if the padding is too long.
func unpad(raw rawFrame) (string, uint64) {
	if !raw.has(flagPadded) {
		return raw.payload, NoError
	}
	if raw.payload == "" {
		return "", FrameSizeError
	}
	padding := uint64(raw.payload[0])
	rest := raw.payload[1:]
	if padding > uint64(len(rest)) {
		return "", ProtocolError
	}
	return rest[:uint64(len(rest))-padding], NoError
}

// number reads an unsigned integer, the most significant octet first. It has at most 8 octets.
func number(octets string) uint64 {
	n := uint64(0)
	for i := uint64(0); i < uint64(len(octets)); i++ {
		n = n*256 + uint64(octets[i])
	}
	return n
}

// number31 reads an integer of 31 bits. The bit before it is reserved, and a receiver ignores it.
func number31(octets string) uint64 {
	return number(octets) % (1 << 31)
}

// Encode is the octets of a frame that a server sends: DATA without padding, HEADERS, RST_STREAM,
// SETTINGS, PING, GOAWAY, WINDOW_UPDATE or CONTINUATION. Its numbers and its payload must fit their
// fields.
func Encode(f Frame) string {
	payload := f.Data
	if f.Type == ResetFrame {
		payload = octets4(f.Code)
	}
	if f.Type == SettingsFrame {
		payload = encodeSettings(f.Settings)
	}
	if f.Type == GoawayFrame {
		payload = octets4(f.Last) + octets4(f.Code) + f.Data
	}
	if f.Type == WindowUpdateFrame {
		payload = octets4(f.Increment)
	}
	flags := byte(0)
	if f.EndStream || f.Ack {
		flags = flagEndStream // which is flagAck
	}
	if f.EndHeaders {
		flags = flags | flagEndHeaders
	}
	length := uint64(len(payload))
	header := []byte{byte(length >> 16), byte(length >> 8), byte(length), byte(f.Type), flags}
	return string(header) + octets4(f.Stream) + payload
}

// DataHeader is the octets of a DATA frame without padding before its payload, which has size octets. A
// server that sends the payload after them, and not Encode of the whole frame, need not copy it.
func DataHeader(stream uint64, endStream bool, size uint64) string {
	flags := byte(0)
	if endStream {
		flags = flagEndStream
	}
	return string([]byte{byte(size >> 16), byte(size >> 8), byte(size), byte(DataFrame), flags,
		byte(stream >> 24), byte(stream >> 16), byte(stream >> 8), byte(stream)})
}

func encodeSettings(settings []Setting) string {
	var payload []byte
	for _, setting := range settings {
		payload = append(payload, byte(setting.ID>>8), byte(setting.ID))
		payload = append(payload, octets4(setting.Value)...)
	}
	return string(payload)
}

// octets4 writes an unsigned integer in 4 octets, the most significant one first.
func octets4(n uint64) string {
	return string([]byte{byte(n >> 24), byte(n >> 16), byte(n >> 8), byte(n)})
}

// EncodeBlock is the octets of a field block: a HEADERS frame, and CONTINUATION frames for what does
// not fit into its payload, which may have size octets (4.3). No other frame may be sent between
// them. size is SETTINGS_MAX_FRAME_SIZE of the client, and not 0.
func EncodeBlock(stream uint64, endStream bool, block string, size uint64) string {
	if uint64(len(block)) <= size {
		return Encode(Frame{
			Type:       HeadersFrame,
			Stream:     stream,
			EndStream:  endStream,
			EndHeaders: true,
			Data:       block,
		})
	}
	first := Frame{Type: HeadersFrame, Stream: stream, EndStream: endStream, Data: block[:size]}
	out := []byte(Encode(first))
	rest := block[size:]
	for uint64(len(rest)) > size {
		out = append(out, Encode(Frame{Type: ContinuationFrame, Stream: stream, Data: rest[:size]})...)
		rest = rest[size:]
	}
	last := Frame{Type: ContinuationFrame, Stream: stream, EndHeaders: true, Data: rest}
	return string(append(out, Encode(last)...))
}
