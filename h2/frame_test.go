package h2

import (
	"encoding/hex"
	"math/rand"
	"reflect"
	"strings"
	"testing"
)

// octets reads hex digits; spaces separate the parts of a frame.
func octets(t *testing.T, digits string) string {
	t.Helper()
	s, err := hex.DecodeString(strings.ReplaceAll(digits, " ", ""))
	if err != nil {
		t.Fatal(err)
	}
	return string(s)
}

// next gives octets to a new reader, and returns what it reads first.
func next(octets string) (uint64, Frame, Error) {
	r := NewReader(1 << 16)
	r.Add(octets)
	return r.Next()
}

// TestReadsFrames reads a frame of each type (RFC 9113, section 6).
func TestReadsFrames(t *testing.T) {
	for _, c := range []struct {
		name, octets string
		want         Frame
	}{
		{"DATA", "000003 00 01 00000005 616263",
			Frame{Type: DataFrame, Stream: 5, EndStream: true, Data: "abc"}},
		{"DATA with padding", "000006 00 08 00000005 02 616263 0000",
			Frame{Type: DataFrame, Stream: 5, Data: "abc", Padding: 3}},
		{"DATA with padding of no octets", "000002 00 08 00000005 00 61",
			Frame{Type: DataFrame, Stream: 5, Data: "a", Padding: 1}},
		{"DATA with the reserved bit", "000000 00 00 80000005",
			Frame{Type: DataFrame, Stream: 5}},
		{"HEADERS", "000002 01 05 00000001 8286",
			Frame{Type: HeadersFrame, Stream: 1, EndStream: true, EndHeaders: true, Data: "\x82\x86"}},
		{"HEADERS with a priority and padding", "000009 01 2c 00000001 01 80000003 10 8286 00",
			Frame{Type: HeadersFrame, Stream: 1, EndHeaders: true, Data: "\x82\x86"}},
		{"PRIORITY", "000005 02 00 00000001 00000003 10",
			Frame{Type: PriorityFrame, Stream: 1}},
		{"RST_STREAM", "000004 03 00 00000001 00000008",
			Frame{Type: ResetFrame, Stream: 1, Code: Cancel}},
		{"SETTINGS", "00000c 04 00 00000000 0003 00000064 0004 7fffffff",
			Frame{Type: SettingsFrame, Settings: []Setting{{3, 100}, {4, 1<<31 - 1}}}},
		{"SETTINGS with no parameter", "000000 04 00 00000000",
			Frame{Type: SettingsFrame}},
		{"SETTINGS, acknowledged", "000000 04 01 00000000",
			Frame{Type: SettingsFrame, Ack: true}},
		{"PUSH_PROMISE", "000005 05 04 00000001 00000002 82",
			Frame{Type: PushPromiseFrame, Stream: 1, EndHeaders: true, Data: "\x82"}},
		{"PING", "000008 06 00 00000000 0102030405060708",
			Frame{Type: PingFrame, Data: "\x01\x02\x03\x04\x05\x06\x07\x08"}},
		{"GOAWAY", "00000a 07 00 00000000 80000007 0000000b 6869",
			Frame{Type: GoawayFrame, Last: 7, Code: EnhanceYourCalm, Data: "hi"}},
		{"WINDOW_UPDATE", "000004 08 00 00000000 80000400",
			Frame{Type: WindowUpdateFrame, Increment: 1024}},
		{"a type that the RFC does not define", "000001 ff ff 00000009 2a",
			Frame{Type: 0xff, Stream: 9, Data: "*"}},
	} {
		verdict, got, err := next(octets(t, c.octets))
		if verdict != Complete || !reflect.DeepEqual(got, c.want) {
			t.Errorf("%s: verdict %d, %+v, %+v; want %+v", c.name, verdict, got, err, c.want)
		}
	}
}

// TestRefusesFrames reads frames that do not have the layout of their type.
func TestRefusesFrames(t *testing.T) {
	for _, c := range []struct {
		name, octets string
		want         Error
	}{
		{"DATA on the connection", "000000 00 00 00000000", Error{Code: ProtocolError}},
		{"DATA without the length of the padding", "000000 00 08 00000005", Error{5, FrameSizeError}},
		{"DATA with too much padding", "000002 00 08 00000005 02 00", Error{Code: ProtocolError}},
		{"HEADERS on the connection", "000001 01 05 00000000 82", Error{Code: ProtocolError}},
		{"HEADERS with too much padding", "000002 01 0c 00000001 02 00", Error{Code: ProtocolError}},
		{"HEADERS without the priority", "000004 01 24 00000001 00000000", Error{Code: FrameSizeError}},
		{"PRIORITY on the connection", "000005 02 00 00000000 0000000000", Error{Code: ProtocolError}},
		{"PRIORITY of 4 octets", "000004 02 00 00000001 00000000", Error{1, FrameSizeError}},
		{"RST_STREAM on the connection", "000004 03 00 00000000 00000000", Error{Code: ProtocolError}},
		{"RST_STREAM of 3 octets", "000003 03 00 00000001 000000", Error{Code: FrameSizeError}},
		{"SETTINGS on a stream", "000000 04 00 00000001", Error{Code: ProtocolError}},
		{"SETTINGS, acknowledged with a parameter", "000006 04 01 00000000 000300000064",
			Error{Code: FrameSizeError}},
		{"SETTINGS of 5 octets", "000005 04 00 00000000 0003000000", Error{Code: FrameSizeError}},
		{"PUSH_PROMISE on the connection", "000004 05 04 00000000 00000002", Error{Code: ProtocolError}},
		{"PUSH_PROMISE of 3 octets", "000003 05 04 00000001 000000", Error{Code: FrameSizeError}},
		{"PING on a stream", "000008 06 00 00000001 0000000000000000", Error{Code: ProtocolError}},
		{"PING of 7 octets", "000007 06 00 00000000 00000000000000", Error{Code: FrameSizeError}},
		{"GOAWAY on a stream", "000008 07 00 00000001 0000000000000000", Error{Code: ProtocolError}},
		{"GOAWAY of 7 octets", "000007 07 00 00000000 00000000000000", Error{Code: FrameSizeError}},
		{"WINDOW_UPDATE of 3 octets", "000003 08 00 00000001 000000", Error{Code: FrameSizeError}},
		{"WINDOW_UPDATE of 0 for a stream", "000004 08 00 00000001 80000000", Error{1, ProtocolError}},
		{"WINDOW_UPDATE of 0 for the connection", "000004 08 00 00000000 00000000",
			Error{Code: ProtocolError}},
		{"CONTINUATION after no HEADERS", "000000 09 04 00000001", Error{Code: ProtocolError}},
	} {
		verdict, got, err := next(octets(t, c.octets))
		if verdict != Failed || err != c.want {
			t.Errorf("%s: verdict %d, %+v, %+v; want %+v", c.name, verdict, got, err, c.want)
		}
	}
}

// randomText is up to n octets, mostly few.
func randomText(rng *rand.Rand, n int) string {
	s := make([]byte, rng.Intn(1+rng.Intn(n+1)))
	rng.Read(s)
	return string(s)
}

// randomFrame is a frame that Encode may write.
func randomFrame(rng *rand.Rand) Frame {
	stream := uint64(1 + rng.Intn(1+rng.Intn(1<<31-1)))
	flip := func() bool { return rng.Intn(2) == 0 }
	switch rng.Intn(7) {
	case 0:
		return Frame{Type: DataFrame, Stream: stream, EndStream: flip(), Data: randomText(rng, 300)}
	case 1:
		return Frame{Type: HeadersFrame, Stream: stream, EndStream: flip(), EndHeaders: true,
			Data: randomText(rng, 300)}
	case 2:
		return Frame{Type: ResetFrame, Stream: stream, Code: uint64(rng.Uint32())}
	case 3:
		f := Frame{Type: SettingsFrame, Ack: flip()}
		for range rng.Intn(5) {
			if !f.Ack {
				f.Settings = append(f.Settings, Setting{uint64(rng.Intn(1 << 16)), uint64(rng.Uint32())})
			}
		}
		return f
	case 4:
		octets := make([]byte, 8)
		rng.Read(octets)
		return Frame{Type: PingFrame, Ack: flip(), Data: string(octets)}
	case 5:
		return Frame{Type: GoawayFrame, Last: stream, Code: uint64(rng.Uint32()), Data: randomText(rng, 20)}
	default:
		f := Frame{Type: WindowUpdateFrame, Increment: uint64(1 + rng.Intn(1<<31-1))}
		if flip() {
			f.Stream = stream
		}
		return f
	}
}

// TestReadsWhatEncodeWrites writes frames, and reads them back.
func TestReadsWhatEncodeWrites(t *testing.T) {
	rng := rand.New(rand.NewSource(1))
	r := NewReader(1 << 16)
	for range 20000 {
		want := randomFrame(rng)
		r.Add(Encode(want))
		verdict, got, err := r.Next()
		if verdict != Complete || !reflect.DeepEqual(got, want) {
			t.Fatalf("verdict %d, %+v, %+v; want %+v", verdict, got, err, want)
		}
	}
	if verdict, _, _ := r.Next(); verdict != NeedMore || len(r.buf) != 0 {
		t.Errorf("verdict %d, and %d octets are left", verdict, len(r.buf))
	}
}

// TestEncodeBlock writes field blocks for clients with frames of several sizes.
func TestDataHeader(t *testing.T) {
	for _, size := range []int{0, 1, 255, 256, 16384, 100000} {
		for _, stream := range []uint64{1, 259, 1<<31 - 1} {
			for _, last := range []bool{false, true} {
				data := strings.Repeat("x", size)
				want := Encode(Frame{Type: DataFrame, Stream: stream, EndStream: last, Data: data})
				if got := DataHeader(stream, last, uint64(size)) + data; got != want {
					t.Errorf("%d octets on stream %d: header %x, want %x", size, stream, got[:9], want[:9])
				}
			}
		}
	}
}

func TestEncodeBlock(t *testing.T) {
	for _, c := range []struct{ length, size, frames int }{
		{0, 5, 1}, {4, 5, 1}, {5, 5, 1}, {6, 5, 2}, {10, 5, 2}, {11, 5, 3}, {7, 1, 7},
		{16384, 16384, 1}, {16385, 16384, 2}, {100000, 16384, 7}, {20000, 1 << 24, 1},
	} {
		block := strings.Repeat("x", c.length)
		out := EncodeBlock(3, true, block, uint64(c.size))
		if want := c.length + 9*c.frames; len(out) != want {
			t.Errorf("%+v: %d octets, want %d", c, len(out), want)
		}
		if c.size > int(MaxFrame) {
			continue // a server does not read such a frame
		}
		r := NewReader(1 << 20)
		r.Add(out)
		for i := 1; ; i++ {
			verdict, got, err := r.Next()
			if i < c.frames && verdict == Part {
				continue
			}
			want := Frame{Type: HeadersFrame, Stream: 3, EndStream: true, EndHeaders: true, Data: block}
			if i != c.frames || verdict != Complete || !reflect.DeepEqual(got, want) {
				t.Errorf("%+v: frame %d has verdict %d, %+v", c, i, verdict, err)
			}
			break
		}
	}
}
