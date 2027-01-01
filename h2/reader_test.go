package h2

import (
	"bufio"
	"encoding/hex"
	"fmt"
	"math/rand"
	"os"
	"os/exec"
	"reflect"
	"runtime"
	"strings"
	"testing"
	"time"
)

// header is the 9 octets before the payload of a frame.
func header(length int, kind, flags byte, stream uint32) string {
	return string([]byte{byte(length >> 16), byte(length >> 8), byte(length), kind, flags,
		byte(stream >> 24), byte(stream >> 16), byte(stream >> 8), byte(stream)})
}

// frame is a frame with any payload.
func frame(kind, flags byte, stream uint32, payload string) string {
	return header(len(payload), kind, flags, stream) + payload
}

// block is a field block in frames whose payloads have size octets, and the last one the rest.
func block(length, size int) string {
	var out strings.Builder
	kind := byte(HeadersFrame)
	for ; length > size; length -= size {
		out.WriteString(frame(kind, 0, 1, strings.Repeat("x", size)))
		kind = byte(ContinuationFrame)
	}
	out.WriteString(frame(kind, flagEndHeaders, 1, strings.Repeat("x", length)))
	return out.String()
}

// TestFieldBlocks reads field blocks in several frames, and what may not come between them (6.2).
func TestFieldBlocks(t *testing.T) {
	start := frame(1, flagEndStream, 1, "ab")
	for _, c := range []struct {
		name, octets string
		verdict      uint64
		want         Frame
		err          Error
	}{
		{"three frames", start + frame(9, 0, 1, "") + frame(9, flagEndHeaders, 1, "cd"), Complete,
			Frame{Type: HeadersFrame, Stream: 1, EndStream: true, EndHeaders: true, Data: "abcd"}, Error{}},
		{"CONTINUATION of another stream", start + frame(9, flagEndHeaders, 3, "cd"), Failed,
			Frame{}, Error{Code: ProtocolError}},
		{"another frame", start + frame(6, 0, 0, "12345678"), Failed, Frame{}, Error{Code: ProtocolError}},
		{"a frame of an unknown type", start + frame(0xff, 0, 0, ""), Failed,
			Frame{}, Error{Code: ProtocolError}},
		{"HEADERS again", start + frame(1, flagEndHeaders, 1, "cd"), Failed,
			Frame{}, Error{Code: ProtocolError}},
		// Elsewhere this is an error of stream 3.
		{"PRIORITY of no octets", start + frame(2, 0, 3, ""), Failed, Frame{}, Error{Code: ProtocolError}},
	} {
		r := NewReader(100)
		r.Add(c.octets)
		verdict, got, err := r.Next()
		for verdict == Part {
			verdict, got, err = r.Next()
		}
		if verdict != c.verdict || !reflect.DeepEqual(got, c.want) || err != c.err {
			t.Errorf("%s: verdict %d, %+v, %+v", c.name, verdict, got, err)
		}
	}
}

// TestLimits reads frames and field blocks that are as long as they may be, and one octet longer.
func TestLimits(t *testing.T) {
	const maxBlock = 50000
	calm := Error{Code: EnhanceYourCalm}
	max := int(MaxFrame)
	for _, c := range []struct {
		name, octets string
		verdict      uint64
		err          Error
	}{
		{"the longest frame", frame(0, 0, 1, strings.Repeat("x", max)), Complete, Error{}},
		{"the header of a longer one", header(max+1, 0, 0, 1), Failed, Error{Code: FrameSizeError}},
		{"the header of the longest in the format", header(1<<24-1, 0xff, 0, 0), Failed,
			Error{Code: FrameSizeError}},
		{"the longest block", block(maxBlock, max), Complete, Error{}},
		{"a longer one", block(maxBlock+1, max), Failed, calm},
		{"a longer one in small frames", block(maxBlock+1, 10), Failed, calm},
	} {
		r := NewReader(maxBlock)
		r.Add(c.octets)
		verdict, _, err := r.Next()
		for verdict == Part {
			verdict, _, err = r.Next()
		}
		if verdict != c.verdict || err != c.err {
			t.Errorf("%s: verdict %d, %+v", c.name, verdict, err)
		}
	}
	r := NewReader(10)
	r.Add(frame(1, flagEndHeaders, 1, strings.Repeat("x", 11)))
	if verdict, _, err := r.Next(); verdict != Failed || err != calm {
		t.Errorf("a long block in one frame: verdict %d, %+v", verdict, err)
	}
	// A limit that is never reached, as large as it can be.
	r = NewReader(1<<64 - 1)
	r.Add(block(1000, 10))
	for range 99 {
		r.Next()
	}
	if verdict, f, err := r.Next(); verdict != Complete || len(f.Data) != 1000 {
		t.Errorf("no limit: verdict %d, %d octets, %+v", verdict, len(f.Data), err)
	}
}

// randomOctets is a few frames as a client might send them, sometimes with an error.
func randomOctets(rng *rand.Rand) string {
	var out strings.Builder
	for range 1 + rng.Intn(6) {
		switch rng.Intn(9) {
		case 0, 1, 2:
			out.WriteString(Encode(randomFrame(rng)))
		case 3:
			out.WriteString(EncodeBlock(uint64(1+rng.Intn(9)), rng.Intn(2) == 0, randomText(rng, 60),
				uint64(1+rng.Intn(20))))
		case 4: // padding and a priority
			payload := randomText(rng, 20)
			padding := rng.Intn(4)
			payload = string([]byte{byte(padding)}) + payload + strings.Repeat("\x00", padding)
			out.WriteString(frame(byte(rng.Intn(2)), byte(rng.Intn(256))|flagPadded, uint32(rng.Intn(4)), payload))
		case 5: // any type, flags and payload
			out.WriteString(frame(byte(rng.Intn(12)), byte(rng.Intn(256)), uint32(rng.Intn(4)),
				randomText(rng, 20)))
		case 6: // a payload of a length that some type asks for
			s := make([]byte, []int{0, 4, 5, 6, 8, 12}[rng.Intn(6)])
			rng.Read(s)
			out.WriteString(frame(byte(rng.Intn(11)), byte(rng.Intn(2)), rng.Uint32()&3, string(s)))
		case 7:
			out.WriteString(frame(byte(HeadersFrame), flagEndHeaders, 1, randomText(rng, 120)))
		case 8:
			out.WriteString(frame(byte(PriorityFrame), 0, uint32(1+rng.Intn(4)), "\x00\x00\x00\x01\x10"))
		}
	}
	s := []byte(out.String())
	if len(s) > 0 && rng.Intn(10) == 0 {
		s[rng.Intn(len(s))] = byte(rng.Intn(256))
	}
	if len(s) > 0 && rng.Intn(10) == 0 {
		s = s[:rng.Intn(len(s))]
	}
	return string(s)
}

// show writes a frame as the model does.
func show(f Frame) string {
	data := hex.EncodeToString([]byte(f.Data))
	switch f.Type {
	case DataFrame:
		return fmt.Sprintf("data:%d:%t:%s:%d", f.Stream, f.EndStream, data, uint64(len(f.Data))+f.Padding)
	case HeadersFrame:
		return fmt.Sprintf("headers:%d:%t:%t:%s", f.Stream, f.EndStream, f.EndHeaders, data)
	case PriorityFrame:
		return fmt.Sprintf("priority:%d", f.Stream)
	case ResetFrame:
		return fmt.Sprintf("reset:%d:%d", f.Stream, f.Code)
	case SettingsFrame:
		if f.Ack {
			return "ack"
		}
		var settings []string
		for _, s := range f.Settings {
			settings = append(settings, fmt.Sprintf("%d=%d", s.ID, s.Value))
		}
		return "settings:" + strings.Join(settings, ",")
	case PushPromiseFrame:
		return fmt.Sprintf("push:%d:%t:%s", f.Stream, f.EndHeaders, data)
	case PingFrame:
		return fmt.Sprintf("ping:%t:%s", f.Ack, data)
	case GoawayFrame:
		return fmt.Sprintf("goaway:%d:%d:%s", f.Last, f.Code, data)
	case WindowUpdateFrame:
		return fmt.Sprintf("window:%d:%d", f.Stream, f.Increment)
	case ContinuationFrame:
		return fmt.Sprintf("continuation:%d:%t:%s", f.Stream, f.EndHeaders, data)
	}
	return fmt.Sprintf("unknown:%d:%d:%s", f.Type, f.Stream, data)
}

// readAll reads what it can, and writes a word for each call of Next as the model does.
func readAll(r *Reader) (words []string, ended bool) {
	for {
		verdict, f, err := r.Next()
		switch {
		case verdict == NeedMore:
			return words, false
		case verdict == Part:
			words = append(words, "part")
		case verdict == Complete:
			words = append(words, show(f))
		case err.Stream != 0:
			words = append(words, fmt.Sprintf("stream:%d:%d", err.Stream, err.Code))
		default:
			return append(words, fmt.Sprintf("connection:%d", err.Code)), true
		}
	}
}

// TestPieces checks that it does not matter how the octets are cut into pieces.
func TestPieces(t *testing.T) {
	rng := rand.New(rand.NewSource(2))
	for range 5000 {
		octets := randomOctets(rng)
		whole := NewReader(40)
		whole.Add(octets)
		want, _ := readAll(whole)
		most := 1 + rng.Intn(20)
		r := NewReader(40)
		var got []string
		for rest := octets; rest != ""; {
			n := min(1+rng.Intn(most), len(rest))
			r.Add(rest[:n])
			rest = rest[n:]
			words, ended := readAll(r)
			got = append(got, words...)
			if ended {
				break
			}
		}
		if !reflect.DeepEqual(got, want) {
			t.Fatalf("%x\n in pieces: %v\n at once:   %v", octets, got, want)
		}
	}
}

// TestAgreesWithModel compares the reader with the Lean one (lake build model).
func TestAgreesWithModel(t *testing.T) {
	path := os.Getenv("WANDLER_MODEL")
	if path == "" {
		t.Skip("set WANDLER_MODEL to .lake/build/bin/model to compare with the Lean definitions")
	}
	rng := rand.New(rand.NewSource(3))
	var queries, answers []string
	kinds := map[string]int{}
	for range 20000 {
		octets, maxBlock := randomOctets(rng), rng.Intn(80)
		r := NewReader(uint64(maxBlock))
		r.Add(octets)
		words, ended := readAll(r)
		if !ended {
			words = append(words, "more")
		}
		for _, word := range words {
			kind, code, _ := strings.Cut(word, ":")
			if kind == "connection" {
				kind += ":" + code
			}
			kinds[kind]++
		}
		queries = append(queries, fmt.Sprintf("frames %d %x", maxBlock, octets))
		answers = append(answers, strings.Join(words, " "))
	}
	t.Logf("steps: %v", kinds)
	for _, kind := range []string{"data", "headers", "priority", "reset", "settings", "ack", "push", "ping",
		"goaway", "window", "unknown", "part", "more", "stream", "connection:1", "connection:6",
		"connection:11"} {
		if kinds[kind] < 100 {
			t.Errorf("the comparison says little: %d steps of %q", kinds[kind], kind)
		}
	}
	cmd := exec.Command(path)
	cmd.Stdin = strings.NewReader(strings.Join(queries, "\n") + "\n")
	out, err := cmd.Output()
	if err != nil {
		t.Fatal(err)
	}
	lines := bufio.NewScanner(strings.NewReader(string(out)))
	lines.Buffer(nil, 1<<24)
	for i := range queries {
		if !lines.Scan() {
			t.Fatalf("%d answers to %d queries", i, len(queries))
		}
		if lines.Text() != answers[i] {
			t.Fatalf("%s\n   Go: %s\n Lean: %s", queries[i], answers[i], lines.Text())
		}
	}
}

// inputs are long inputs whose parts might cost more than their length. Each is for a field block of
// any length.
var inputs = []struct {
	name   string
	size   int // what octets gets for the short input
	piece  int
	octets func(n int) string
}{
	{"long frames, at once", 1 << 18, 1 << 30, func(n int) string {
		return strings.Repeat(frame(0, 0, 1, strings.Repeat("x", 1<<14)), n>>14)
	}},
	{"long frames, in pieces of an octet", 1 << 14, 1, func(n int) string {
		return strings.Repeat(frame(0, 0, 1, strings.Repeat("x", 1<<14)), n>>14)
	}},
	{"long frames, in pieces", 1 << 16, 1460, func(n int) string {
		return strings.Repeat(frame(0, 0, 1, strings.Repeat("x", 1<<14)), n>>14)
	}},
	{"empty frames, at once", 1 << 10, 1 << 30, func(n int) string {
		return strings.Repeat(frame(0, 0, 1, ""), n)
	}},
	{"empty frames, in pieces", 1 << 10, 100, func(n int) string {
		return strings.Repeat(frame(0, 0, 1, ""), n)
	}},
	{"a field block in frames of an octet", 1 << 10, 1 << 30, func(n int) string { return block(n, 1) }},
	{"a field block in frames of an octet, in pieces", 1 << 10, 100, func(n int) string {
		return block(n, 1)
	}},
	{"a field block in long frames, in pieces", 1 << 16, 1460, func(n int) string {
		return block(n, 1<<14)
	}},
	{"settings", 1 << 10, 100, func(n int) string {
		return strings.Repeat(frame(4, 0, 0, strings.Repeat("\x00\x03\x00\x00\x00\x64", 64)), n>>6)
	}},
}

// feed gives octets in pieces to a new reader, and reads after each piece. It stops early after limit.
func feed(t *testing.T, octets string, piece int, limit time.Duration) time.Duration {
	start := time.Now()
	r := NewReader(1 << 40)
	for i := 0; i < len(octets); i += piece {
		r.Add(octets[i:min(i+piece, len(octets))])
		for {
			verdict, _, err := r.Next()
			if verdict == NeedMore {
				break
			}
			if verdict == Failed {
				t.Fatalf("%+v", err)
			}
		}
		if i%1024 < piece {
			if took := time.Since(start); took > limit {
				return took
			}
		}
	}
	if len(r.buf) != 0 {
		t.Fatalf("%d octets are left", len(r.buf))
	}
	return time.Since(start)
}

// TestReaderTime checks that the time is proportional to the length, however the octets arrive. With
// 64 times the length, a time that is quadratic is 4096 times as long.
func TestReaderTime(t *testing.T) {
	const factor = 64
	for _, c := range inputs {
		best := func(octets string, limit time.Duration) time.Duration {
			least := time.Hour
			for range 5 {
				if least = min(least, feed(t, octets, c.piece, limit)); least > limit {
					break
				}
			}
			return least
		}
		short := best(c.octets(c.size), time.Hour)
		limit := 10 * factor * short
		took := best(c.octets(factor*c.size), limit)
		t.Logf("%s: %v, and %v for %d times the length", c.name, short, took, factor)
		if took > limit {
			t.Errorf("%s: more than %v", c.name, limit)
		}
	}
}

// TestReaderMemory checks that what the reader allocates is proportional to the length, and that what
// it keeps is not more than what it must.
func TestReaderMemory(t *testing.T) {
	for _, c := range inputs {
		octets := c.octets(16 * c.size)
		var before, after runtime.MemStats
		runtime.ReadMemStats(&before)
		feed(t, octets, c.piece, time.Hour)
		runtime.ReadMemStats(&after)
		allocated := float64(after.TotalAlloc-before.TotalAlloc) / float64(len(octets))
		t.Logf("%s: %.1f octets for each that arrives", c.name, allocated)
		if allocated > 20 {
			t.Errorf("%s: it allocates %.1f octets for each that arrives", c.name, allocated)
		}
	}
	r := NewReader(1 << 16)
	r.Add(strings.Repeat(frame(0, 0, 1, strings.Repeat("x", 1<<14)), 64))
	for verdict := Complete; verdict == Complete; {
		verdict, _, _ = r.Next()
	}
	if cap(r.buf) != 0 {
		t.Errorf("a reader that has read everything keeps %d octets", cap(r.buf))
	}
}
