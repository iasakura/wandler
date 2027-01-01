package hpack

import (
	"bufio"
	"encoding/hex"
	"fmt"
	"math/rand"
	"os"
	"os/exec"
	"slices"
	"strconv"
	"strings"
	"testing"
)

// maxList is the limit of the tests that are not about it.
const maxList = 65536

func unhex(t *testing.T, s string) string {
	b, err := hex.DecodeString(strings.ReplaceAll(s, " ", ""))
	if err != nil {
		t.Fatal(err)
	}
	return string(b)
}

// newestFirst is the dynamic table of d in the order of the RFC.
func newestFirst(d *Decoder) []Field {
	entries := slices.Clone(d.entries)
	slices.Reverse(entries)
	return entries
}

func TestRFCExamples(t *testing.T) {
	var d *Decoder
	for _, e := range rfcExamples {
		if e.first {
			d = NewDecoder()
			if e.maxSize != MaxTable {
				// The change of the size to 256 that the examples assume.
				if _, _, ok := d.Decode("\x3f\xe1\x01", maxList); !ok || d.maxSize != e.maxSize {
					t.Fatalf("%s: the maximum size is %d", e.section, d.maxSize)
				}
			}
		}
		fields, long, ok := d.Decode(unhex(t, e.block), maxList)
		if !ok || long || !slices.Equal(fields, e.fields) {
			t.Errorf("%s: %v, %t", e.section, fields, ok)
		}
		if !slices.Equal(newestFirst(d), e.table) || d.size != e.size {
			t.Errorf("%s: the table is %v, with the size %d", e.section, newestFirst(d), d.size)
		}
	}
}

// The same blocks as in Wandler/Http/Hpack/Tests.lean, where the sections of the RFC are given.
func TestRefused(t *testing.T) {
	for _, block := range []string{
		"be", "7e 0161", "80", "4003 6162", "ff80 80", "0001 6181 ff", "0001 6181 18",
		"0001 6184 ffff ffff", "3fe2 1f", "8220",
		// A length of 2^64, which is 0 in a uint64, and one of 2^63 + 127.
		"007f 81ff ffff ffff ffff ff01", "007f 8080 8080 8080 8080 8001",
	} {
		if fields, _, ok := NewDecoder().Decode(unhex(t, block), maxList); ok {
			t.Errorf("%s: %v", block, fields)
		}
	}
}

func TestAccepted(t *testing.T) {
	for _, c := range []struct {
		block  string
		fields []Field
	}{
		{"", nil},
		{"3fe1 1f", nil},
		{"203f e11f 82", []Field{{":method", "GET"}}},
		{"0001 6183 03cf 7f", []Field{{"a", "088"}}},
		// The index 15 with octets that add zero.
		{"0f80 8080 8080 8080 8080 8080 8000 0161", []Field{{"accept-charset", "a"}}},
	} {
		fields, long, ok := NewDecoder().Decode(unhex(t, c.block), maxList)
		if !ok || long || !slices.Equal(fields, c.fields) {
			t.Errorf("%s: %v, %t", c.block, fields, ok)
		}
	}
}

// The name of a new entry may be that of an entry that has to go (4.4).
func TestEvictedName(t *testing.T) {
	d := NewDecoder()
	name := strings.Repeat("n", 2000)
	fields, _, ok := d.Decode("\x40"+literal(name)+literal("1")+
		"\x7e"+literal(strings.Repeat("v", 2000)), maxList)
	if !ok || len(fields) != 2 || fields[1].Name != name {
		t.Fatal("the name is lost")
	}
	if len(d.entries) != 1 || d.entries[0] != fields[1] || d.size != 4032 {
		t.Errorf("%d entries, with the size %d", len(d.entries), d.size)
	}
}

// literal is a string literal without Huffman code.
func literal(s string) string { return string(appendString(nil, s)) }

func TestEncode(t *testing.T) {
	rng := rand.New(rand.NewSource(1))
	d := NewDecoder()
	for range 2000 {
		var fields []Field
		for range rng.Intn(5) {
			fields = append(fields, Field{randomString(rng), strings.Repeat("v", rng.Intn(600))})
		}
		got, _, ok := d.Decode(Encode(fields), maxList)
		if !ok || !slices.Equal(got, fields) || len(d.entries) != 0 || d.maxSize != 0 {
			t.Fatalf("%v is read back as %v, %t", fields, got, ok)
		}
	}
}

func randomString(rng *rand.Rand) string {
	const common = "abcdefghijklmnopqrstuvwxyz-:/.0123456789 =;%"
	b := make([]byte, rng.Intn(20))
	for i := range b {
		b[i] = common[rng.Intn(len(common))]
		if rng.Intn(30) == 0 {
			b[i] = byte(rng.Intn(256))
		}
	}
	return string(b)
}

// huffmanCodes is the code of each octet, from the tree.
var huffmanCodes = func() (codes [256]string) {
	var walk func(node int, way string)
	walk = func(node int, way string) {
		for bit, digit := range []string{"0", "1"} {
			kind, value := huffmanTree[4*node+2*bit], huffmanTree[4*node+2*bit+1]
			switch kind {
			case huffmanNode:
				walk(int(value), way+digit)
			case huffmanOctet:
				codes[value] = way + digit
			}
		}
	}
	walk(0, "")
	return codes
}()

func huffman(s string) string {
	var bits []byte
	for i := range len(s) {
		bits = append(bits, huffmanCodes[s[i]]...)
	}
	for len(bits)%8 != 0 {
		bits = append(bits, '1')
	}
	out := make([]byte, len(bits)/8)
	for i, bit := range bits {
		out[i/8] = out[i/8]<<1 | (bit - '0')
	}
	return string(out)
}

func randomInteger(rng *rand.Rand, mask int, pattern int, n int) string {
	if n < mask {
		return string([]byte{byte(pattern + n)})
	}
	out := []byte{byte(pattern + mask)}
	n -= mask
	for n >= 128 {
		out = append(out, byte(n%128+128))
		n /= 128
	}
	if rng.Intn(4) == 0 {
		out = append(out, byte(n+128))
		for range rng.Intn(12) {
			out = append(out, 128)
		}
		n = 0
	}
	return string(append(out, byte(n)))
}

func randomLiteral(rng *rand.Rand) string {
	s := randomString(rng)
	if rng.Intn(40) == 0 {
		s = strings.Repeat(s, 200)
	}
	if rng.Intn(2) == 0 {
		return randomInteger(rng, 127, 0, len(s)) + s
	}
	s = huffman(s)
	return randomInteger(rng, 127, 128, len(s)) + s
}

// randomBlock is a block made of right pieces, for a table with some entries, then sometimes damaged a
// little.
func randomBlock(rng *rand.Rand, entries int) string {
	var b strings.Builder
	for rng.Intn(6) == 0 {
		b.WriteString(randomInteger(rng, 31, 32, rng.Intn([]int{300, 1000, 4097, 4200}[rng.Intn(4)])))
		entries = 0
	}
	index := func() int {
		if entries > 0 && rng.Intn(2) == 0 {
			return 62 + rng.Intn(entries)
		}
		return 1 + rng.Intn(61) + rng.Intn(100)/99
	}
	for range rng.Intn(6) {
		form := rng.Intn(4)
		if form == 0 {
			b.WriteString(randomInteger(rng, 127, 128, index()))
			continue
		}
		mask, pattern := []int{0, 63, 15, 15}[form], []int{0, 64, 0, 16}[form]
		if rng.Intn(2) == 0 {
			b.WriteString(randomInteger(rng, mask, pattern, index()))
		} else {
			b.WriteString(string([]byte{byte(pattern)}) + randomLiteral(rng))
		}
		b.WriteString(randomLiteral(rng))
	}
	s := []byte(b.String())
	if len(s) > 0 {
		switch rng.Intn(60) {
		case 0:
			s = s[:rng.Intn(len(s))]
		case 1:
			s[rng.Intn(len(s))] = byte(rng.Intn(256))
		case 2:
			i := rng.Intn(len(s))
			s = append(s[:i], s[i+1:]...)
		}
	}
	return string(s)
}

// appendFields writes fields as the model does.
func appendFields(out []byte, fields []Field) []byte {
	for i, f := range fields {
		if i > 0 {
			out = append(out, ',')
		}
		out = append(hex.AppendEncode(out, []byte(f.Name)), ':')
		out = hex.AppendEncode(out, []byte(f.Value))
	}
	return out
}

// TestAgreesWithModel compares the decoder with the Lean one (lake build model), on the blocks of many
// connections.
func TestAgreesWithModel(t *testing.T) {
	path := os.Getenv("WANDLER_MODEL")
	if path == "" {
		t.Skip("set WANDLER_MODEL to .lake/build/bin/model to compare with the Lean definitions")
	}
	rng := rand.New(rand.NewSource(1))
	var queries, answers []string
	refused, evicted, large, longer := 0, 0, 0, 0
	for range 5000 {
		d := NewDecoder()
		limit := uint64([]int{100, 1000, 65536}[rng.Intn(3)])
		query, answer := fmt.Appendf(nil, "hpack %d", limit), []byte{}
		for range 1 + rng.Intn(12) {
			block := randomBlock(rng, len(d.entries))
			query = hex.AppendEncode(append(query, ' '), []byte(block))
			before := len(d.entries)
			fields, long, ok := d.Decode(block, limit)
			if !ok {
				answer = append(answer, "bad "...)
				refused++
				break
			}
			if len(d.entries) < before {
				evicted++
			}
			if len(d.entries) > 5 {
				large++
			}
			if long {
				longer++
				answer = append(answer, "long"...)
			}
			answer = append(appendFields(answer, fields), ';')
			answer = append(appendFields(answer, newestFirst(d)), ';')
			answer = append(strconv.AppendUint(answer, d.maxSize, 10), ' ')
		}
		queries, answers = append(queries, string(query)), append(answers, strings.TrimSpace(string(answer)))
	}
	t.Logf("%d connections end with a block that is refused; %d blocks evict entries; %d leave more than 5; "+
		"the fields of %d are too large", refused, evicted, large, longer)
	if refused < len(queries)/20 || refused > len(queries)*3/4 || evicted < 500 || large < 500 || longer < 500 {
		t.Error("the comparison says little")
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

func BenchmarkDecode(b *testing.B) {
	var blocks []string
	for _, e := range rfcExamples {
		if strings.HasPrefix(e.section, "C.4") {
			s, _ := hex.DecodeString(e.block)
			blocks = append(blocks, string(s))
		}
	}
	for b.Loop() {
		d := NewDecoder()
		for _, block := range blocks {
			if _, _, ok := d.Decode(block, maxList); !ok {
				b.Fatal("refused")
			}
		}
	}
}
