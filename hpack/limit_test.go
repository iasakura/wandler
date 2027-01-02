package hpack

import (
	"math/rand"
	"runtime"
	"slices"
	"strings"
	"testing"
	"time"
	"unsafe"
)

// largeEntry makes an entry of the table that is as large as it may be. "\xbe" stands for it.
var largeEntry = "\x40" + literal("x") + literal(strings.Repeat("y", 4063))

// TestMaxList decodes blocks whose fields are as large as the limit, and larger.
func TestMaxList(t *testing.T) {
	value := func(n int) string { return "\x00" + literal("x") + literal(strings.Repeat("y", n)) }
	for _, c := range []struct {
		name, block string
		limit       uint64
		fields      int // or -1 if they are larger than the limit
	}{
		// One octet for an entry of the table stands for 4096 octets.
		{"16 entries", largeEntry + strings.Repeat("\xbe", 15), 65536, 16},
		{"17 entries", largeEntry + strings.Repeat("\xbe", 16), 65536, -1},
		{"a field of the limit", value(65536 - 33), 65536, 1},
		{"a field over the limit", value(65536 - 32), 65536, -1},
		{"a small field after a large one", value(65536-32) + "\x82", 65536, -1},
		{"no fields, and no limit", "", 0, 0},
		{"a field without octets", "\x00\x00\x00", 32, 1},
		{"a field without octets that is too large", "\x00\x00\x00", 31, -1},
		{"a name over the limit", "\x00" + literal("abc") + literal(""), 2, -1},
		{"a value over the rest", "\x00" + literal("ab") + literal("cd"), 3, -1},
		{"the largest limit", largeEntry + strings.Repeat("\xbe", 999), 1<<64 - 1, 1000},
	} {
		fields, long, ok := NewDecoder().Decode(c.block, c.limit)
		if !ok || long != (c.fields < 0) || len(fields) != max(c.fields, 0) {
			t.Errorf("%s: %d fields, %t, %t", c.name, len(fields), long, ok)
		}
	}
}

// TestGoesOn checks that a block whose fields are too large leaves the same table as with no limit, and
// that it is refused only if it says nothing.
func TestGoesOn(t *testing.T) {
	rng := rand.New(rand.NewSource(4))
	longs := 0
	for range 2000 {
		limited, free := NewDecoder(), NewDecoder()
		for range 10 {
			block, limit := randomBlock(rng, len(free.entries)), uint64(rng.Intn(400))
			got, long, ok := limited.Decode(block, limit)
			want, never, wantOk := free.Decode(block, 1<<64-1)
			if ok != wantOk || never {
				t.Fatalf("%x: %t, %t, and with no limit %t", block, ok, never, wantOk)
			}
			if !ok {
				break
			}
			size := uint64(0)
			for _, field := range want {
				size += entrySize(field)
			}
			if long {
				longs++
				want = nil
			}
			if long != (size > limit) || !slices.Equal(got, want) {
				t.Fatalf("%x: %v, %t; the size is %d of %d", block, got, long, size, limit)
			}
			if !slices.Equal(limited.entries, free.entries) || limited.size != free.size ||
				limited.maxSize != free.maxSize {
				t.Fatalf("%x leaves another table", block)
			}
		}
	}
	if longs < 500 {
		t.Errorf("only %d blocks are too long", longs)
	}
}

// bombs are blocks that stand for much more than their length, or that change the table often. n is
// about how long they are.
var bombs = []struct {
	name  string
	block func(n int) string
}{
	{"one octet for a large field", func(n int) string { return largeEntry + strings.Repeat("\xbe", n) }},
	{"new entries with the large name of another", func(n int) string {
		return "\x40" + literal(strings.Repeat("x", 4064)) + literal("") + strings.Repeat("\x7e\x00", n/2)
	}},
	{"fields with a large name", func(n int) string {
		return "\x40" + literal(strings.Repeat("x", 4064)) + literal("") + strings.Repeat("\x0f\x2f\x00", n/3)
	}},
	{"new entries without octets", func(n int) string { return strings.Repeat("\x40\x00\x00", n/3) }},
	{"128 small entries, and a large one", func(n int) string {
		const small = 128
		part := strings.Repeat("\x40\x00\x00", small) + largeEntry
		return strings.Repeat(part, n/len(part)+1)
	}},
	{"entries that do not fit", func(n int) string { return "\x20" + strings.Repeat("\x41\x00", n/2) }},
	{"changes of the table's size", func(n int) string { return strings.Repeat("\x20\x3f\xe1\x1f", n/4) }},
	{"Huffman code", func(n int) string {
		s := huffman(strings.Repeat("0", n*8/5))
		return "\x00\x00" + randomInteger(rand.New(rand.NewSource(1)), 127, 128, len(s)) + s
	}},
	{"fields without octets", func(n int) string { return strings.Repeat("\x00\x00\x00", n/3) }},
	{"fields of the static table", func(n int) string { return strings.Repeat("\x82", n) }},
	{"an integer with octets that add zero", func(n int) string {
		return "\x0f" + strings.Repeat("\x80", n) + "\x00\x00"
	}},
}

// TestDecodeTime checks that the time is proportional to the length of the block. With 64 times the
// length, a time that is quadratic is 4096 times as long.
func TestDecodeTime(t *testing.T) {
	const factor = 64
	for _, c := range bombs {
		// The best of five, or the first that takes at most enough: other programs can make each of them longer.
		best := func(block string, enough time.Duration) time.Duration {
			least := time.Hour
			for range 5 {
				start := time.Now()
				if _, _, ok := NewDecoder().Decode(block, maxList); !ok {
					t.Fatalf("%s: refused", c.name)
				}
				if least = min(least, time.Since(start)); least <= enough {
					break
				}
			}
			return least
		}
		const size = 1 << 13
		short := best(c.block(size), 0)
		limit := 10 * factor * short
		took := best(c.block(factor*size), limit)
		t.Logf("%s: %v, and %v for %d times the length", c.name, short, took, factor)
		if took > limit {
			t.Errorf("%s: more than %v", c.name, limit)
		}
	}
}

// TestDecodeMemory checks that the decoder allocates in proportion to the length of the block, and not
// to what the block stands for. An entry or a field needs 32 octets in a slice, and some times more as
// the slice grows, and two octets or one can make it.
func TestDecodeMemory(t *testing.T) {
	const size = 1 << 18
	for _, c := range bombs {
		block := c.block(size)
		for _, limit := range []struct {
			maxList, most uint64
		}{{maxList, 40*size + 8*maxList}, {1<<64 - 1, 250 * size}} {
			var before, after runtime.MemStats
			runtime.ReadMemStats(&before)
			NewDecoder().Decode(block, limit.maxList)
			runtime.ReadMemStats(&after)
			allocated := after.TotalAlloc - before.TotalAlloc
			t.Logf("%s, limit %d: %.1f octets for each of the block", c.name, limit.maxList,
				float64(allocated)/float64(len(block)))
			if allocated > limit.most {
				t.Errorf("%s, limit %d: %d octets for a block of %d", c.name, limit.maxList, allocated,
					len(block))
			}
		}
	}
}

// TestCopiesEntries checks that no entry of the table is a part of the block, because a small entry
// would keep all of the block in memory.
func TestCopiesEntries(t *testing.T) {
	d := NewDecoder()
	block := "\x40" + literal("name") + literal("value") + "\x7e" + literal("another")
	if _, _, ok := d.Decode(block, maxList); !ok || len(d.entries) != 2 {
		t.Fatalf("%d entries, %t", len(d.entries), ok)
	}
	start := uintptr(unsafe.Pointer(unsafe.StringData(block)))
	for _, entry := range d.entries {
		for _, s := range []string{entry.Name, entry.Value} {
			if at := uintptr(unsafe.Pointer(unsafe.StringData(s))); start <= at && at < start+uintptr(len(block)) {
				t.Errorf("%q is a part of the block", s)
			}
		}
	}
}
