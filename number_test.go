package wandler

import (
	"math"
	"testing"
)

func TestParseUint(t *testing.T) {
	const most = math.MaxUint64
	for _, c := range []struct {
		s     string
		limit uint64
		n     uint64
		ok    bool
	}{
		{"0", 0, 0, true},
		{"007", 7, 7, true},
		{"1767312000", most, 1767312000, true},
		{"18446744073709551615", most, most, true},
		{"18446744073709551616", most, 0, false},
		{"99999999999999999999999", most, 0, false},
		{"101", 100, 0, false},
		{"", most, 0, false},
		{"-1", most, 0, false},
		{"+1", most, 0, false},
		{" 1", most, 0, false},
		{"1 ", most, 0, false},
		{"1_000", most, 0, false},
		{"0x10", most, 0, false},
	} {
		if n, ok := ParseUint(c.s, c.limit); n != c.n || ok != c.ok {
			t.Errorf("ParseUint(%q, %d) = %d, %v, want %d, %v", c.s, c.limit, n, ok, c.n, c.ok)
		}
	}
	for _, n := range []uint64{0, 9, 10, 1767312000, most} {
		if got, ok := ParseUint(FormatUint(n), most); got != n || !ok {
			t.Errorf("FormatUint(%d) = %q is read as %d, %v", n, FormatUint(n), got, ok)
		}
	}
}
