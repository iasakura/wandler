package wandler

import "testing"

func TestCut(t *testing.T) {
	for _, c := range []struct {
		s, before, after string
		found            bool
	}{
		{"", "", "", false},
		{"ab", "", "", false},
		{" ", "", "", true},
		{"a b", "a", "b", true},
		{"a b c", "a", "b c", true},
		{" ab", "", "ab", true},
		{"ab ", "ab", "", true},
	} {
		if before, after, found := Cut(c.s, ' '); before != c.before || after != c.after || found != c.found {
			t.Errorf("Cut(%q) = %q, %q, %v", c.s, before, after, found)
		}
	}
}
