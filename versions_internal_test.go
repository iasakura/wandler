package wandler

import "testing"

// versionOf is versionOf of Wandler/Http/Versions.lean. The cases are those of
// Wandler/Http/VersionsTests.lean.
func TestVersionOf(t *testing.T) {
	for _, test := range []struct {
		received string
		version  uint64
	}{
		{"", undecided},
		{clientPreface[:23], undecided},
		{clientPreface, http2},
		{clientPreface + "\x00\x00\x00\x04\x00\x00\x00\x00\x00", http2},
		{"G", http1},
		{"P", undecided},
		{"PO", http1},
		{"PRI * HTTP/1.1", http1},
		{clientPreface[:23] + "x", http1},
	} {
		if got := versionOf(test.received); got != test.version {
			t.Errorf("versionOf(%q) = %d, want %d", test.received, got, test.version)
		}
	}
}
