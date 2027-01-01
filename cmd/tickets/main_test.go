package main

import (
	"fmt"
	"testing"
)

func TestHex(t *testing.T) {
	for _, n := range []uint64{0, 1, 0xf, 0x10, 0x0123456789abcdef, 1<<64 - 1, random()} {
		if got, want := hex(n), fmt.Sprintf("%016x", n); got != want {
			t.Errorf("hex(%d) = %s, not %s", n, got, want)
		}
	}
	if a, b := newTicket(), newTicket(); a == b || len(a) != 32 {
		t.Errorf("tickets %q, %q", a, b)
	}
}
