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
	if a, b := newToken(), newToken(); a == b || len(a) != 32 {
		t.Errorf("tokens %q, %q", a, b)
	}
}

func TestUnknown(t *testing.T) {
	for _, c := range []struct {
		arguments []string
		want      string
	}{
		{nil, ""},
		{[]string{"-listen=localhost:1", "--provider=localhost:2", "-dsn="}, ""},
		{[]string{"-listen=localhost:1", "-driver", "pgx"}, "-driver"},
		{[]string{"driver=pgx"}, "driver=pgx"},
		{[]string{"-dirver=pgx"}, "-dirver=pgx"},
		{[]string{"---driver=pgx"}, "---driver=pgx"},
		{[]string{""}, ""},
	} {
		got, found := unknown(c.arguments, []string{"listen", "provider", "driver", "dsn"})
		if got != c.want || found != (c.want != "" || len(c.arguments) == 1) {
			t.Errorf("unknown(%q) = %q, %v", c.arguments, got, found)
		}
	}
}
