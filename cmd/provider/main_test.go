package main

import (
	"strings"
	"testing"
	"time"
)

func TestDecide(t *testing.T) {
	var record strings.Builder
	p := &provider{delay: time.Second, record: &record, orders: map[[2]string]*order{}}
	for _, c := range []struct {
		line   string
		answer string
		delay  time.Duration
	}{
		{"charge north a 100\n", "paid\n", 0},
		{"charge north a 100\n", "paid\n", 0},
		{"charge south a 7\n", "paid\n", 0},
		{"charge north b 101\n", "declined\n", 0},
		{"charge north b 101\n", "declined\n", 0},
		{"charge north c 102\n", "", 0},
		{"charge north c 102\n", "paid\n", 0},
		{"charge north d 103\n", "", 0},
		{"charge north d 103\n", "paid\n", 0},
		{"charge north e 104\n", "paid\n", time.Second},
		{"charge north e 104\n", "paid\n", 0},
		{"charge north a 101\n", "error\n", 0},
		{"refund north a 100\n", "error\n", 0},
		{"\n", "error\n", 0},
	} {
		if answer, delay := p.decide(c.line); answer != c.answer || delay != c.delay {
			t.Errorf("%q: %q after %v, not %q after %v", c.line, answer, delay, c.answer, c.delay)
		}
	}
	var charged, mismatches []string
	for line := range strings.Lines(record.String()) {
		if order, ok := strings.CutPrefix(line, "charged "); ok {
			charged = append(charged, strings.TrimSpace(order))
		}
		if order, ok := strings.CutPrefix(line, "mismatch "); ok {
			mismatches = append(mismatches, strings.TrimSpace(order))
		}
	}
	if got, want := strings.Join(charged, ", "),
		"north a 100, south a 7, north c 102, north d 103, north e 104"; got != want {
		t.Errorf("charged %s, not %s", got, want)
	}
	if got, want := strings.Join(mismatches, ", "), "north a 101"; got != want {
		t.Errorf("mismatches %s, not %s", got, want)
	}
}
