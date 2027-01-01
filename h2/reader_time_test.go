//go:build unix

package h2

import (
	"syscall"
	"testing"
	"time"
)

// cpuTime returns the CPU time that the process has used. It does not grow while the process waits for
// a CPU that others use.
func cpuTime(t *testing.T) time.Duration {
	var usage syscall.Rusage
	if err := syscall.Getrusage(syscall.RUSAGE_SELF, &usage); err != nil {
		t.Fatal(err)
	}
	return time.Duration(usage.Utime.Nano() + usage.Stime.Nano())
}

// TestReaderTime checks that the time is proportional to the length, however the octets arrive. It
// compares a long input with so many short ones that they have the same length together. If the time
// grew with the square of the length, the long one would take factor times as long as all the short
// ones. Only CPU time counts, so it does not matter how busy the computer is.
func TestReaderTime(t *testing.T) {
	const factor, most = 128, 20
	// The CPU time for reading octets so many times, or some time over the limit.
	read := func(octets string, piece int, times int, limit time.Duration) time.Duration {
		start := cpuTime(t)
		for range times {
			feed(t, octets, piece, func() bool { return cpuTime(t)-start > limit })
		}
		return cpuTime(t) - start
	}
	for _, c := range inputs {
		var shorts, one time.Duration
		for range 3 { // again if it is too long: a virtual machine may count a pause as CPU time
			shorts = read(c.octets(c.size), c.piece, factor, time.Hour)
			one = read(c.octets(factor*c.size), c.piece, 1, most*shorts)
			if one <= most*shorts {
				break
			}
		}
		t.Logf("%s: %v for %d short inputs, %v for a long one", c.name, shorts, factor, one)
		if one > most*shorts {
			t.Errorf("%s: a long input takes more than %d times as long as %d short ones", c.name, most, factor)
		}
	}
}
