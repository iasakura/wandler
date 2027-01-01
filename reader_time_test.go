//go:build unix

package wandler

import (
	"fmt"
	"strings"
	"syscall"
	"testing"
	"time"
)

// cpuTime returns the CPU time that the process has used. It does not grow while the process waits for
// a CPU that others use.
func cpuTime(t testing.TB) time.Duration {
	var usage syscall.Rusage
	if err := syscall.Getrusage(syscall.RUSAGE_SELF, &usage); err != nil {
		t.Fatal(err)
	}
	return time.Duration(usage.Utime.Nano() + usage.Stime.Nano())
}

// The time to read a request is proportional to its length, whether the length is that of its head, its
// body, a chunk extension or trailer fields, and whether it arrives at once or in many pieces. The
// other tests do not see every byte that is looked at again.
//
// The test compares a long request with so many short ones that they have the same length together. If
// the time grew with the square of the length, the long one would take factor times as long as all the
// short ones. Only CPU time counts, so it does not matter how busy the computer is. Caches and the
// garbage collector still make a difference: a factor of 5 was seen. Readers that were changed to look
// at bytes again, or to copy them again, reached a factor of about 60 or more.
func TestReaderTime(t *testing.T) {
	const factor, most = 128, 20
	config := Config{MaxHead: 1 << 20}.withDefaults()
	// The CPU time for reading stream so many times, or some time over the limit.
	read := func(stream string, piece int, times int, limit time.Duration) time.Duration {
		start := cpuTime(t)
		for range times {
			in := newReader(config)
			var verdict uint64
			for i, pieces := 0, 1; i < len(stream); i, pieces = i+piece, pieces+1 {
				in.add(stream[i:min(i+piece, len(stream))])
				verdict, _ = in.next()
				if pieces%1000 == 0 { // now and then, as cpuTime takes longer than next
					if took := cpuTime(t) - start; took > limit {
						return took
					}
				}
			}
			if verdict != complete {
				t.Fatalf("verdict %d", verdict)
			}
		}
		return cpuTime(t) - start
	}
	long := func(n int) string { return strings.Repeat("x", n) }
	for _, c := range []struct {
		name   string
		size   int // what the function gets for the short body
		piece  int
		stream func(n int) string
	}{
		{"a head, in pieces", 1 << 12, 100, func(n int) string {
			return "GET / HTTP/1.1\r\nHost: x\r\nX: " + long(n) + "\r\n\r\n"
		}},
		{"a body, in pieces", 1 << 13, 100, func(n int) string { return postRequest(0, long(n)) }},
		{"chunks of a byte, at once", 1 << 10, 1 << 30, func(n int) string { return chunkedRequest(n, 1) }},
		{"chunks of a byte, in pieces", 1 << 10, 100, func(n int) string { return chunkedRequest(n, 1) }},
		{"one chunk, in pieces", 1 << 13, 100, func(n int) string { return chunkedRequest(n, n) }},
		{"a chunk extension, in pieces", 1 << 12, 100, func(n int) string {
			return chunkedHead + "1;" + long(n) + "\r\nx\r\n0\r\n\r\n"
		}},
		{"a chunk with a long extension, in pieces", 1 << 12, 100, func(n int) string {
			return chunkedHead + fmt.Sprintf("%x;", n) + long(n) + "\r\n" + long(n) + "\r\n0\r\n\r\n"
		}},
		{"a trailer field, in pieces", 1 << 12, 100, func(n int) string {
			return chunkedHead + "0\r\nx: " + long(n) + "\r\n\r\n"
		}},
		{"trailer fields, in pieces", 1 << 10, 100, func(n int) string {
			return chunkedHead + "0\r\n" + strings.Repeat("x:\r\n", n) + "\r\n"
		}},
	} {
		var shorts, one time.Duration
		for range 2 { // again if it is too long: a virtual machine may count a pause as CPU time
			shorts = read(c.stream(c.size), c.piece, factor, time.Hour)
			one = read(c.stream(factor*c.size), c.piece, 1, most*shorts)
			if one <= most*shorts {
				break
			}
		}
		t.Logf("%s: %v for %d short requests, %v for a long one", c.name, shorts, factor, one)
		if one > most*shorts {
			t.Errorf("%s: a long request takes more than %d times as long as %d short ones", c.name, most, factor)
		}
	}
}
