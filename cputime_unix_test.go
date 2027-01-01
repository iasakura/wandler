//go:build unix

package wandler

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
