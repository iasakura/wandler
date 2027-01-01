//go:build !unix

package wandler

import (
	"testing"
	"time"
)

func cpuTime(t *testing.T) time.Duration {
	t.Skip("this test needs the CPU time")
	return 0
}
