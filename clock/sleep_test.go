package clock_test

import (
	"math"
	"testing"
	"testing/synctest"
	"time"

	"github.com/iasakura/wandler/clock"
)

// Inside synctest.Test the time is that of the test, and passes only while every goroutine sleeps.
func TestSleep(t *testing.T) {
	synctest.Test(t, func(t *testing.T) {
		for _, seconds := range []uint64{0, 1, 90, 86400} {
			start := time.Now()
			clock.Sleep(seconds)
			if got, want := time.Since(start), time.Duration(seconds)*time.Second; got != want {
				t.Errorf("Sleep(%d) took %v", seconds, got)
			}
		}
	})
}

// A number that is too large does not become a short time.
func TestSleepLong(t *testing.T) {
	woke := make(chan bool)
	go func() {
		clock.Sleep(math.MaxUint64)
		close(woke)
	}()
	select {
	case <-woke:
		t.Error("Sleep returned")
	case <-time.After(50 * time.Millisecond):
	}
}
