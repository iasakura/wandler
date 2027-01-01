package clock_test

import (
	"testing"
	"testing/synctest"
	"time"

	"github.com/iasakura/wandler/clock"
)

// Inside synctest.Test the date starts at the year 2000.
func TestUnix(t *testing.T) {
	synctest.Test(t, func(t *testing.T) {
		start := time.Date(2000, 1, 1, 0, 0, 0, 0, time.UTC)
		if got, want := clock.Unix(), uint64(start.Unix()); got != want {
			t.Errorf("Unix() = %d, want %d", got, want)
		}
		time.Sleep(1500 * time.Millisecond)
		if got, want := clock.Unix(), uint64(start.Unix()+1); got != want {
			t.Errorf("after a second Unix() = %d, want %d", got, want)
		}
	})
}
