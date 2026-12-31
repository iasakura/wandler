package clock_test

import (
	"sync"
	"testing"
	"testing/synctest"
	"time"

	"github.com/iasakura/wandler/clock"
)

// Inside synctest.Test the time is that of the test, and passes only while every goroutine sleeps.
func TestNow(t *testing.T) {
	synctest.Test(t, func(t *testing.T) {
		time.Sleep(time.Minute)
		c := clock.New()
		if got := c.Now(); got != 0 {
			t.Errorf("a new clock says %v", got)
		}
		for i := range 3 {
			time.Sleep(time.Hour)
			if got, want := c.Now(), time.Duration(i+1)*time.Hour; got != want {
				t.Errorf("after %v the clock says %v", want, got)
			}
		}
	})
}

// With the real time, and many goroutines.
func TestNowNeverGoesBack(t *testing.T) {
	c := clock.New()
	var wg sync.WaitGroup
	for range 8 {
		wg.Go(func() {
			latest := time.Duration(0)
			for range 1000 {
				now := c.Now()
				if now < latest {
					t.Errorf("%v after %v", now, latest)
				}
				latest = now
			}
		})
	}
	wg.Wait()
}
