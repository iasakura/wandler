// Package clock measures time for handlers, so that what they give out can expire.
//
// It is written on top of package time, and proved in Wandler/Proof/Clock.lean: a Clock never goes
// back, whatever happens to the computer's date.
package clock

import (
	"sync"
	"time"
)

// A Clock measures the time since New made it. It stands still while the computer sleeps, if the
// operating system's monotonic clock does (Linux's does).
type Clock struct {
	start time.Time
	mu    *sync.Mutex   // protects last
	last  time.Duration // the latest time that Now returned
}

// New makes a clock.
func New() *Clock {
	return &Clock{start: time.Now(), mu: new(sync.Mutex)}
}

// Now returns the time since New made c. It is never less than what an earlier call returned.
//
// A handler that keeps times next to its data should call Now while it holds the lock of the data.
// Then the times are in the order of the changes.
func (c *Clock) Now() time.Duration {
	c.mu.Lock()
	// Since may go back when start has no reading of the monotonic clock: time.Now leaves it out if
	// the date is before 1885 or after 2157.
	passed := time.Since(c.start)
	if passed > c.last {
		c.last = passed
	}
	now := c.last
	c.mu.Unlock()
	return now
}
