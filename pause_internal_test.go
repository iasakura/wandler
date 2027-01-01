package wandler

import "time"

// The tests do not wait for a minute until Flush gives up. An init function runs before any goroutine
// of a server reads tickLength.
func init() {
	tickLength = 400 * time.Millisecond
}
