package wandler

import "time"

// tickLength is how long pause takes.
var tickLength = 10 * time.Second

// pause returns after tickLength. It is not translated: in the model it may return at any time.
func pause() {
	time.Sleep(tickLength)
}
