package clock

import "time"

// longest is the most seconds that Sleep waits: a time.Duration has no room for many more.
const longest uint64 = 1 << 33

// Sleep returns after this many seconds, or after 1<<33 if there are more. It is for a goroutine that does something
// again and again, and for no request. In the model it may return at any time: what a program does must be right
// however long it waits.
func Sleep(seconds uint64) {
	if seconds > longest {
		seconds = longest
	}
	time.Sleep(time.Duration(seconds) * time.Second)
}
