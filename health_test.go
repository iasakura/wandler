package wandler_test

import (
	"sync"
	"testing"

	"github.com/iasakura/wandler"
)

// Serving returns true until Stop is called, and false from then on, whoever asks.
func TestHealth(t *testing.T) {
	h := wandler.NewHealth()
	if !h.Serving() {
		t.Error("a new Health does not serve")
	}
	var wg sync.WaitGroup
	for range 8 {
		wg.Go(func() {
			for h.Serving() {
			}
			if h.Serving() {
				t.Error("it serves again")
			}
		})
	}
	h.Stop()
	if h.Serving() {
		t.Error("it serves after Stop")
	}
	wg.Wait()
}
