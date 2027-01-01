// Command first tells one of its visitors on localhost:8080 that they are the first:
//
//	curl -i localhost:8080
//
// It calls wandler.ServeAll, so each client chooses between HTTP/1.1 and HTTP/2.
// Wandler/Examples/FirstServer.lean has theorems about every run of this program.
package main

import (
	"log"
	"sync"

	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/tcp"
)

// A door knows whether somebody has come. It is a wandler.Handler.
type door struct {
	mu     *sync.Mutex // protects passed
	passed bool
}

// ServeHTTP tells the first request that it is the first, and any other that it is not.
func (d *door) ServeHTTP(w *wandler.ResponseWriter, r *wandler.Request) {
	d.mu.Lock()
	passed := d.passed
	d.passed = true
	d.mu.Unlock()
	if passed {
		w.Write("Somebody was here before you.\n")
		return
	}
	w.Write("You are the first.\n")
}

func main() {
	l, ok := tcp.Listen("localhost:8080")
	if !ok {
		fail("cannot listen on localhost:8080")
		return
	}
	wandler.ServeAll(l, &door{mu: new(sync.Mutex)}, wandler.Config{})
}

// The rest is trusted: its model is in Wandler/TrustedCode.

// fail ends the program with a message.
func fail(message string) {
	log.Fatal(message)
}
