// Command expiry serves a document on localhost:8080 for an hour:
//
//	curl -i localhost:8080
//
// No request makes the document expire: the server does it by itself, on another goroutine.
// Wandler/Examples/ExpiryServer.lean has theorems about every run of this program.
package main

import (
	"log"
	"sync"
	"time"

	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/tcp"
)

// A document is shown to everybody until it expires. It is a wandler.Handler.
type document struct {
	content string
	mu      *sync.Mutex // protects expired
	expired bool
}

// ServeHTTP answers any request with the document, or with 410 if it has expired.
func (d *document) ServeHTTP(w *wandler.ResponseWriter, r *wandler.Request) {
	d.mu.Lock()
	expired := d.expired
	d.mu.Unlock()
	if expired {
		w.WriteHeader(410)
		w.Write("Gone\n")
		return
	}
	w.Write(d.content)
}

// expire makes the document expire.
func (d *document) expire() {
	d.mu.Lock()
	d.expired = true
	d.mu.Unlock()
}

func main() {
	l, ok := tcp.Listen("localhost:8080")
	if !ok {
		fail("cannot listen on localhost:8080")
		return
	}
	d := &document{content: "The plan is secret.\n", mu: new(sync.Mutex)}
	go func() {
		waitAnHour()
		d.expire()
	}()
	wandler.Serve(l, d, wandler.Config{})
}

// The rest is trusted: its model is in Wandler/TrustedCode.

// waitAnHour returns after an hour. In the model it may return at any time.
func waitAnHour() {
	time.Sleep(time.Hour)
}

// fail ends the program with a message.
func fail(message string) {
	log.Fatal(message)
}
