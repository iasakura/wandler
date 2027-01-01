// Command tickets serves the example application of examples/tickets on localhost:8080. A ticket is
// good for one minute:
//
//	curl -i -X POST localhost:8080/ticket
//	curl -b ticket=TICKET localhost:8080/show
//
// Wandler/Examples/TicketsServer.lean has theorems about every run of this program.
package main

import (
	"crypto/rand"
	"encoding/binary"
	"log"
	"time"

	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/examples/tickets"
	"github.com/iasakura/wandler/tcp"
)

func main() {
	l, ok := tcp.Listen("localhost:8080")
	if !ok {
		fail("cannot listen on localhost:8080")
		return
	}
	wandler.Serve(l, tickets.New(newTicket, time.Minute), wandler.Config{})
}

// newTicket returns 128 random bits in hexadecimal.
func newTicket() string {
	return hex(random()) + hex(random())
}

func hex(n uint64) string {
	const digits = "0123456789abcdef"
	s := ""
	for i := uint64(0); i < 16; i++ {
		s = digits[n%16:n%16+1] + s
		n = n / 16
	}
	return s
}

// The rest is trusted: its model is in Wandler/TrustedCode.

// random returns a random number. In the model it is any number.
func random() uint64 {
	var b [8]byte
	rand.Read(b[:])
	return binary.LittleEndian.Uint64(b[:])
}

// fail ends the program with a message.
func fail(message string) {
	log.Fatal(message)
}
