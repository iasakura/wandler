// Command docssnap serves the example application of examples/docssnap on localhost:8080, with
// its data in a database with snapshot isolation.
//
// The database is in memory, and alice may read the document "plan":
//
//	curl -i -d a-secret localhost:8080/login/alice
//	curl -b token=TOKEN localhost:8080/docs/plan
//
// Ctrl-C or SIGTERM ends the program after the requests that have begun to arrive are answered.
//
// Wandler/Examples/DocsSnapServer.lean has theorems about every run of this program, whatever
// the database holds when it starts.
package main

import (
	"crypto/rand"
	"encoding/binary"
	"log"
	"os"
	"os/signal"
	"syscall"

	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/examples/docssnap"
	"github.com/iasakura/wandler/snapkv"
	"github.com/iasakura/wandler/snapkv/store"
	"github.com/iasakura/wandler/tcp"
)

func main() {
	connect()
	l, ok := tcp.Listen("localhost:8080")
	if !ok {
		fail("cannot listen on localhost:8080")
		return
	}
	go func() {
		waitForSignal()
		tcp.CloseListener(l)
	}()
	wandler.Serve(l, docssnap.New(newToken, halt), wandler.Config{})
}

// newToken returns 128 random bits in hexadecimal.
func newToken() string {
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

// waitForSignal returns when the program is asked to end. Asked again, the program ends at once.
func waitForSignal() {
	c := make(chan os.Signal, 1)
	signal.Notify(c, os.Interrupt, syscall.SIGTERM)
	<-c
	signal.Stop(c)
}

// fail ends the program with a message.
func fail(message string) {
	log.Fatal(message)
}

// halt ends the program. The server calls it when the database cannot say whether it committed
// a transaction: whoever starts the program again finds out from the database. In the model it
// never returns and does nothing.
func halt() {
	log.Fatal("the database did not say whether it committed: stopping")
}

// connect chooses the database of package snapkv. In the model it does nothing: the model has
// one database, which holds anything when the program starts.
func connect() {
	m := store.NewMemory()
	m.Set("passwords", "alice", "a-secret")
	m.Set("passwords", "bob", "b-secret")
	m.Set("contents", "plan", "The plan is secret.\n")
	m.Set("readers/plan", "alice", "")
	snapkv.Use(m)
}
