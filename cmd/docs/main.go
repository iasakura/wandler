// Command docs serves the example application of examples/docs on localhost:8080. Alice may read
// the document "plan":
//
//	curl -i -d a-secret localhost:8080/login/alice
//	curl -b token=TOKEN localhost:8080/docs/plan
//
// It writes a line to standard error for each response, and counts them for Prometheus:
//
//	curl localhost:9464/metrics
//
// Ctrl-C or SIGTERM ends the program after the requests that have begun to arrive are answered.
//
// Wandler/Examples/DocsServer.lean has theorems about every run of this program.
package main

import (
	"crypto/rand"
	"encoding/binary"
	"log"
	"os"
	"os/signal"
	"syscall"

	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/examples/docs"
	"github.com/iasakura/wandler/observe"
	"github.com/iasakura/wandler/tcp"
)

func main() {
	l, ok := tcp.Listen("localhost:8080")
	if !ok {
		fail("cannot listen on localhost:8080")
		return
	}
	if !observe.Serve("localhost:9464") {
		fail("cannot listen on localhost:9464")
		return
	}
	passwords := map[string]string{"alice": "a-secret", "bob": "b-secret"}
	contents := map[string]string{"plan": "The plan is secret.\n"}
	readers := map[docs.Access]bool{{Doc: "plan", User: "alice"}: true}
	go func() {
		waitForSignal()
		tcp.CloseListener(l)
	}()
	wandler.Serve(l, docs.New(newToken, passwords, contents, readers), wandler.Config{Log: record})
}

// record hears of each response.
func record(e wandler.LogEntry) {
	observe.Count(e)
	observe.Print(e)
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
