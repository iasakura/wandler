// Command herald says hello on localhost:8080. When it starts, it also tells the server at
// localhost:8081 that it is up: it connects, sends the line "up", and closes. No request asks for
// this: it is a job of the server, which runs beside the requests.
//
//	curl localhost:8080
//
// Wandler/Examples/HeraldServer.lean has theorems about every run of this program.
package main

import (
	"log"

	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/tcp"
)

// A herald answers every request with its greeting. It is a wandler.Handler.
type herald struct {
	greeting string
}

// ServeHTTP answers with the greeting.
func (h *herald) ServeHTTP(w *wandler.ResponseWriter, r *wandler.Request) {
	w.Write(h.greeting)
}

// announce tells the server at address that this one has started. It does not wait for an answer.
func announce(address string) {
	c, ok := tcp.Dial(address)
	if !ok {
		return
	}
	tcp.WriteDialed(c, "up\n")
	tcp.CloseDialed(c)
}

func main() {
	l, ok := tcp.Listen("localhost:8080")
	if !ok {
		fail("cannot listen on localhost:8080")
		return
	}
	go func() {
		announce("localhost:8081")
	}()
	wandler.Serve(l, &herald{greeting: "hello\n"}, wandler.Config{})
}

// fail ends the program with a message. It is trusted: its model is in Wandler/TrustedCode.
func fail(message string) {
	log.Fatal(message)
}
