// Command stock serves the example application of examples/stock on localhost:8080:
//
//	curl -i -H 'Content-Type: application/json' -d '{"name": "milk", "quantity": 2}' localhost:8080/items
//	curl localhost:8080/items
//
// Each client chooses between HTTP/1.1 and HTTP/2. Wandler/Examples/StockServer.lean has theorems about
// every run of this program.
package main

import (
	"log"

	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/examples/stock"
	"github.com/iasakura/wandler/tcp"
)

func main() {
	l, ok := tcp.Listen("localhost:8080")
	if !ok {
		fail("cannot listen on localhost:8080")
		return
	}
	wandler.ServeAll(l, stock.New(), wandler.Config{})
}

// The rest is trusted: its model is in Wandler/TrustedCode.

// fail ends the program with a message.
func fail(message string) {
	log.Fatal(message)
}
