// Command hello serves a greeting on localhost:8080.
package main

import (
	"log"

	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/tcp"
)

func main() {
	l, ok := tcp.Listen("localhost:8080")
	if !ok {
		log.Fatal("cannot listen on localhost:8080")
	}
	wandler.Serve(l, wandler.HandlerFunc(func(w *wandler.ResponseWriter, r *wandler.Request) {
		w.Write("Hello from " + r.Target + "\n")
	}))
}
