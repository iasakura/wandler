// Command hello serves a greeting on localhost:8080, until Ctrl-C or SIGTERM.
package main

import (
	"log"
	"os"
	"os/signal"
	"syscall"

	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/tcp"
)

func main() {
	l, ok := tcp.Listen("localhost:8080")
	if !ok {
		log.Fatal("cannot listen on localhost:8080")
	}
	go func() {
		c := make(chan os.Signal, 1)
		signal.Notify(c, os.Interrupt, syscall.SIGTERM)
		<-c
		signal.Stop(c) // another signal ends the program at once
		tcp.CloseListener(l)
	}()
	wandler.Serve(l, wandler.HandlerFunc(func(w *wandler.ResponseWriter, r *wandler.Request) {
		w.Write("Hello from " + r.Target + "\n")
	}), wandler.Config{})
}
