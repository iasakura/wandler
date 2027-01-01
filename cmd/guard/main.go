// Command guard serves a document on localhost:8080 to those whom another HTTP server lets in:
//
//	curl -i -H 'Authorization: Bearer let-me-in' localhost:8080
//
// For each request, guard asks the server at localhost:8081 with "GET /check" and the Authorization of
// the request. It shows the document if the status of the response is 200.
// Wandler/Examples/GuardServer.lean has theorems about every run of this program.
package main

import (
	"log"

	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/tcp"
)

// A guard shows a document to those whose credentials the HTTP server at the address checker accepts.
// It is a wandler.Handler.
type guard struct {
	checker string
	content string
}

// ServeHTTP answers with the document if the checker accepts the credentials of the request, and with
// 403 if it does not, 502 if it does not answer, and 401 if the request has no credentials.
func (g *guard) ServeHTTP(w *wandler.ResponseWriter, r *wandler.Request) {
	credentials, n := r.Header("authorization")
	if n != 1 {
		w.WriteHeader(401)
		w.Write("Unauthorized\n")
		return
	}
	answer, ok := wandler.Ask(g.checker, question(credentials), wandler.AskConfig{})
	if !ok {
		w.WriteHeader(502)
		w.Write("Bad Gateway\n")
		return
	}
	if answer.Status != 200 {
		w.WriteHeader(403)
		w.Write("Forbidden\n")
		return
	}
	w.Write(g.content)
}

// question is the request that asks the checker about credentials.
func question(credentials string) *wandler.Request {
	return &wandler.Request{
		Method: "GET",
		Target: "/check",
		Fields: []wandler.Field{{Name: "authorization", Value: credentials}},
	}
}

func main() {
	l, ok := tcp.Listen("localhost:8080")
	if !ok {
		fail("cannot listen on localhost:8080")
		return
	}
	g := &guard{checker: "localhost:8081", content: "The plan is secret.\n"}
	wandler.Serve(l, g, wandler.Config{})
}

// fail ends the program with a message. It is trusted: its model is in Wandler/TrustedCode.
func fail(message string) {
	log.Fatal(message)
}
