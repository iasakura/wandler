// Command gate serves a document on localhost:8080 to those who have a token. Another server knows
// which tokens are good:
//
//	curl -i -H 'Token: let-me-in' localhost:8080
//
// For each request, gate connects to localhost:8081 and sends the token and a newline. It shows the
// document if the answer is the line "yes".
//
// The two addresses are settings (package settings):
//
//	gate -listen=localhost:8082 -checker=auth.example:9000
//
// Wandler/Examples/GateNodes.lean has theorems about every run of this program, on several
// computers, for the checker that they are started with.
package main

import (
	"log"

	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/settings"
	"github.com/iasakura/wandler/tcp"
)

// A gate shows a document to those whose token the server at the address checker knows. It is a
// wandler.Handler.
type gate struct {
	checker string
	content string
}

// ServeHTTP answers with the document if the checker says yes to the token of the request, and with
// 403 if it says something else, 502 if it does not answer, and 401 if the request has no token.
func (g *gate) ServeHTTP(w *wandler.ResponseWriter, r *wandler.Request) {
	token, n := r.Header("token")
	if n != 1 {
		w.WriteHeader(401)
		w.Write("Unauthorized\n")
		return
	}
	answer, ok := ask(g.checker, token+"\n")
	if !ok {
		w.WriteHeader(502)
		w.Write("Bad Gateway\n")
		return
	}
	if answer != "yes\n" {
		w.WriteHeader(403)
		w.Write("Forbidden\n")
		return
	}
	w.Write(g.content)
}

// ask sends message to the server at address, and returns its answer, a line. It returns false if
// there is none.
func ask(address string, message string) (string, bool) {
	c, ok := tcp.Dial(address)
	if !ok {
		return "", false
	}
	if !tcp.WriteDialed(c, message) {
		tcp.CloseDialed(c)
		return "", false
	}
	answer, ok := readLine(c)
	tcp.CloseDialed(c)
	return answer, ok
}

// readLine receives from c until a newline is the last byte, and returns all that it received. It
// gives up after 100 bytes.
func readLine(c uint64) (string, bool) {
	line := ""
	for uint64(len(line)) < 100 {
		data, ok := tcp.ReadDialed(c, 100)
		if !ok {
			return "", false
		}
		line += data
		if data[uint64(len(data))-1] == '\n' {
			return line, true
		}
	}
	return "", false
}

func main() {
	listen := settings.Get("listen")
	if listen == "" {
		listen = "localhost:8080"
	}
	l, ok := tcp.Listen(listen)
	if !ok {
		fail("cannot listen on " + listen)
		return
	}
	checker := settings.Get("checker")
	if checker == "" {
		checker = "localhost:8081"
	}
	g := &gate{checker: checker, content: "The plan is secret.\n"}
	wandler.Serve(l, g, wandler.Config{})
}

// fail ends the program with a message. It is trusted: its model is in Wandler/TrustedCode.
func fail(message string) {
	log.Fatal(message)
}
