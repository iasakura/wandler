// Command docstls is cmd/docs for clients that speak TLS, on localhost:8443. Each client chooses between
// HTTP/1.1 and HTTP/2. The files certificate.pem and key.pem in the current directory have the
// certificate of the server and its key. To make a pair for a try:
//
//	openssl req -x509 -newkey ec -pkeyopt ec_paramgen_curve:P-256 -nodes -subj /CN=localhost \
//		-addext subjectAltName=DNS:localhost -keyout key.pem -out certificate.pem
//
// Alice may read the document "plan":
//
//	curl --cacert certificate.pem -i -d a-secret https://localhost:8443/login/alice
//	curl --cacert certificate.pem -b token=TOKEN https://localhost:8443/docs/plan
//
// Ctrl-C or SIGTERM ends the program after the requests that have begun to arrive are answered.
//
// Wandler/Examples/DocsTlsServer.lean has theorems about every run of this program.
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
	"github.com/iasakura/wandler/tcp"
)

func main() {
	l, ok := tcp.ListenTLS("localhost:8443", "certificate.pem", "key.pem")
	if !ok {
		fail("cannot listen on localhost:8443, or use certificate.pem and key.pem")
		return
	}
	passwords := map[string]string{"alice": "a-secret", "bob": "b-secret"}
	contents := map[string]string{"plan": "The plan is secret.\n"}
	readers := map[docs.Access]bool{{Doc: "plan", User: "alice"}: true}
	go func() {
		waitForSignal()
		tcp.CloseListener(l)
	}()
	wandler.ServeAll(l, docs.New(newToken, passwords, contents, readers), wandler.Config{})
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
