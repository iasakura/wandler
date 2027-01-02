// Command upload says on localhost:8080 how many lines and bytes it got:
//
//	curl -T big.log localhost:8080/count
//
// It reads the body of a request while it arrives (wandler.ServeUploads) and keeps none of it, so the
// body may be larger than the memory. A request that it does not serve is answered when its head has
// arrived.
// Wandler/Examples/UploadServer.lean has theorems about every run of this program.
package main

import (
	"log"

	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/tcp"
)

// A counter counts what it gets. It is a wandler.UploadHandler.
type counter struct {
	path string // where
}

// ServeUpload answers r with the numbers of lines and bytes of its body.
func (c *counter) ServeUpload(w *wandler.ResponseWriter, r *wandler.Request, body *wandler.Upload) {
	if r.Target != c.path {
		w.WriteHeader(404)
		w.Write("Not Found\n")
		return
	}
	if r.Method != "PUT" && r.Method != "POST" {
		w.WriteHeader(405)
		w.AddHeader("Allow", "POST, PUT")
		w.Write("Method Not Allowed\n")
		return
	}
	lines := uint64(0)
	size := uint64(0)
	for {
		part, ok := body.Read()
		if !ok {
			return
		}
		if part == "" {
			break
		}
		lines += newlines(part)
		size += uint64(len(part))
	}
	w.Write(wandler.FormatUint(lines) + " lines, " + wandler.FormatUint(size) + " bytes\n")
}

// newlines returns how often s has the byte "\n".
func newlines(s string) uint64 {
	n := uint64(0)
	for i := uint64(0); i < uint64(len(s)); i++ {
		if s[i] == '\n' {
			n++
		}
	}
	return n
}

func main() {
	l, ok := tcp.Listen("localhost:8080")
	if !ok {
		fail("cannot listen on localhost:8080")
		return
	}
	wandler.ServeUploads(l, &counter{path: "/count"}, wandler.Config{MaxBody: 1 << 40})
}

// The rest is trusted: its model is in Wandler/TrustedCode.

// fail ends the program with a message.
func fail(message string) {
	log.Fatal(message)
}
