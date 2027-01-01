// Command h2spec is the server that scripts/h2spec.sh tests. It listens on a free port of this computer, writes
// its address to standard output, and answers all requests in the same way.
package main

import (
	"fmt"
	"log"
	"net"
	"strings"
	"time"

	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/tcp"
)

func main() {
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		log.Fatal(err)
	}
	fmt.Println(l.Addr())
	wandler.ServeAll(tcp.AddListener(l), wandler.HandlerFunc(func(w *wandler.ResponseWriter, r *wandler.Request) {
		// h2spec has a case where it sends a request and then a wrong frame on the same stream, which has to be
		// open when the frame arrives.
		time.Sleep(20 * time.Millisecond)
		w.Write(strings.Repeat("0123456789\n", 20))
	}), wandler.Config{})
}
