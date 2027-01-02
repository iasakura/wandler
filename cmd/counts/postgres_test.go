//go:build pgx

package main

import (
	"fmt"
	"io"
	"math/rand/v2"
	"net"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/iasakura/wandler/internal/nodes"
)

// This test runs two processes on one real PostgreSQL, which WANDLER_PG_DSN names. Clients put files and read their
// numbers while the processes are killed and lose their connections to the database, and check what
// Wandler/Examples/CountsGuarantees.lean promises them. The test makes a table of its own and drops it at the end:
//
//	WANDLER_PG_DSN=postgres://localhost/postgres go test -tags pgx ./cmd/counts

// file makes a file of up to 300 KB, and the answer that has its numbers.
func file() (string, string) {
	lines := rand.N(3000)
	text := strings.Repeat(strings.Repeat("x", rand.N(100))+"\n", lines) + "the end"
	return text, fmt.Sprintf(`{"lines":%d,"bytes":%d}`, lines, len(text))
}

// cut sends the head of a PUT and a part of the file, and then closes its side of the connection. It returns what the
// server answers, which is nothing if the process is killed.
func cut(n *nodes.Node, path string) string {
	c, err := net.Dial("tcp", n.Address())
	if err != nil {
		return ""
	}
	defer c.Close()
	c.SetDeadline(time.Now().Add(20 * time.Second))
	fmt.Fprintf(c, "PUT %s HTTP/1.1\r\nHost: a\r\nContent-Length: 100000\r\n\r\n%s", path, strings.Repeat("line\n", 15000))
	c.(*net.TCPConn).CloseWrite()
	answer, _ := io.ReadAll(c)
	return string(answer)
}

func TestPostgres(t *testing.T) {
	db := nodes.Open(t)
	both := db.Two(t)
	stop := make(chan bool)
	var trouble, clients sync.WaitGroup
	trouble.Go(func() { db.Trouble(both, stop) })

	// What the clients have sent to the one name that they share.
	var mu sync.Mutex
	shared := map[string]bool{}
	for c := range 4 {
		clients.Go(func() {
			own := fmt.Sprint("/files/own-", c)
			for i := range 60 {
				// Each request goes to another node than the one before.
				here, there := []*nodes.Node{both[i%2], both[1-i%2]}, []*nodes.Node{both[1-i%2], both[i%2]}
				// The numbers are those of the whole file, and stay until another file is put there.
				text, numbers := file()
				if status, answer := nodes.Until(t, here, "PUT", own, text); status != 200 || answer != numbers {
					t.Errorf("PUT %s: %d %s, want %s", own, status, answer, numbers)
				}
				if answer := cut(here[0], own); strings.HasPrefix(answer, "HTTP/1.1 200") {
					t.Errorf("PUT of a part of a file: %q", answer)
				}
				if status, answer := nodes.Until(t, there, "GET", own, ""); status != 200 || answer != numbers {
					t.Errorf("GET %s: %d %s, want %s", own, status, answer, numbers)
				}
				// The numbers for the shared name are those of a whole file that somebody has sent.
				text, numbers = file()
				mu.Lock()
				shared[numbers] = true
				mu.Unlock()
				if status, answer := nodes.Until(t, here, "PUT", "/files/shared", text); status != 200 || answer != numbers {
					t.Errorf("PUT /files/shared: %d %s, want %s", status, answer, numbers)
				}
				status, answer := nodes.Until(t, there, "GET", "/files/shared", "")
				mu.Lock()
				if status != 200 || !shared[answer] {
					t.Errorf("GET /files/shared: %d %s, which nobody has sent", status, answer)
				}
				mu.Unlock()
				cut(there[0], "/files/cut")
			}
		})
	}
	clients.Wait()
	close(stop)
	trouble.Wait()
	if status, answer := nodes.Until(t, both, "GET", "/files/cut", ""); status != 404 {
		t.Errorf("no whole file was put, and its numbers are %d %s", status, answer)
	}
	starts := both[0].Starts() + both[1].Starts()
	if starts < 4 {
		t.Errorf("too little happened: %d starts of the nodes", starts)
	}
	t.Logf("the nodes were started %d times", starts)
}
