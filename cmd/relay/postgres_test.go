//go:build pgx

package main

import (
	"fmt"
	"sync"
	"testing"

	"github.com/iasakura/wandler/internal/nodes"
)

// This test runs two processes on one real PostgreSQL, which WANDLER_PG_DSN names. Clients put items while the
// processes are killed and lose their connections to the database. No server is at the target, so the items stay
// pending. The test makes a table of its own and drops it at the end:
//
//	WANDLER_PG_DSN=postgres://localhost/postgres go test -tags pgx ./cmd/relay
func TestPostgres(t *testing.T) {
	db := nodes.Open(t)
	both := db.Two(t)
	stop := make(chan bool)
	var trouble, clients sync.WaitGroup
	trouble.Go(func() { db.Trouble(both, stop) })
	for c := range 4 {
		clients.Go(func() {
			for i := range 50 {
				// No other client puts an item with this name.
				path := fmt.Sprint("/items/client-", c, "-", i)
				body := fmt.Sprintf(`{"value":"%d"}`, i)
				// Each request goes to another node than the one before.
				here, there := both[i%2], both[1-i%2]
				if status, answer := nodes.Until(t, []*nodes.Node{here, there}, "PUT", path, body); status != 202 ||
					answer != `{"value":"accepted"}` {
					t.Errorf("PUT %s %s: %d %s", path, body, status, answer)
				}
				if status, answer := nodes.Until(t, []*nodes.Node{there, here}, "GET", path, ""); status != 200 ||
					answer != `{"value":"pending"}` {
					t.Errorf("GET %s after %s: %d %s", path, body, status, answer)
				}
				if status, _ := nodes.Until(t, []*nodes.Node{there, here}, "PUT", path, `{"value":"other"}`); status != 409 {
					t.Errorf("PUT %s with another value: %d", path, status)
				}
			}
		})
	}
	clients.Wait()
	close(stop)
	trouble.Wait()
	if starts := both[0].Starts() + both[1].Starts(); starts < 3 {
		t.Errorf("too little happened: %d starts of the nodes", starts)
	}
}
