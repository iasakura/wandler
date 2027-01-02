//go:build pgx

package main

import (
	"fmt"
	"sync"
	"testing"

	"github.com/iasakura/wandler/internal/nodes"
)

// This test runs two processes on one real PostgreSQL, which WANDLER_PG_DSN names. Clients put and get values while the
// processes are killed and lose their connections to the database, and check what
// Wandler/Examples/StarterGuarantees.lean promises them. The test makes a table of its own and drops it at the end:
//
//	WANDLER_PG_DSN=postgres://localhost/postgres go test -tags pgx ./cmd/starter
func TestPostgres(t *testing.T) {
	db := nodes.Open(t)
	both := db.Two(t)
	stop := make(chan bool)
	var trouble, clients sync.WaitGroup
	trouble.Go(func() { db.Trouble(both, stop) })
	for c := range 4 {
		clients.Go(func() {
			// No other client puts a value for this name.
			path := fmt.Sprint("/items/client-", c)
			for i := range 100 {
				body := fmt.Sprintf(`{"value":"%d"}`, i)
				// Each request goes to another node than the one before.
				here, there := both[i%2], both[1-i%2]
				if status, answer := nodes.Until(t, []*nodes.Node{here, there}, "PUT", path, body); status != 200 || answer != body {
					t.Errorf("PUT %s %s: %d %s", path, body, status, answer)
				}
				if status, answer := nodes.Until(t, []*nodes.Node{there, here}, "GET", path, ""); status != 200 || answer != body {
					t.Errorf("GET %s after %s: %d %s", path, body, status, answer)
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
