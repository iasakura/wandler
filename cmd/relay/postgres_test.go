//go:build pgx

package main

import (
	"fmt"
	"net"
	"net/http"
	"sync"
	"testing"
	"time"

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

// Items that two processes took while the server at the target was down are delivered when it is there again, although no
// process starts again and no client sends a PUT again.
func TestRedeliverPostgres(t *testing.T) {
	// The address of the target: nobody listens there yet.
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	target := l.Addr().String()
	l.Close()
	t.Setenv("TARGET", target)
	t.Setenv("INTERVAL", "1")
	t.Setenv("DELIVERIES", "4")
	db := nodes.Open(t)
	both := db.Two(t)
	path := func(i int) string { return fmt.Sprint("/items/late-", i) }
	for i := range 20 {
		if status, answer := nodes.Until(t, both[i%2:i%2+1], "PUT", path(i), `{"value":"v"}`); status != 202 {
			t.Errorf("PUT %s: %d %s", path(i), status, answer)
		}
	}
	for i := range 20 {
		if status, answer := nodes.Until(t, both[i%2:i%2+1], "GET", path(i), ""); status != 200 ||
			answer != `{"value":"pending"}` {
			t.Errorf("GET %s while the target is down: %d %s", path(i), status, answer)
		}
	}

	if l, err = net.Listen("tcp", target); err != nil {
		t.Fatal(err)
	}
	defer l.Close()
	var mu sync.Mutex
	got := map[string]int{}
	go http.Serve(l, http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		mu.Lock()
		defer mu.Unlock()
		got[r.URL.Path]++
	}))
	end := time.Now().Add(30 * time.Second)
	for i := range 20 {
		for {
			_, answer := nodes.Until(t, both[i%2:i%2+1], "GET", path(i), "")
			if answer == `{"value":"delivered"}` {
				break
			}
			if time.Now().After(end) {
				t.Fatalf("GET %s: %s", path(i), answer)
			}
			time.Sleep(50 * time.Millisecond)
		}
	}
	mu.Lock()
	defer mu.Unlock()
	for i := range 20 {
		if got[path(i)] == 0 {
			t.Errorf("the target did not get %s", path(i))
		}
	}
	if both[0].Starts() != 1 || both[1].Starts() != 1 {
		t.Errorf("the nodes started %d and %d times", both[0].Starts(), both[1].Starts())
	}
}
