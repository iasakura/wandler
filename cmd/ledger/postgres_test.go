//go:build pgx

package main

import (
	"encoding/json"
	"fmt"
	"math/rand/v2"
	"sync"
	"testing"

	"github.com/iasakura/wandler/internal/nodes"
)

// This test runs two processes on one real PostgreSQL, which WANDLER_PG_DSN names. Clients move money and read
// while the processes are killed and lose their connections to the database, and check what
// Wandler/Examples/LedgerGuarantees.lean promises them. The test makes a table of its own and drops it at the end:
//
//	WANDLER_PG_DSN=postgres://localhost/postgres go test -tags pgx ./cmd/ledger

type transfer struct {
	ID     string `json:"id"`
	From   string `json:"from"`
	To     string `json:"to"`
	Amount int64  `json:"amount"`
}

type page struct {
	Balance int64
	Entries []struct {
		Number   int
		Transfer transfer
	}
}

// readAll reads all entries of an account, page by page, each from another node than the one before. It checks that
// they are numbered without gaps, have each ID once, and add up to the balance of the last page.
func readAll(t *testing.T, servers []*nodes.Node, name string, first int64) map[string]transfer {
	t.Helper()
	const limit = 7
	got := map[string]transfer{}
	sum, after := first, 0
	for {
		path := fmt.Sprintf("/accounts/%s/entries?after=%d&limit=%d", name, after, limit)
		status, answer := nodes.Until(t, []*nodes.Node{servers[after%2], servers[1-after%2]}, "GET", path, "")
		var p page
		if err := json.Unmarshal([]byte(answer), &p); status != 200 || err != nil {
			t.Errorf("%s: %d %s", path, status, answer)
			return got
		}
		if p.Balance < 0 {
			t.Errorf("%s has %d", name, p.Balance)
		}
		for _, e := range p.Entries {
			after++
			x := e.Transfer
			if _, again := got[x.ID]; again || e.Number != after {
				t.Errorf("%s: the entry %d is there as %d, or its transfer %s again", name, after, e.Number, x.ID)
			}
			got[x.ID] = x
			switch name {
			case x.From:
				sum -= x.Amount
			case x.To:
				sum += x.Amount
			default:
				t.Errorf("%s: the entry %d is %v", name, after, x)
			}
		}
		if len(p.Entries) < limit {
			if sum != p.Balance {
				t.Errorf("%s has %d, and its %d entries add up to %d", name, p.Balance, after, sum)
			}
			return got
		}
	}
}

func TestPostgres(t *testing.T) {
	db := nodes.Open(t)
	names := []string{"alice", "bob", "carol", "dave"}
	const first, money = 100, `{"total":400}`
	for _, name := range names {
		if _, err := db.Exec("INSERT INTO "+db.Table+" VALUES ('accounts', $1, $2)",
			[]byte(name), []byte(fmt.Sprint(first, " 0"))); err != nil {
			t.Fatal(err)
		}
	}
	both := db.Two(t)

	stop := make(chan bool)
	var chaos, readers, writers sync.WaitGroup
	chaos.Go(func() { db.Trouble(both, stop) })
	readers.Go(func() {
		for {
			select {
			case <-stop:
				return
			default:
			}
			if status, answer := nodes.Until(t, both, "GET", "/total", ""); status != 200 || answer != money {
				t.Errorf("the total is %d %s", status, answer)
			}
			readAll(t, both, names[rand.N(len(names))], first)
		}
	})

	// Two clients send the same transfers at once, one of them to the nodes in the other order. Whenever a transfer is
	// done, the entries of its accounts have it from then on.
	const clients, transfers = 4, 150
	done := [clients]map[string]transfer{}
	for c := range clients {
		done[c] = map[string]transfer{}
		writers.Go(func() {
			servers := []*nodes.Node{both[c%2], both[1-c%2]}
			for i := range transfers {
				from := (c/2 + i) % len(names)
				x := transfer{fmt.Sprint("t", c/2, "-", i), names[from], names[(from+1+i%3)%len(names)], int64(1 + i*7%60)}
				body := fmt.Sprintf(`{"from":%q,"to":%q,"amount":%d}`, x.From, x.To, x.Amount)
				status, answer := nodes.Until(t, servers, "PUT", "/transfers/"+x.ID, body)
				if status == 200 {
					done[c][x.ID] = x
				} else if status != 402 {
					t.Errorf("%v: %d %s", x, status, answer)
				}
				if i%20 == 19 {
					got := readAll(t, servers, x.From, first)
					for _, old := range done[c] {
						if (old.From == x.From || old.To == x.From) && got[old.ID] != old {
							t.Errorf("%s: %v was done, and the list has %v", x.From, old, got[old.ID])
						}
					}
				}
			}
		})
	}
	writers.Wait()
	close(stop)
	chaos.Wait()
	readers.Wait()

	// Each transfer that is listed is listed at both of its accounts, and each that was done is listed.
	listed := map[string]transfer{}
	entries := 0
	for _, name := range names {
		for id, x := range readAll(t, both, name, first) {
			listed[id] = x
			entries++
		}
	}
	if entries != 2*len(listed) {
		t.Errorf("%d transfers have %d entries", len(listed), entries)
	}
	for c := range clients {
		for id, x := range done[c] {
			if listed[id] != x {
				t.Errorf("%v was done, and the lists have %v", x, listed[id])
			}
		}
	}
	if status, answer := nodes.Until(t, both, "GET", "/total", ""); status != 200 || answer != money {
		t.Errorf("at the end the total is %d %s", status, answer)
	}
	starts := both[0].Starts() + both[1].Starts()
	if len(listed) < transfers/2 || starts < 4 {
		t.Errorf("too little happened: %d transfers, and %d starts of the nodes", len(listed), starts)
	}
	t.Logf("%d transfers; the nodes were started %d times", len(listed), starts)
}
