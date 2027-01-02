//go:build pgx

package main

import (
	"encoding/json"
	"fmt"
	"math/rand/v2"
	"strings"
	"sync"
	"testing"

	"github.com/iasakura/wandler/internal/nodes"
)

// This test runs two processes on one real PostgreSQL, which WANDLER_PG_DSN names. Clients book, cancel and read
// while the processes are killed and lose their connections to the database, and check what
// Wandler/Examples/BookingGuarantees.lean promises them. The test makes a table of its own and drops it at the end:
//
//	WANDLER_PG_DSN=postgres://localhost/postgres go test -tags pgx ./cmd/booking

type entry struct {
	ID    string `json:"id"`
	Start int    `json:"start"`
	End   int    `json:"end"`
	Name  string `json:"name"`
}

func overlap(a, b entry) bool {
	return a.Start < b.End && b.Start < a.End
}

// readAll reads all bookings of a room, page by page, each from another node than the one before. It checks that
// those of a page do not overlap, and that they are in order.
func readAll(t *testing.T, servers []*nodes.Node, room string) map[string]entry {
	t.Helper()
	const limit = 3
	got := map[string]entry{}
	for after, turn := 0, 0; ; turn++ {
		path := fmt.Sprintf("/rooms/%s/bookings?after=%d&limit=%d", room, after, limit)
		status, answer := nodes.Until(t, []*nodes.Node{servers[turn%2], servers[1-turn%2]}, "GET", path, "")
		var page struct{ Bookings []entry }
		if err := json.Unmarshal([]byte(answer), &page); status != 200 || err != nil {
			t.Errorf("%s: %d %s", path, status, answer)
			return got
		}
		if strings.Contains(answer, "secret") {
			t.Errorf("%s: %s", path, answer)
		}
		for i, b := range page.Bookings {
			if b.End <= after || b.End <= b.Start || i > 0 && b.Start < page.Bookings[i-1].End {
				t.Errorf("%s: the booking %d of %s is out of order, or overlaps the one before", path, i, answer)
			}
			got[b.ID] = b
		}
		if len(page.Bookings) < limit {
			return got
		}
		after = page.Bookings[len(page.Bookings)-1].End
	}
}

func TestPostgres(t *testing.T) {
	db := nodes.Open(t)
	rooms := []string{"blue", "red"}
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
			readAll(t, both, rooms[rand.N(len(rooms))])
		}
	})

	// Clients want the same times. Two clients, c and c^1, send the same requests, one of them to the nodes in the
	// other order. Each cancels some of its bookings. A booking that was made and that nobody cancels is in every list
	// from then on, and one that was cancelled in none.
	const clients, bookings = 6, 120
	type made struct {
		entry
		cancelled bool
	}
	told := [clients]map[string]made{} // what the client was told that it has, by room and ID
	taken := [clients]int{}
	for c := range clients {
		told[c] = map[string]made{}
		writers.Go(func() {
			servers := []*nodes.Node{both[c%2], both[1-c%2]}
			for i := range bookings {
				room := rooms[i%len(rooms)]
				start := (i*37 + c/2*5) % 400
				b := entry{fmt.Sprint("b", c/2, "-", i), start, start + 3 + i%9, fmt.Sprint("client ", c/2)}
				path := "/rooms/" + room + "/bookings/" + b.ID
				secret := fmt.Sprintf("the secret of %s", b.ID)
				body := fmt.Sprintf(`{"start":%d,"end":%d,"name":%q,"secret":%q}`, b.Start, b.End, b.Name, secret)
				cancels := i%3 == 0
				switch status, answer := nodes.Until(t, servers, "PUT", path, body); {
				case status == 200:
					told[c][room+" "+b.ID] = made{b, cancels}
				case status == 409 && strings.Contains(answer, "taken"):
					taken[c]++
				case status == 410 && cancels: // the other of the two has cancelled it
				default:
					t.Errorf("%v: %d %s", b, status, answer)
				}
				if _, isMade := told[c][room+" "+b.ID]; isMade && cancels {
					if status, answer := nodes.Until(t, servers, "DELETE", path, `{"secret":"another secret of 16"}`); status != 403 {
						t.Errorf("%v: with another secret, DELETE is %d %s", b, status, answer)
					}
					if status, answer := nodes.Until(t, servers, "DELETE", path, fmt.Sprintf(`{"secret":%q}`, secret)); status != 200 {
						t.Errorf("%v: DELETE is %d %s", b, status, answer)
					}
				}
				if i%20 == 19 {
					got := readAll(t, servers, room)
					for key, old := range told[c] {
						if !strings.HasPrefix(key, room+" ") {
							continue
						}
						if listed, isListed := got[old.ID]; isListed == old.cancelled || isListed && listed != old.entry {
							t.Errorf("%s: %v, and the list has %v %v", room, old, isListed, listed)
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

	// At the end the lists have the bookings that were made and not cancelled, and no others, and none overlap.
	standing := 0
	for _, room := range rooms {
		got := readAll(t, both, room)
		standing += len(got)
		for id, b := range got {
			for other, x := range got {
				if id != other && overlap(b, x) {
					t.Errorf("%s: %v and %v overlap", room, b, x)
				}
			}
			known := false
			for c := range clients {
				old, isMade := told[c][room+" "+id]
				known = known || isMade && !old.cancelled && old.entry == b
			}
			if !known {
				t.Errorf("%s: the list has %v, which no client was told that it has", room, b)
			}
		}
		for c := range clients {
			for key, old := range told[c] {
				if _, isListed := got[old.ID]; strings.HasPrefix(key, room+" ") && isListed == old.cancelled {
					t.Errorf("%s: %v, and it is in the list: %v", room, old, isListed)
				}
			}
		}
	}
	var digests, secrets int
	if err := db.QueryRow("SELECT count(*), count(*) FILTER (WHERE position('the secret of'::bytea in v) > 0) FROM "+
		db.Table).Scan(&digests, &secrets); err != nil || secrets != 0 {
		t.Errorf("%d of %d rows have a secret: %v", secrets, digests, err)
	}
	refused := 0
	for c := range clients {
		refused += taken[c]
	}
	starts := both[0].Starts() + both[1].Starts()
	if standing < 20 || refused < 20 || starts < 4 {
		t.Errorf("too little happened: %d bookings, %d refused, and %d starts of the nodes", standing, refused, starts)
	}
	t.Logf("%d bookings; %d were refused; the nodes were started %d times", standing, refused, starts)
}
