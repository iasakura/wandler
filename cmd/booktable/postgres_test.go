//go:build pgx

package main

import (
	"database/sql"
	"encoding/json"
	"fmt"
	"math/rand/v2"
	"os"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/iasakura/wandler/internal/nodes"
)

// This test runs two processes on one real PostgreSQL, which WANDLER_PG_DSN names. Clients book, cancel and read
// while the processes are killed and lose their connections to the database, and check what
// Wandler/Examples/BookTableGuarantees.lean promises them. At the end it reads the table bookings with plain SQL, as
// another program would.
//
// The servers make the SQL tables bookings, calendar and calendar_by_room. The database may have tables with these
// names, so the test makes a schema of its own for them, and drops it at the end:
//
//	WANDLER_PG_DSN=postgres://localhost/postgres go test -tags pgx ./cmd/booktable

// ownSchema makes a schema, and makes it the search_path of all who use WANDLER_PG_DSN from now on: the test and the
// servers. Without the variable it skips the test.
func ownSchema(t *testing.T) {
	t.Helper()
	dsn := os.Getenv("WANDLER_PG_DSN")
	if dsn == "" {
		t.Skip("WANDLER_PG_DSN is not set")
	}
	db, err := sql.Open("pgx", dsn)
	if err != nil {
		t.Fatal(err)
	}
	schema := fmt.Sprintf("booktable_test_%d", time.Now().UnixNano())
	if _, err := db.Exec("CREATE SCHEMA " + schema); err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() {
		db.Exec("DROP SCHEMA " + schema + " CASCADE")
		db.Close()
	})
	// A DSN is a URL, or words with spaces between them.
	switch {
	case !strings.Contains(dsn, "://"):
		dsn += " search_path=" + schema
	case strings.Contains(dsn, "?"):
		dsn += "&search_path=" + schema
	default:
		dsn += "?search_path=" + schema
	}
	t.Setenv("WANDLER_PG_DSN", dsn)
}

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
	ownSchema(t)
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

	// What another program sees: a table with a column of its own type for each column, and in it every booking that a
	// client was told it has, and whether it is cancelled.
	listed, err := db.Query("SELECT room, id, start, stop, name, cancelled FROM bookings")
	if err != nil {
		t.Fatal(err)
	}
	defer listed.Close()
	types, err := listed.ColumnTypes()
	if err != nil {
		t.Fatal(err)
	}
	for i, want := range []string{"TEXT", "TEXT", "INT8", "INT8", "TEXT", "BOOL"} {
		if got := types[i].DatabaseTypeName(); got != want {
			t.Errorf("the column %s of bookings is of the type %s, want %s", types[i].Name(), got, want)
		}
	}
	inTable := map[string]made{}
	for listed.Next() {
		var room, id, name string
		var start, stop int64
		var isCancelled bool
		if err := listed.Scan(&room, &id, &start, &stop, &name, &isCancelled); err != nil {
			t.Fatal(err)
		}
		inTable[room+" "+id] = made{entry{id, int(start), int(stop), name}, isCancelled}
	}
	if err := listed.Err(); err != nil {
		t.Fatal(err)
	}
	notCancelled := 0
	for _, row := range inTable {
		if !row.cancelled {
			notCancelled++
		}
	}
	for c := range clients {
		for key, old := range told[c] {
			if row, isRow := inTable[key]; !isRow || row != old {
				t.Errorf("%s: the client was told %v, and the table has %v %v", key, old, isRow, row)
			}
		}
	}
	var inCalendar, inIndex, digests int
	if err := db.QueryRow(`SELECT (SELECT count(*) FROM calendar), (SELECT count(*) FROM calendar_by_room),
		(SELECT count(*) FROM bookings WHERE digest ~ '^[0-9a-f]{64}$')`).Scan(&inCalendar, &inIndex, &digests); err != nil {
		t.Fatal(err)
	}
	if notCancelled != standing || inCalendar != standing || inIndex != standing {
		t.Errorf("the lists have %d bookings; bookings has %d that are not cancelled, calendar %d and its index %d",
			standing, notCancelled, inCalendar, inIndex)
	}
	if digests != len(inTable) {
		t.Errorf("%d of %d rows of bookings have a digest", digests, len(inTable))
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

// What a column cannot have is refused, or is not there. No request gets 503 for it, as that would be so each time.
func TestPostgresWhatNoColumnHas(t *testing.T) {
	ownSchema(t)
	db := nodes.Open(t)
	both := db.Two(t)
	const code = `"secret":"0123456789abcdef"`
	for _, test := range []struct {
		method, path, body string
		status             int
	}{
		{"PUT", "/rooms/blue/bookings/b1", `{"start":1,"end":2,"name":"a\u0000b",` + code + `}`, 400},
		{"PUT", "/rooms/blue/bookings/b1", `{"start":1,"end":2,"name":"a` + "\xff" + `",` + code + `}`, 400},
		{"PUT", "/rooms/blue/bookings/b1", `{"start":1,"end":2,"name":"\ud800",` + code + `}`, 400},
		{"PUT", "/rooms/blue/bookings/b1", `{"start":1,"end":9223372036854775808,"name":"a",` + code + `}`, 400},
		{"PUT", "/rooms/a%00/bookings/b1", `{"start":1,"end":2,"name":"a",` + code + `}`, 400},
		{"PUT", "/rooms/blue/bookings/%FF", `{"start":1,"end":2,"name":"a",` + code + `}`, 400},
		{"DELETE", "/rooms/a%00/bookings/b1", `{` + code + `}`, 404},
		{"DELETE", "/rooms/blue/bookings/%FF", `{` + code + `}`, 404},
		{"GET", "/rooms/a%00/bookings", "", 200},
		{"GET", "/rooms/%FF/bookings?after=1", "", 200},
		{"PUT", "/rooms/blue/bookings/b1", `{"start":1,"end":2,"name":" é\u0001😀 ",` + code + `}`, 200},
	} {
		if status, answer := nodes.Until(t, both, test.method, test.path, test.body); status != test.status {
			t.Errorf("%s %s %s: %d %s, not %d", test.method, test.path, test.body, status, answer, test.status)
		}
	}
}
