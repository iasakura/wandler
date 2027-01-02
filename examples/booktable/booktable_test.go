package booktable_test

import (
	"encoding/json"
	"fmt"
	"io"
	"net"
	"net/http"
	"slices"
	"strings"
	"sync"
	"testing"

	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/examples/booktable"
	"github.com/iasakura/wandler/kv"
	"github.com/iasakura/wandler/kv/store"
	"github.com/iasakura/wandler/secret"
	"github.com/iasakura/wandler/tcp"
)

// A flaky database is a store.Memory whose next commits can be made to fail.
type flaky struct {
	*store.Memory
	mu       sync.Mutex
	outcomes []uint64 // of the next calls of Commit
}

func (f *flaky) Commit(reads []store.Read, pages []store.Page, writes []store.Write) uint64 {
	f.mu.Lock()
	next := store.Committed
	if len(f.outcomes) > 0 {
		next, f.outcomes = f.outcomes[0], f.outcomes[1:]
	}
	f.mu.Unlock()
	if next != store.Committed {
		return next
	}
	return f.Memory.Commit(reads, pages, writes)
}

func (f *flaky) nextCommits(outcomes ...uint64) {
	f.mu.Lock()
	defer f.mu.Unlock()
	f.outcomes = outcomes
}

// A send sends a request with a JSON body and returns the status and the body of the response.
type send func(method, path, body string) (int, string)

// start starts a server on a new database.
func start(t *testing.T, stop func()) (*flaky, *wandler.Health, send) {
	t.Helper()
	db := &flaky{Memory: store.NewMemory()}
	kv.Use(db)
	health := wandler.NewHealth()
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	go wandler.Serve(tcp.AddListener(l), booktable.New(stop, health), wandler.Config{})
	return db, health, func(method, path, body string) (int, string) {
		t.Helper()
		request, err := http.NewRequest(method, "http://"+l.Addr().String()+path, strings.NewReader(body))
		if err != nil {
			t.Fatal(err)
		}
		request.Header.Set("Content-Type", "application/json")
		response, err := http.DefaultClient.Do(request)
		if err != nil {
			t.Fatal(err)
		}
		defer response.Body.Close()
		got, err := io.ReadAll(response.Body)
		if err != nil {
			t.Fatal(err)
		}
		return response.StatusCode, string(got)
	}
}

func unexpected(t *testing.T) func() {
	return func() {
		t.Error("stop was called")
		select {}
	}
}

func checker(t *testing.T, send send) func(method, path, body string, status int, want string) {
	return func(method, path, body string, status int, want string) {
		t.Helper()
		if gotStatus, got := send(method, path, body); gotStatus != status || got != want {
			t.Errorf("%s %s %s: %d %s, not %d %s", method, path, body, gotStatus, got, status, want)
		}
	}
}

const (
	badBooking = `{"error":"the body must be a JSON object with start, end, name and secret"}`
	badSecret  = `{"error":"the body must be a JSON object with secret"}`
	badPage    = `{"error":"after and limit must be numbers, and limit from 1 to 1000"}`
	used       = `{"error":"another booking has this ID"}`
	gone       = `{"error":"this booking was cancelled"}`
	taken      = `{"error":"the room is taken at this time"}`
	missing    = `{"error":"there is no such booking"}`
	refused    = `{"error":"the booking has another secret"}`
	tryAgain   = `{"error":"try again"}`
	cancelled  = `{"cancelled":true}`

	code  = "0123456789abcdef"
	other = "0123456789abcdeF"
)

// A reservation is a booking as it is in responses.
type reservation struct {
	ID    string `json:"id"`
	Start int    `json:"start"`
	End   int    `json:"end"`
	Name  string `json:"name"`
}

func (b reservation) json() string {
	text, _ := json.Marshal(b)
	return string(text)
}

// with is the body of the PUT of b.
func (b reservation) with(secret string) string {
	return fmt.Sprintf(`{"start": %d, "end": %d, "name": %q, "secret": %q}`, b.Start, b.End, b.Name, secret)
}

func TestBooking(t *testing.T) {
	_, health, send := start(t, unexpected(t))
	check := checker(t, send)
	check("GET", "/rooms/blue/bookings", "", 200, `{"bookings":[]}`)

	b1 := reservation{"b1", 900, 1000, "Anna B."}
	b2 := reservation{"b2", 1000, 1100, "山田"}
	b3 := reservation{"b3", 0, 900, ""}
	for range 3 {
		check("PUT", "/rooms/blue/bookings/b1", b1.with(code), 200, b1.json())
	}
	check("PUT", "/rooms/blue/bookings/b1", b1.with(other), 409, used)
	check("PUT", "/rooms/blue/bookings/b1", reservation{"b1", 900, 1001, "Anna B."}.with(code), 409, used)
	check("PUT", "/rooms/blue/bookings/b2", b2.with(code), 200, b2.json())
	check("PUT", "/rooms/blue/bookings/b3", b3.with(code), 200, b3.json())
	for _, times := range [][2]int{{0, 1}, {899, 900}, {899, 901}, {900, 901}, {950, 960}, {900, 1000}, {999, 1001},
		{1099, 2000}, {0, 10000000000000000}} {
		check("PUT", "/rooms/blue/bookings/b4", reservation{"b4", times[0], times[1], "Carl"}.with(code), 409, taken)
	}
	check("PUT", "/rooms/red/bookings/b1", b1.with(other), 200, b1.json())
	last := reservation{"b5", 9999999999999999, 10000000000000000, "x"}
	check("PUT", "/rooms/blue/bookings/b5", last.with(code), 200, last.json())

	list := func(listed ...reservation) string {
		if listed == nil {
			return `{"bookings":[]}`
		}
		text, _ := json.Marshal(map[string][]reservation{"bookings": listed})
		return string(text)
	}
	check("GET", "/rooms/blue/bookings", "", 200, list(b3, b1, b2, last))
	check("GET", "/rooms/blue/bookings?limit=2", "", 200, list(b3, b1))
	check("GET", "/rooms/blue/bookings?limit=2&after=1000", "", 200, list(b2, last))
	check("GET", "/rooms/blue/bookings?after=999&limit=1", "", 200, list(b1))
	check("GET", "/rooms/blue/bookings?after=10000000000000000", "", 200, list())
	check("GET", "/rooms/red/bookings?other=1", "", 200, list(b1))
	for _, query := range []string{"limit=0", "limit=1001", "limit=", "limit=x", "limit=1&limit=1", "after=",
		"after=-1", "after=10000000000000001", "after=1&after=2"} {
		check("GET", "/rooms/blue/bookings?"+query, "", 400, badPage)
	}

	check("DELETE", "/rooms/blue/bookings/b1", `{"secret": "`+other+`"}`, 403, refused)
	check("DELETE", "/rooms/blue/bookings/b9", `{"secret": "`+code+`"}`, 404, missing)
	check("DELETE", "/rooms/green/bookings/b1", `{"secret": "`+code+`"}`, 404, missing)
	check("DELETE", "/rooms/blue/bookings/b1", `{}`, 400, badSecret)
	check("DELETE", "/rooms/blue/bookings/b1", `b1`, 400, badSecret)
	check("GET", "/rooms/blue/bookings", "", 200, list(b3, b1, b2, last))
	for range 2 {
		check("DELETE", "/rooms/blue/bookings/b1", `{"secret": "`+code+`"}`, 200, cancelled)
	}
	check("GET", "/rooms/blue/bookings", "", 200, list(b3, b2, last))
	check("PUT", "/rooms/blue/bookings/b1", b1.with(code), 410, gone)
	check("PUT", "/rooms/blue/bookings/b1", b1.with(other), 409, used)
	check("PUT", "/rooms/blue/bookings/b6", reservation{"b6", 890, 1000, "Dora"}.with(code), 409, taken)
	b6 := reservation{"b6", 910, 1000, "Dora"}
	check("PUT", "/rooms/blue/bookings/b6", b6.with(code), 200, b6.json())
	check("DELETE", "/rooms/blue/bookings/b1", `{"secret": "`+code+`"}`, 200, cancelled)
	check("GET", "/rooms/blue/bookings", "", 200, list(b3, b6, b2, last))

	check("GET", "/health", "", 200, `{"healthy":true}`)
	health.Stop()
	check("GET", "/health", "", 503, tryAgain)
}

func TestBadBookings(t *testing.T) {
	_, _, send := start(t, unexpected(t))
	check := checker(t, send)
	for _, body := range []string{``, `[]`, `{"start": 1, "end": 2, "name": "x"}`,
		`{"start": 1, "end": 2, "secret": "0123456789abcdef"}`, `{"start": 1, "name": "x", "secret": "0123456789abcdef"}`,
		`{"start": 2, "end": 2, "name": "x", "secret": "0123456789abcdef"}`,
		`{"start": 2, "end": 1, "name": "x", "secret": "0123456789abcdef"}`,
		`{"start": -1, "end": 1, "name": "x", "secret": "0123456789abcdef"}`,
		`{"start": 1, "end": 10000000000000001, "name": "x", "secret": "0123456789abcdef"}`,
		`{"start": 1, "end": 2, "name": "x", "secret": "0123456789abcde"}`,
		`{"start": 1, "end": 2, "name": 5, "secret": "0123456789abcdef"}`,
		`{"start": 1, "end": 2, "name": "\u0000", "secret": "0123456789abcdef"}`,
		`{"start": 1, "end": 2, "name": "x\u0000y", "secret": "0123456789abcdef"}`} {
		check("PUT", "/rooms/blue/bookings/b1", body, 400, badBooking)
	}
	good := reservation{"b1", 1, 2, "x"}.with(code)
	check("PUT", "/rooms/a%20b/bookings/b1", good, 400, badBooking)
	check("PUT", "/rooms/blue/bookings/a%20b", good, 400, badBooking)
	check("PUT", "/rooms/blue/bookings/"+strings.Repeat("a", 65), good, 400, badBooking)
	check("GET", "/rooms/blue/bookings", "", 200, `{"bookings":[]}`)
}

// A change is tried again if its transaction fails, and the server stops if nobody knows what became of it.
func TestFailures(t *testing.T) {
	stopped := make(chan bool)
	db, _, send := start(t, func() { stopped <- true; select {} })
	check := checker(t, send)
	b := reservation{"b1", 1, 2, "x"}
	db.nextCommits(store.Failed, store.Failed, store.Failed)
	check("PUT", "/rooms/blue/bookings/b1", b.with(code), 200, b.json())
	db.nextCommits(store.Failed, store.Failed, store.Failed, store.Failed)
	check("PUT", "/rooms/blue/bookings/b2", reservation{"b2", 2, 3, "x"}.with(code), 503, tryAgain)
	db.nextCommits(store.Failed, store.Failed, store.Failed, store.Failed)
	check("DELETE", "/rooms/blue/bookings/b1", `{"secret": "`+code+`"}`, 503, tryAgain)
	check("GET", "/rooms/blue/bookings", "", 200, `{"bookings":[`+b.json()+`]}`)
	db.nextCommits(store.Unknown)
	go send("DELETE", "/rooms/blue/bookings/b1", `{"secret": "`+code+`"}`)
	<-stopped
	db.nextCommits(store.Unknown)
	go send("PUT", "/rooms/blue/bookings/b3", reservation{"b3", 3, 4, "x"}.with(code))
	<-stopped
}

// The database has no secret of a client.
func TestSecretsAreNotKept(t *testing.T) {
	db, _, send := start(t, unexpected(t))
	check := checker(t, send)
	b := reservation{"b1", 1, 2, "x"}
	check("PUT", "/rooms/blue/bookings/b1", b.with(code), 200, b.json())
	for _, table := range []string{"bookings", "calendar", "calendar/room/blue"} {
		rows, err := db.List(table, "", 10)
		if err != nil || len(rows) != 1 || strings.Contains(rows[0].Value, code) {
			t.Errorf("%s has %v", table, rows)
		}
	}
}

// The tables have the rows that the comment of the package says, as package kv/rows writes them.
func TestTables(t *testing.T) {
	db, _, send := start(t, unexpected(t))
	check := checker(t, send)
	b1 := reservation{"b1", 900, 1000, "Anna B."}
	b2 := reservation{"b2", 5, 7, ""}
	check("PUT", "/rooms/blue/bookings/b1", b1.with(code), 200, b1.json())
	check("PUT", "/rooms/blue/bookings/b2", b2.with(code), 200, b2.json())
	check("PUT", "/rooms/red/bookings/b1", b1.with(code), 200, b1.json())
	check("DELETE", "/rooms/blue/bookings/b2", `{"secret": "`+code+`"}`, 200, cancelled)
	digest := "64:" + secret.Digest(code)
	want := map[string][]store.Row{
		"bookings": {
			{Key: "blue/b1", Value: "4:blue2:b13:9004:10007:Anna B." + digest + "1:0"},
			{Key: "blue/b2", Value: "4:blue2:b21:51:70:" + digest + "1:1"},
			{Key: "red/b1", Value: "3:red2:b13:9004:10007:Anna B." + digest + "1:0"},
		},
		"calendar": {
			{Key: "blue/10000000000001000", Value: "4:blue2:b13:9004:10007:Anna B."},
			{Key: "red/10000000000001000", Value: "3:red2:b13:9004:10007:Anna B."},
		},
		"calendar/room/blue": {{Key: "blue/10000000000001000", Value: "4:blue2:b13:9004:10007:Anna B."}},
		"calendar/room/red":  {{Key: "red/10000000000001000", Value: "3:red2:b13:9004:10007:Anna B."}},
		"rooms":              nil,
	}
	for table, rows := range want {
		if got, err := db.List(table, "", 10); err != nil || !slices.Equal(got, rows) {
			t.Errorf("%s has %v, %v, want %v", table, got, err, rows)
		}
	}
}

// Many clients book and cancel in one room at the same time, and others read along. No two bookings that were made and
// not cancelled overlap, and no page has two that do.
func TestConcurrent(t *testing.T) {
	_, _, send := start(t, unexpected(t))
	// all reads the bookings page by page, and checks that they are in order. Those of one page do not overlap.
	all := func() map[string]reservation {
		got := map[string]reservation{}
		for after := 0; ; {
			status, body := send("GET", fmt.Sprint("/rooms/blue/bookings?limit=5&after=", after), "")
			var page struct{ Bookings []reservation }
			if err := json.Unmarshal([]byte(body), &page); status != 200 || err != nil {
				t.Errorf("%d %s %v", status, body, err)
				return got
			}
			for i, b := range page.Bookings {
				if b.End <= after || i > 0 && b.Start < after {
					t.Errorf("%v comes after the time %d", b, after)
				}
				got[b.ID] = b
				after = b.End
			}
			if len(page.Bookings) < 5 {
				return got
			}
		}
	}
	var writers, readers sync.WaitGroup
	var made sync.Map // the bookings that clients were told are made, and that they have not tried to cancel
	ended := make(chan bool)
	for g := range 6 {
		writers.Go(func() {
			for i := range 80 {
				begin := (g*37 + i*53) % 300
				b := reservation{fmt.Sprintf("b%d-%d", g, i), begin, begin + 1 + i%9, "x"}
				path := "/rooms/blue/bookings/" + b.ID
				status, body := send("PUT", path, b.with(code))
				if status != 200 {
					if body != taken && body != tryAgain {
						t.Errorf("%v: %d %s", b, status, body)
					}
					continue
				}
				if i%2 == 0 {
					made.Store(b.ID, b)
					if got := all(); got[b.ID] != b {
						t.Errorf("%v was made, and the list has %v", b, got[b.ID])
					}
				} else if status, body := send("DELETE", path, `{"secret": "`+code+`"}`); status == 200 {
					if got, here := all()[b.ID]; here {
						t.Errorf("%v was cancelled, and the list has it", got)
					}
				} else if status != 503 {
					t.Errorf("%v: %d %s", b, status, body)
				}
			}
		})
	}
	for range 2 {
		readers.Go(func() {
			for {
				select {
				case <-ended:
					return
				default:
					all()
				}
			}
		})
	}
	writers.Wait()
	close(ended)
	readers.Wait()
	count := 0
	at := map[int]string{} // who has the room at a time
	made.Range(func(_, value any) bool {
		count++
		b := value.(reservation)
		for time := b.Start; time < b.End; time++ {
			if at[time] != "" {
				t.Errorf("%s and %s have the room at %d", at[time], b.ID, time)
			}
			at[time] = b.ID
		}
		return true
	})
	if count < 10 {
		t.Errorf("only %d bookings were made", count)
	}
}
