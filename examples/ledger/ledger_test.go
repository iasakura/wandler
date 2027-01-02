package ledger_test

import (
	"encoding/json"
	"fmt"
	"io"
	"net"
	"net/http"
	"strings"
	"sync"
	"testing"

	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/examples/ledger"
	"github.com/iasakura/wandler/kv"
	"github.com/iasakura/wandler/kv/store"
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

// start starts a server on a new database, where alice has 100, bob has 50 and carol has 0.
func start(t *testing.T, stop func()) (*flaky, *wandler.Health, send) {
	t.Helper()
	db := &flaky{Memory: store.NewMemory()}
	db.Set("accounts", "alice", "100 0")
	db.Set("accounts", "bob", "50 0")
	db.Set("accounts", "carol", "0 0")
	kv.Use(db)
	health := wandler.NewHealth()
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	go wandler.Serve(tcp.AddListener(l), ledger.New(stop, health), wandler.Config{})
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
	badTransfer  = `{"error":"the body must be a JSON object with from, to and amount"}`
	badPage      = `{"error":"after and limit must be numbers, and limit from 1 to 1000"}`
	conflict     = `{"error":"another transfer has this ID"}`
	missing      = `{"error":"there is no such account"}`
	insufficient = `{"error":"the balance is less than the amount"}`
	tryAgain     = `{"error":"try again"}`
)

func TestLedger(t *testing.T) {
	_, health, send := start(t, unexpected(t))
	check := checker(t, send)
	check("GET", "/accounts/alice", "", 200, `{"balance":100}`)
	check("GET", "/accounts/alice/entries", "", 200, `{"balance":100,"entries":[]}`)
	check("GET", "/total", "", 200, `{"total":150}`)

	const t1 = `{"id":"t1","from":"alice","to":"bob","amount":30}`
	for range 3 {
		check("PUT", "/transfers/t1", `{"from": "alice", "to": "bob", "amount": 30, "why": "rent"}`, 200, t1)
	}
	check("PUT", "/transfers/t1", `{"from": "alice", "to": "bob", "amount": 31}`, 409, conflict)
	check("PUT", "/transfers/t1", `{"from": "alice", "to": "carol", "amount": 30}`, 409, conflict)
	check("PUT", "/transfers/t2", `{"from": "alice", "to": "bob", "amount": 71}`, 402, insufficient)
	check("PUT", "/transfers/t2", `{"from": "alice", "to": "dave", "amount": 1}`, 404, missing)
	check("PUT", "/transfers/t2", `{"from": "dave", "to": "alice", "amount": 1}`, 404, missing)
	check("GET", "/accounts/alice", "", 200, `{"balance":70}`)
	check("GET", "/accounts/bob", "", 200, `{"balance":80}`)
	check("GET", "/accounts/dave", "", 404, missing)
	check("GET", "/accounts/dave/entries", "", 404, missing)

	const t2 = `{"id":"t2","from":"bob","to":"alice","amount":80}`
	check("PUT", "/transfers/t2", `{"from": "bob", "to": "alice", "amount": 80}`, 200, t2)
	check("GET", "/accounts/bob", "", 200, `{"balance":0}`)
	check("GET", "/total", "", 200, `{"total":150}`)
	const e1, e2 = `{"number":1,"transfer":` + t1 + `}`, `{"number":2,"transfer":` + t2 + `}`
	check("GET", "/accounts/alice/entries", "", 200, `{"balance":150,"entries":[`+e1+`,`+e2+`]}`)
	check("GET", "/accounts/bob/entries?limit=1", "", 200, `{"balance":0,"entries":[`+e1+`]}`)
	check("GET", "/accounts/bob/entries?limit=1&after=1", "", 200, `{"balance":0,"entries":[`+e2+`]}`)
	check("GET", "/accounts/bob/entries?limit=1&after=2", "", 200, `{"balance":0,"entries":[]}`)
	check("GET", "/accounts/bob/entries?after=10000000000000000", "", 200, `{"balance":0,"entries":[]}`)
	check("GET", "/accounts/carol/entries?other=1", "", 200, `{"balance":0,"entries":[]}`)
	for _, query := range []string{"limit=0", "limit=1001", "limit=", "limit=x", "limit=1&limit=1", "after=",
		"after=-1", "after=10000000000000001", "after=1&after=2"} {
		check("GET", "/accounts/bob/entries?"+query, "", 400, badPage)
	}

	check("GET", "/health", "", 200, `{"healthy":true}`)
	health.Stop()
	check("GET", "/health", "", 503, tryAgain)
	check("GET", "/total", "", 200, `{"total":150}`)
}

func TestBadTransfers(t *testing.T) {
	_, _, send := start(t, unexpected(t))
	check := checker(t, send)
	for _, body := range []string{``, `[]`, `{"from": "alice", "to": "bob"}`, `{"from": "alice", "to": "bob", "amount": "5"}`,
		`{"from": "alice", "to": "bob", "amount": 0}`, `{"from": "alice", "to": "bob", "amount": -5}`,
		`{"from": "alice", "to": "bob", "amount": 1.5}`, `{"from": "alice", "to": "bob", "amount": 9223372036854775808}`,
		`{"from": "alice", "to": "alice", "amount": 5}`, `{"from": "", "to": "bob", "amount": 5}`,
		`{"from": "alice", "to": "b b", "amount": 5}`, `{"from": "alice", "to": "é", "amount": 5}`} {
		check("PUT", "/transfers/t1", body, 400, badTransfer)
	}
	good := `{"from": "alice", "to": "bob", "amount": 5}`
	check("PUT", "/transfers/a%20b", good, 400, badTransfer)
	check("PUT", "/transfers/"+strings.Repeat("a", 65), good, 400, badTransfer)
	check("PUT", "/transfers/"+strings.Repeat("a", 64), good, 200,
		`{"id":"`+strings.Repeat("a", 64)+`","from":"alice","to":"bob","amount":5}`)
	check("PUT", "/transfers/t1", `{"from": "alice", "to": "bob", "amount": 9223372036854775807}`, 402, insufficient)
}

// A transfer is tried again if its transaction fails, and the server stops if nobody knows what became of it.
func TestFailures(t *testing.T) {
	stopped := make(chan bool)
	db, _, send := start(t, func() { stopped <- true; select {} })
	check := checker(t, send)
	good := `{"from": "alice", "to": "bob", "amount": 5}`
	db.nextCommits(store.Failed, store.Failed, store.Failed)
	check("PUT", "/transfers/t1", good, 200, `{"id":"t1","from":"alice","to":"bob","amount":5}`)
	db.nextCommits(store.Failed, store.Failed, store.Failed, store.Failed)
	check("PUT", "/transfers/t2", good, 503, tryAgain)
	check("GET", "/accounts/alice", "", 200, `{"balance":95}`)
	db.nextCommits(store.Unknown)
	go send("PUT", "/transfers/t3", good)
	<-stopped
}

// The total reads all accounts, also if they are many.
func TestTotalOfMany(t *testing.T) {
	for _, accounts := range []int{0, 499, 500, 501, 1000, 1234} {
		db, _, send := start(t, unexpected(t))
		for i := range accounts {
			db.Set("accounts", fmt.Sprint("x", i), "2 0")
		}
		checker(t, send)("GET", "/total", "", 200, fmt.Sprintf(`{"total":%d}`, 150+2*accounts))
	}
}

type entry struct {
	Number   int
	Transfer struct {
		ID, From, To string
		Amount       int
	}
}

// Many clients move money at the same time, and others read along. All that the package promises holds.
func TestConcurrent(t *testing.T) {
	_, _, send := start(t, unexpected(t))
	names := []string{"alice", "bob", "carol"}
	first := map[string]int{"alice": 100, "bob": 50, "carol": 0}
	var writers, readers sync.WaitGroup
	var done sync.Map
	ended := make(chan bool)
	for g := range 6 {
		writers.Go(func() {
			for i := range 100 {
				from, to := names[(g+i)%3], names[(g+i+1+i%2)%3]
				id := fmt.Sprintf("t%d-%d", g%3, i) // two clients send each
				status, _ := send("PUT", "/transfers/"+id, fmt.Sprintf(`{"from":%q,"to":%q,"amount":%d}`, from, to, i%40+1))
				if status == 200 {
					done.Store(id, true)
				}
			}
		})
	}
	// statement reads all entries of an account, and checks that they add up to the balance of the last page.
	statement := func(name string) map[string]bool {
		ids := map[string]bool{}
		sum := first[name]
		for after := 0; ; {
			status, body := send("GET", fmt.Sprintf("/accounts/%s/entries?limit=7&after=%d", name, after), "")
			var page struct {
				Balance int
				Entries []entry
			}
			if err := json.Unmarshal([]byte(body), &page); status != 200 || err != nil || page.Balance < 0 {
				t.Errorf("%s: %d %s %v", name, status, body, err)
				return ids
			}
			for _, e := range page.Entries {
				after++
				if e.Number != after || ids[e.Transfer.ID] || e.Transfer.From != name && e.Transfer.To != name {
					t.Errorf("%s: the entry %d is %+v", name, after, e)
				}
				ids[e.Transfer.ID] = true
				if e.Transfer.To == name {
					sum += e.Transfer.Amount
				} else {
					sum -= e.Transfer.Amount
				}
			}
			if len(page.Entries) < 7 {
				if sum != page.Balance {
					t.Errorf("%s: the entries add up to %d, and the balance is %d", name, sum, page.Balance)
				}
				return ids
			}
		}
	}
	for _, name := range names {
		readers.Go(func() {
			for {
				select {
				case <-ended:
					return
				default:
				}
				if status, body := send("GET", "/total", ""); status != 200 || body != `{"total":150}` {
					t.Errorf("total: %d %s", status, body)
				}
				statement(name)
			}
		})
	}
	writers.Wait()
	close(ended)
	readers.Wait()
	count := map[string]int{}
	for _, name := range names {
		for id := range statement(name) {
			count[id]++
		}
	}
	transfers := 0
	done.Range(func(id, _ any) bool {
		transfers++
		if count[id.(string)] != 2 {
			t.Errorf("%s is in %d statements", id, count[id.(string)])
		}
		return true
	})
	if transfers == 0 || len(count) != transfers {
		t.Errorf("%d transfers are done, and the statements have %d", transfers, len(count))
	}
}
