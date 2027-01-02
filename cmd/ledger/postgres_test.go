//go:build pgx

package main

import (
	"database/sql"
	"encoding/json"
	"fmt"
	"io"
	"math/rand/v2"
	"net"
	"net/http"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"sync"
	"testing"
	"time"
)

// This test runs two processes on one real PostgreSQL, which WANDLER_PG_DSN names. Clients move money and read
// while the processes are killed and lose their connections to the database, and check what
// Wandler/Examples/LedgerGuarantees.lean promises them. The test makes a table of its own and drops it at the end:
//
//	WANDLER_PG_DSN=postgres://localhost/postgres go test -tags pgx ./cmd/ledger

// A node is a server process that is started again whenever it ends.
type node struct {
	address string
	mu      sync.Mutex
	process *os.Process // the one that runs
	starts  int
	stopped bool
}

// startNode starts a node that runs program. At the end of the test it stops it for good.
func startNode(t *testing.T, name, program string, args ...string) *node {
	t.Helper()
	n := &node{address: freeAddress(t)}
	done := make(chan bool)
	go func() {
		defer close(done)
		for {
			n.mu.Lock()
			if n.stopped {
				n.mu.Unlock()
				return
			}
			c := exec.Command(program, append(args, "-listen", n.address)...)
			c.Env = append(os.Environ(), "PGAPPNAME="+name)
			c.Stderr = t.Output()
			if err := c.Start(); err != nil {
				n.mu.Unlock()
				t.Error(err)
				return
			}
			n.process = c.Process
			n.starts++
			n.mu.Unlock()
			c.Wait()
		}
	}()
	t.Cleanup(func() {
		n.mu.Lock()
		n.stopped = true
		if n.process != nil {
			n.process.Kill()
		}
		n.mu.Unlock()
		<-done
	})
	for end := time.Now().Add(20 * time.Second); ; time.Sleep(20 * time.Millisecond) {
		c, err := net.Dial("tcp", n.address)
		if err == nil {
			c.Close()
			return n
		}
		if time.Now().After(end) {
			t.Fatalf("%s does not listen: %v", name, err)
		}
	}
}

// kill ends the process as kill -9 does.
func (n *node) kill() {
	n.mu.Lock()
	defer n.mu.Unlock()
	n.process.Kill()
}

func (n *node) startCount() int {
	n.mu.Lock()
	defer n.mu.Unlock()
	return n.starts
}

func freeAddress(t *testing.T) string {
	t.Helper()
	for range 100 {
		address := fmt.Sprint("127.0.0.1:", 20000+rand.N(10000))
		l, err := net.Listen("tcp", address)
		if err == nil {
			l.Close()
			return address
		}
	}
	t.Fatal("no free port")
	return ""
}

var client = &http.Client{Timeout: 20 * time.Second, Transport: &http.Transport{DisableKeepAlives: true}}

// until sends a request to the nodes in turn, until one gives an answer other than 503.
func until(t *testing.T, nodes []*node, method, path, body string) (int, string) {
	t.Helper()
	end := time.Now().Add(60 * time.Second)
	for i := 0; time.Now().Before(end); i++ {
		r, err := http.NewRequest(method, "http://"+nodes[i%len(nodes)].address+path, strings.NewReader(body))
		if err != nil {
			t.Error(err)
			return 0, ""
		}
		r.Header.Set("Content-Type", "application/json")
		if response, err := client.Do(r); err == nil {
			answer, err := io.ReadAll(response.Body)
			response.Body.Close()
			if err == nil && response.StatusCode != 503 {
				return response.StatusCode, string(answer)
			}
		}
		time.Sleep(rand.N(20 * time.Millisecond))
	}
	t.Errorf("%s %s: no answer", method, path)
	return 0, ""
}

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
func readAll(t *testing.T, nodes []*node, name string, first int64) map[string]transfer {
	t.Helper()
	const limit = 7
	got := map[string]transfer{}
	sum, after := first, 0
	for {
		path := fmt.Sprintf("/accounts/%s/entries?after=%d&limit=%d", name, after, limit)
		status, answer := until(t, []*node{nodes[after%2], nodes[1-after%2]}, "GET", path, "")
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
	dsn := os.Getenv("WANDLER_PG_DSN")
	if dsn == "" {
		t.Skip("WANDLER_PG_DSN is not set")
	}
	program := filepath.Join(t.TempDir(), "ledger")
	if out, err := exec.Command("go", "build", "-tags", "pgx", "-o", program, ".").CombinedOutput(); err != nil {
		t.Fatalf("%v: %s", err, out)
	}
	db, err := sql.Open("pgx", dsn)
	if err != nil {
		t.Fatal(err)
	}
	table := fmt.Sprintf("ledger_test_%d", time.Now().UnixNano())
	if _, err := db.Exec("CREATE TABLE " + table +
		" (tab BYTEA NOT NULL, k BYTEA NOT NULL, v BYTEA NOT NULL, PRIMARY KEY (tab, k))"); err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() {
		db.Exec("DROP TABLE " + table)
		db.Close()
	})
	names := []string{"alice", "bob", "carol", "dave"}
	const first, money = 100, `{"total":400}`
	for _, name := range names {
		if _, err := db.Exec("INSERT INTO "+table+" VALUES ('accounts', $1, $2)",
			[]byte(name), []byte(fmt.Sprint(first, " 0"))); err != nil {
			t.Fatal(err)
		}
	}
	// The names of the connections to the database are those of the nodes.
	args := []string{"-driver", "pgx", "-dsn", dsn, "-table", table, "-postgres"}
	both := []*node{startNode(t, table+"a", program, args...), startNode(t, table+"b", program, args...)}

	stop := make(chan bool)
	var chaos, readers, writers sync.WaitGroup
	chaos.Go(func() {
		for i := 0; ; i++ {
			select {
			case <-stop:
				return
			case <-time.After(40 * time.Millisecond):
			}
			if i%10 == 9 {
				both[i/10%2].kill()
				continue
			}
			db.Exec(`SELECT pg_terminate_backend(pid) FROM pg_stat_activity
				WHERE application_name LIKE $1 AND backend_xid IS NOT NULL`, table+"%")
		}
	})
	readers.Go(func() {
		for {
			select {
			case <-stop:
				return
			default:
			}
			if status, answer := until(t, both, "GET", "/total", ""); status != 200 || answer != money {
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
			nodes := []*node{both[c%2], both[1-c%2]}
			for i := range transfers {
				from := (c/2 + i) % len(names)
				x := transfer{fmt.Sprint("t", c/2, "-", i), names[from], names[(from+1+i%3)%len(names)], int64(1 + i*7%60)}
				body := fmt.Sprintf(`{"from":%q,"to":%q,"amount":%d}`, x.From, x.To, x.Amount)
				status, answer := until(t, nodes, "PUT", "/transfers/"+x.ID, body)
				if status == 200 {
					done[c][x.ID] = x
				} else if status != 402 {
					t.Errorf("%v: %d %s", x, status, answer)
				}
				if i%20 == 19 {
					got := readAll(t, nodes, x.From, first)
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
	if status, answer := until(t, both, "GET", "/total", ""); status != 200 || answer != money {
		t.Errorf("at the end the total is %d %s", status, answer)
	}
	starts := both[0].startCount() + both[1].startCount()
	if len(listed) < transfers/2 || starts < 4 {
		t.Errorf("too little happened: %d transfers, and %d starts of the nodes", len(listed), starts)
	}
	t.Logf("%d transfers; the nodes were started %d times", len(listed), starts)
}
