//go:build pgx

package main

import (
	"database/sql"
	"fmt"
	"io"
	"maps"
	"math/rand/v2"
	"net"
	"net/http"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"sync"
	"syscall"
	"testing"
	"time"
)

// This test runs two processes on one real PostgreSQL, which WANDLER_PG_DSN names, and cmd/provider on
// localhost:8081. At first one process runs cmd/shopv1, the first version of this program, and the other
// this one. Then the first is updated, and both run this one. The test makes a table of its own and drops
// it at the end:
//
//	WANDLER_PG_DSN=postgres://localhost/postgres go test -tags pgx ./cmd/shop

// A node is a server process that is started again whenever it ends.
type node struct {
	address string
	mu      sync.Mutex
	command []string    // what it runs when it is started
	process *os.Process // the one that runs
	starts  int
	stopped bool
}

// startNode starts a node at address that runs command. At the end of the test it stops it for good.
func startNode(t *testing.T, name string, address string, command []string) *node {
	t.Helper()
	n := &node{address: address, command: command}
	done := make(chan bool)
	go func() {
		defer close(done)
		for {
			n.mu.Lock()
			if n.stopped {
				n.mu.Unlock()
				return
			}
			c := exec.Command(n.command[0], n.command[1:]...)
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
		n.process.Kill()
		n.mu.Unlock()
		<-done
	})
	await(t, name, func() bool { return dials(n.address) })
	return n
}

// freeAddress returns an address that nobody listens on. Its port is not one of those that the operating
// system gives to outgoing connections: one of them could take it while the node is down.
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

// kill ends the process as kill -9 does.
func (n *node) kill() {
	n.mu.Lock()
	defer n.mu.Unlock()
	n.process.Kill()
}

// replace asks the process to end, and waits until a new one answers.
func (n *node) replace(t *testing.T) {
	t.Helper()
	starts := n.startCount()
	n.mu.Lock()
	n.process.Signal(syscall.SIGTERM)
	n.mu.Unlock()
	await(t, "the new process", func() bool { return n.startCount() > starts && dials(n.address) })
}

// update ends the process, and the node runs command from then on.
func (n *node) update(command []string) {
	n.mu.Lock()
	defer n.mu.Unlock()
	n.command = command
	n.process.Kill()
}

func (n *node) startCount() int {
	n.mu.Lock()
	defer n.mu.Unlock()
	return n.starts
}

func dials(address string) bool {
	c, err := net.Dial("tcp", address)
	if err != nil {
		return false
	}
	c.Close()
	return true
}

func await(t *testing.T, what string, done func() bool) {
	t.Helper()
	for end := time.Now().Add(20 * time.Second); !done(); time.Sleep(20 * time.Millisecond) {
		if time.Now().After(end) {
			t.Fatalf("waited too long for %s", what)
		}
	}
}

var client = &http.Client{Timeout: 20 * time.Second, Transport: &http.Transport{DisableKeepAlives: true}}

// send sends a request to n. The status is 0 if there is no answer.
func send(n *node, method, path, token, body string) (status int, answer string, cookie string) {
	r, err := http.NewRequest(method, "http://"+n.address+path, strings.NewReader(body))
	if err != nil {
		panic(err)
	}
	if token != "" {
		r.AddCookie(&http.Cookie{Name: "token", Value: token})
	}
	resp, err := client.Do(r)
	if err != nil {
		return 0, "", ""
	}
	defer resp.Body.Close()
	got, err := io.ReadAll(resp.Body)
	if err != nil {
		return 0, "", ""
	}
	for _, c := range resp.Cookies() {
		if c.Name == "token" {
			cookie = c.Value
		}
	}
	return resp.StatusCode, string(got), cookie
}

// until sends a request to the nodes in turn, until one gives an answer that settles it.
func until(t *testing.T, nodes []*node, method, path, token, body string) (int, string, string) {
	t.Helper()
	end := time.Now().Add(60 * time.Second)
	for i := 0; time.Now().Before(end); i++ {
		status, answer, cookie := send(nodes[i%len(nodes)], method, path, token, body)
		if status != 0 && status != 202 && status != 503 {
			return status, answer, cookie
		}
		time.Sleep(rand.N(20 * time.Millisecond))
	}
	t.Errorf("%s %s: no answer that settles it", method, path)
	return 0, "", ""
}

func TestPostgres(t *testing.T) {
	dsn := os.Getenv("WANDLER_PG_DSN")
	if dsn == "" {
		t.Skip("WANDLER_PG_DSN is not set")
	}
	if dials("localhost:8081") {
		t.Fatal("localhost:8081 is in use, and this test needs it for the provider")
	}
	dir := t.TempDir()
	programs := map[string][]string{
		"shop": {"-tags", "pgx", "."}, "shopv1": {"-tags", "pgx", "../shopv1"}, "provider": {"../provider"},
		"balance": {"../balance"},
	}
	for name, args := range programs {
		build := exec.Command("go", append([]string{"build", "-o", filepath.Join(dir, name)}, args...)...)
		if out, err := build.CombinedOutput(); err != nil {
			t.Fatalf("%v: %s", err, out)
		}
	}

	db, err := sql.Open("pgx", dsn)
	if err != nil {
		t.Fatal(err)
	}
	defer db.Close()
	table := fmt.Sprintf("shop_test_%d", time.Now().UnixNano())
	if _, err := db.Exec("CREATE TABLE " + table +
		" (tab BYTEA NOT NULL, k BYTEA NOT NULL, v BYTEA NOT NULL, PRIMARY KEY (tab, k))"); err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() {
		db, err := sql.Open("pgx", dsn)
		if err == nil {
			db.Exec("DROP TABLE " + table)
			db.Close()
		}
	})
	for user, tenant := range map[string]string{"alice": "north", "carol": "south", "erin": "east"} {
		for in, value := range map[string]string{"passwords": user + "-secret", "tenants": tenant} {
			if _, err := db.Exec("INSERT INTO "+table+" VALUES ($1, $2, $3)",
				[]byte(in), []byte(user), []byte(value)); err != nil {
				t.Fatal(err)
			}
		}
	}

	record := filepath.Join(dir, "record")
	startProvider := func() (stop func()) {
		provider := exec.Command(filepath.Join(dir, "provider"), "-record", record, "-delay", "2s")
		provider.Stderr = t.Output()
		if err := provider.Start(); err != nil {
			t.Fatal(err)
		}
		await(t, "the provider", func() bool { return dials("localhost:8081") })
		return func() { provider.Process.Kill(); provider.Wait() }
	}
	stopProvider := startProvider()
	defer func() { stopProvider() }()
	recorded := func(line string) int {
		got, _ := os.ReadFile(record)
		return strings.Count(string(got), line+"\n")
	}

	old := func(address string) []string {
		return []string{filepath.Join(dir, "shopv1"), "-listen", address,
			"-driver", "pgx", "-dsn", dsn, "-table", table, "-postgres"}
	}
	current := func(address string, more ...string) []string {
		return append([]string{filepath.Join(dir, "shop"), "-listen=" + address, "-provider=localhost:8081",
			"-driver=pgx", "-dsn=" + dsn, "-table=" + table, "-postgres=true", "-drain=500ms"}, more...)
	}
	const byRequestsOnly = "-asking=0" // the orders wait until somebody sends the PUT again
	// The names of the connections to the database are those of the nodes.
	address, address2 := freeAddress(t), freeAddress(t)
	first := startNode(t, table+"a", address, old(address))
	second := startNode(t, table+"b", address2, current(address2, byRequestsOnly))
	both := []*node{first, second}

	t.Run("two nodes", func(t *testing.T) {
		_, _, alice := until(t, both, "POST", "/login/alice", "", "alice-secret")
		_, _, carol := until(t, both, "POST", "/login/carol", "", "carol-secret")
		for _, c := range []struct {
			at                        *node
			method, path, token, body string
			status                    int
			answer                    string
		}{
			{second, "PUT", "/orders/k1", alice, "100", 200, "paid\n"},
			{first, "GET", "/orders/k1", alice, "", 200, "paid 100\n"},
			{first, "PUT", "/orders/k1", alice, "100", 200, "paid\n"},
			{first, "PUT", "/orders/k1", alice, "200", 409, "Conflict\n"},
			{first, "GET", "/orders/k1", carol, "", 404, "Not Found\n"},
			{first, "PUT", "/orders/k2", alice, "101", 402, "declined\n"},
			{second, "GET", "/orders/k2", alice, "", 200, "declined 101\n"},
			{second, "PUT", "/orders/k3", alice, "102", 202, "pending\n"},
			{first, "GET", "/orders/k3", alice, "", 200, "placed 102\n"},
			{first, "PUT", "/orders/k3", alice, "102", 200, "paid\n"},
			{second, "POST", "/logout", alice, "", 200, "Logged out\n"},
			{first, "GET", "/orders/k1", alice, "", 403, "Forbidden\n"},
		} {
			if status, answer, _ := send(c.at, c.method, c.path, c.token, c.body); status != c.status || answer != c.answer {
				t.Errorf("%s %s: %d %q, not %d %q", c.method, c.path, status, answer, c.status, c.answer)
			}
		}
		if n := recorded("charged north k3 102"); n != 1 {
			t.Errorf("k3 was charged %d times", n)
		}
	})

	// A node dies after the provider has charged the order and before it has answered.
	// The first node is updated while it waits for the provider. Its order is charged once, and what it has
	// answered before holds in the new version.
	t.Run("update", func(t *testing.T) {
		_, _, alice := until(t, both, "POST", "/login/alice", "", "alice-secret")
		lost := make(chan int)
		go func() {
			status, _, _ := send(first, "PUT", "/orders/update", alice, "104")
			lost <- status
		}()
		await(t, "the charge", func() bool { return recorded("charged north update 104") == 1 })
		starts := first.startCount()
		first.update(current(first.address, byRequestsOnly))
		if status := <-lost; status != 0 {
			t.Errorf("the process that was stopped answered %d", status)
		}
		await(t, "the new version", func() bool { return first.startCount() > starts && dials(first.address) })
		for _, c := range []struct{ method, key, body, want string }{
			{"GET", "update", "", "placed 104\n"}, {"PUT", "update", "104", "paid\n"}, {"GET", "k1", "", "paid 100\n"},
		} {
			if _, answer, _ := until(t, both[:1], c.method, "/orders/"+c.key, alice, c.body); answer != c.want {
				t.Errorf("after the update: %s %s: %q, not %q", c.method, c.key, answer, c.want)
			}
		}
		if n := recorded("charged north update 104"); n != 1 {
			t.Errorf("the order was charged %d times", n)
		}
	})

	t.Run("killed while it waits", func(t *testing.T) {
		_, _, alice := until(t, both, "POST", "/login/alice", "", "alice-secret")
		lost := make(chan int)
		go func() {
			status, _, _ := send(second, "PUT", "/orders/late", alice, "104")
			lost <- status
		}()
		await(t, "the charge", func() bool { return recorded("charged north late 104") == 1 })
		starts := second.startCount()
		second.kill()
		if status := <-lost; status != 0 {
			t.Errorf("the node that was killed answered %d", status)
		}
		if status, answer, _ := send(first, "GET", "/orders/late", alice, ""); answer != "placed 104\n" {
			t.Errorf("after the crash: %d %q", status, answer)
		}
		await(t, "the restart", func() bool { return second.startCount() > starts && dials(second.address) })
		if status, answer, _ := until(t, both[1:], "PUT", "/orders/late", alice, "104"); status != 200 || answer != "paid\n" {
			t.Errorf("after the restart: %d %q", status, answer)
		}
		if n := recorded("charged north late 104"); n != 1 {
			t.Errorf("the order was charged %d times", n)
		}
	})

	// An order is placed while there is no provider. Then both nodes are killed. When all run again, the order is
	// charged and settled, and nobody has sent the PUT again.
	t.Run("nobody asks again", func(t *testing.T) {
		_, _, alice := until(t, both, "POST", "/login/alice", "", "alice-secret")
		stopProvider()
		if status, answer, _ := send(second, "PUT", "/orders/waits", alice, "100"); status != 202 || answer != "pending\n" {
			t.Errorf("without a provider: %d %q", status, answer)
		}
		starts := first.startCount() + second.startCount()
		for _, n := range both {
			n.update(current(n.address, "-interval=100ms"))
		}
		await(t, "the restart", func() bool {
			return first.startCount()+second.startCount() == starts+2 && dials(first.address) && dials(second.address)
		})
		if _, answer, _ := until(t, both, "GET", "/orders/waits", alice, ""); answer != "placed 100\n" {
			t.Errorf("without a provider: %q", answer)
		}
		stopProvider = startProvider()
		await(t, "the outcome", func() bool {
			_, answer, _ := until(t, both, "GET", "/orders/waits", alice, "")
			return answer == "paid 100\n"
		})
		if n := recorded("charged north waits 100"); n != 1 {
			t.Errorf("the order was charged %d times", n)
		}
	})

	// Clients send the same orders at once to both nodes. All the while, nodes are killed and lose
	// their connections to the database in the middle of a transaction, after which they may have to
	// stop because they do not know whether it was committed.
	t.Run("everything fails", func(t *testing.T) {
		const clients, orders = 4, 100
		startsBefore := first.startCount() + second.startCount()
		stop := make(chan bool)
		var chaos, wg sync.WaitGroup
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
		answers := [clients]map[string]string{}
		for c := range clients {
			answers[c] = map[string]string{}
			wg.Go(func() {
				nodes := []*node{both[c%2], both[1-c%2]}
				_, _, token := until(t, nodes, "POST", "/login/alice", "", "alice-secret")
				for o := range orders {
					key := fmt.Sprint("chaos-", o)
					status, answer, _ := until(t, nodes, "PUT", "/orders/"+key, token, fmt.Sprint(100*o+o%5))
					answers[c][key] = fmt.Sprint(status, " ", answer)
				}
			})
		}
		wg.Wait()
		close(stop)
		chaos.Wait()
		for c := range clients {
			if !maps.Equal(answers[c], answers[0]) {
				t.Errorf("two clients got different answers: %q, %q", answers[c], answers[0])
			}
		}
		for o := range orders {
			want := "200 paid\n"
			if o%5 == 1 {
				want = "402 declined\n"
			}
			if got := answers[0][fmt.Sprint("chaos-", o)]; got != want {
				t.Errorf("order %d: %q, not %q", o, got, want)
			}
		}
		t.Logf("the nodes were started %d times", first.startCount()+second.startCount()-startsBefore)
	})

	// The nodes are replaced one after the other while a load balancer sends them orders. Each request
	// gets a response: cmd/balance fails if not.
	t.Run("replaced one after the other", func(t *testing.T) {
		balance := exec.Command(filepath.Join(dir, "balance"), "-login", "erin:erin-secret", first.address, second.address)
		var out strings.Builder
		balance.Stdout, balance.Stderr = &out, t.Output()
		if err := balance.Start(); err != nil {
			t.Fatal(err)
		}
		defer balance.Process.Kill()
		time.Sleep(500 * time.Millisecond)
		for range 2 {
			for _, n := range both {
				n.replace(t)
				time.Sleep(500 * time.Millisecond) // the load balancer sees it
			}
		}
		balance.Process.Signal(syscall.SIGTERM)
		if err := balance.Wait(); err != nil {
			t.Error(err)
		}
		t.Log(out.String())
	})

	// After a while no order waits, although cmd/balance does not send a PUT again until it is settled. The database
	// and the provider agree on every order.
	await(t, "the last orders", func() bool {
		waiting := -1
		db.QueryRow("SELECT count(*) FROM " + table + " WHERE tab = 'unsettled'").Scan(&waiting)
		return waiting == 0
	})
	rows, err := db.Query("SELECT substr(a.tab, 9), a.k, a.v, s.v FROM " + table + " a JOIN " + table +
		" s ON s.tab = 'states/' || substr(a.tab, 9) AND s.k = a.k WHERE substr(a.tab, 1, 8) = 'amounts/'")
	if err != nil {
		t.Fatal(err)
	}
	defer rows.Close()
	checked := 0
	for rows.Next() {
		var tenant, key, amount, state []byte
		if err := rows.Scan(&tenant, &key, &amount, &state); err != nil {
			t.Fatal(err)
		}
		if string(tenant) != "east" {
			checked++
		}
		order := fmt.Sprintf("%s %s %s", tenant, key, amount)
		want := map[string]int{"paid": 1, "declined": 0}[string(state)]
		if got := recorded("charged " + order); got != want || string(state) == "placed" {
			t.Errorf("the order %s is %s and was charged %d times", order, state, got)
		}
	}
	if err := rows.Err(); err != nil || checked != 106 {
		t.Errorf("%d orders, %v", checked, err)
	}
	if got, _ := os.ReadFile(record); strings.Contains(string(got), "mismatch") {
		t.Errorf("the provider was sent different amounts for one order:\n%s", got)
	}
}
