// Package nodes runs the processes of a program of cmd/, with a PostgreSQL, for tests that kill them and cut their
// connections to the database.
package nodes

import (
	"database/sql"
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

// A Database is a table for a test, and the program of the test.
type Database struct {
	*sql.DB
	Table string
	args  []string // the flags with which the program uses it
	bin   string
}

// Open builds the program of the package that the test is in, with the tag pgx, and makes a table in the PostgreSQL that
// WANDLER_PG_DSN names. Without this variable it skips the test. At the end of the test it drops the table.
func Open(t *testing.T) *Database {
	t.Helper()
	dsn := os.Getenv("WANDLER_PG_DSN")
	if dsn == "" {
		t.Skip("WANDLER_PG_DSN is not set")
	}
	bin := filepath.Join(t.TempDir(), "program")
	if out, err := exec.Command("go", "build", "-tags", "pgx", "-o", bin, ".").CombinedOutput(); err != nil {
		t.Fatalf("%v: %s", err, out)
	}
	db, err := sql.Open("pgx", dsn)
	if err != nil {
		t.Fatal(err)
	}
	table := fmt.Sprintf("wandler_test_%d", time.Now().UnixNano())
	if _, err := db.Exec("CREATE TABLE " + table +
		" (tab BYTEA NOT NULL, k BYTEA NOT NULL, v BYTEA NOT NULL, PRIMARY KEY (tab, k))"); err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() {
		db.Exec("DROP TABLE " + table)
		db.Close()
	})
	return &Database{DB: db, Table: table, args: []string{"-driver", "pgx", "-dsn", dsn, "-table", table, "-postgres"}, bin: bin}
}

// Two starts two nodes that run the program with this database.
func (db *Database) Two(t *testing.T) []*Node {
	t.Helper()
	return []*Node{Start(t, db.Table+"a", db.bin, db.args...), Start(t, db.Table+"b", db.bin, db.args...)}
}

// Trouble cuts the connections of transactions that have written, and kills one of the nodes now and then, until stop is
// closed.
func (db *Database) Trouble(nodes []*Node, stop chan bool) {
	for i := 0; ; i++ {
		select {
		case <-stop:
			return
		case <-time.After(40 * time.Millisecond):
		}
		if i%10 == 9 {
			nodes[i/10%2].Kill()
			continue
		}
		// The names of the connections to the database are those of the nodes.
		db.Exec(`SELECT pg_terminate_backend(pid) FROM pg_stat_activity
			WHERE application_name LIKE $1 AND backend_xid IS NOT NULL`, db.Table+"%")
	}
}

// A Node is a server process that is started again whenever it ends.
type Node struct {
	address string
	mu      sync.Mutex
	process *os.Process // the one that runs
	starts  int
	stopped bool
}

// Start starts a node that runs program. At the end of the test it stops it for good.
func Start(t *testing.T, name, program string, args ...string) *Node {
	t.Helper()
	n := &Node{address: freeAddress(t)}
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

// Address is where the node listens.
func (n *Node) Address() string { return n.address }

// Kill ends the process as kill -9 does.
func (n *Node) Kill() {
	n.mu.Lock()
	defer n.mu.Unlock()
	n.process.Kill()
}

// Starts returns how often a process was started.
func (n *Node) Starts() int {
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

// Until sends a request to the nodes in turn, until one gives an answer other than 503.
func Until(t *testing.T, nodes []*Node, method, path, body string) (int, string) {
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
