//go:build pgx

package store

import (
	"strconv"
	"sync"
	"testing"
	"time"
)

func newClient(s Store) *Client {
	c := NewClient()
	c.Use(s)
	return c
}

// One key that everybody changes: with GetForUpdate all wait for their turn, and no transaction fails. There are fewer
// connections than goroutines, and each transaction also reads another key after it has locked the one.
func TestPostgresForUpdate(t *testing.T) {
	db, table := openPostgres(t)
	db.SetMaxOpenConns(4)
	c := newClient(&Postgres{DB: db, Table: table})
	const goroutines, each = 8, 50
	var wg sync.WaitGroup
	for range goroutines {
		wg.Go(func() {
			for range each {
				x := c.Begin()
				value, _ := c.GetForUpdate(x, "counts", "one")
				c.Get(x, "counts", "other")
				n, _ := strconv.Atoi(value)
				c.Write(x, Write{Table: "counts", Key: "one", Value: strconv.Itoa(n + 1)})
				if got := c.Commit(x); got != Committed {
					t.Errorf("Commit = %d", got)
				}
			}
		})
	}
	wg.Wait()
	if value, _, _ := (&Postgres{DB: db, Table: table}).Get("counts", "one"); value != strconv.Itoa(goroutines*each) {
		t.Errorf("counted to %s", value)
	}
	if n := db.Stats().InUse; n != 0 {
		t.Errorf("%d connections are still in use", n)
	}
}

// Whatever becomes of a transaction that has locked a key, others get the key, and the connection is free again.
func TestPostgresForUpdateEnds(t *testing.T) {
	defer func(before string) { idleLimit = before }(idleLimit)
	idleLimit = "200ms"
	db, table := openPostgres(t)
	s := &Postgres{DB: db, Table: table}
	c := newClient(s)
	put := func(x uint64, value string) {
		c.Write(x, Write{Table: "a", Key: "x", Value: value})
	}
	ends := map[string]struct {
		end  func(x uint64) uint64
		want uint64
		then string // the value of the key afterwards
	}{
		"commit":     {c.Commit, Committed, "commit"},
		"only reads": {c.Commit, Committed, ""},
		"abort":      {func(x uint64) uint64 { c.Abort(x); return Failed }, Failed, ""},
		"another key has changed": {func(x uint64) uint64 {
			c.Get(x, "a", "y")
			s.Commit(nil, nil, []Write{{Table: "a", Key: "y", Value: time.Now().String()}})
			return c.Commit(x)
		}, Failed, ""},
		"the connection is cut": {func(x uint64) uint64 {
			if _, err := db.Exec(`SELECT pg_terminate_backend(pid, 5000) FROM pg_stat_activity
				WHERE application_name = $1 AND state = 'idle in transaction'`, table); err != nil {
				t.Error(err)
			}
			if got := c.Commit(x); got == Committed {
				t.Error("committed without a connection")
			}
			return Failed
		}, Failed, ""},
		"nothing": {func(x uint64) uint64 {
			time.Sleep(time.Second)
			return Failed
		}, Failed, ""},
		"nothing for too long": {func(x uint64) uint64 {
			// PostgreSQL measures the time with the computer's clock. If that is set back, it takes longer.
			idle := 1
			for end := time.Now().Add(10 * time.Second); idle > 0 && time.Now().Before(end); time.Sleep(20 * time.Millisecond) {
				if err := db.QueryRow(`SELECT count(*) FROM pg_stat_activity
					WHERE application_name = $1 AND state = 'idle in transaction'`, table).Scan(&idle); err != nil {
					t.Error(err)
					return Failed
				}
			}
			if got := c.Commit(x); got == Committed {
				t.Error("committed after the time was over")
			}
			return Failed
		}, Failed, ""},
	}
	for name, e := range ends {
		t.Run(name, func(t *testing.T) {
			if got := s.Commit(nil, nil, []Write{{Table: "a", Key: "x", Delete: true}}); got != Committed {
				t.Fatalf("Commit = %d", got)
			}
			first := c.Begin()
			if value, found := c.GetForUpdate(first, "a", "x"); value != "" || found {
				t.Fatalf("GetForUpdate = %q, %t", value, found)
			}
			if name != "only reads" {
				put(first, name)
			}
			type answer struct {
				value   string
				outcome uint64
			}
			second := make(chan answer)
			go func() {
				x := c.Begin()
				value, _ := c.GetForUpdate(x, "a", "x")
				put(x, "second")
				second <- answer{value, c.Commit(x)}
			}()
			select {
			case got := <-second:
				t.Fatalf("the second did not wait: %v", got)
			case <-time.After(50 * time.Millisecond):
			}
			if got := e.end(first); got != e.want {
				t.Errorf("Commit = %d", got)
			}
			select {
			case got := <-second:
				if got.value != e.then || got.outcome != Committed {
					t.Errorf("the second saw %q, and its Commit = %d", got.value, got.outcome)
				}
			case <-time.After(5 * time.Second):
				t.Fatal("the key stays locked")
			}
			if name != "nothing" {
				if n := db.Stats().InUse; n != 0 {
					t.Errorf("%d connections are still in use", n)
				}
			}
			c.Abort(first)
		})
	}
}

// Two transactions that lock two keys in different orders: one fails, and the other goes on.
func TestPostgresForUpdateDeadlock(t *testing.T) {
	db, table := openPostgres(t)
	c := newClient(&Postgres{DB: db, Table: table})
	var locked sync.WaitGroup
	locked.Add(2)
	outcomes := make(chan uint64, 2)
	for _, keys := range [][2]string{{"x", "y"}, {"y", "x"}} {
		go func() {
			x := c.Begin()
			c.GetForUpdate(x, "a", keys[0])
			locked.Done()
			locked.Wait()
			c.GetForUpdate(x, "a", keys[1])
			c.Write(x, Write{Table: "a", Key: "z", Value: keys[0]})
			outcomes <- c.Commit(x)
		}()
	}
	if got := <-outcomes + <-outcomes; got != Committed+Failed {
		t.Errorf("the sum of the outcomes is %d", got)
	}
}
