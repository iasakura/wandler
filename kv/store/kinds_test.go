//go:build pgx

package store

import (
	"database/sql"
	"os"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"

	"github.com/jackc/pgx/v5"
	"github.com/jackc/pgx/v5/stdlib"
)

// Servers with SQL and with Postgres do not use one table at the same time.
func TestPostgresKinds(t *testing.T) {
	db, table := openPostgres(t)
	dsn := os.Getenv("WANDLER_PG_DSN")
	open := func(postgres bool) (Store, *sql.DB, error) {
		if postgres {
			s, err := OpenPostgres("pgx", dsn, "public."+table)
			if err != nil {
				return nil, nil, err
			}
			return s, s.DB, nil
		}
		s, err := OpenSerializable("pgx", dsn, table)
		if err != nil {
			return nil, nil, err
		}
		return s, s.DB, nil
	}
	for _, postgres := range []bool{false, true} {
		old, oldDB, err := open(postgres)
		if err != nil {
			t.Fatal(err)
		}
		_, secondDB, err := open(postgres)
		if err != nil {
			t.Fatalf("a second server with the same Store: %v", err)
		}
		if _, _, err := open(!postgres); err == nil || !strings.Contains(err.Error(), "stop all servers") {
			t.Fatalf("a server with the other Store: %v", err)
		}
		if got := old.Commit(nil, nil, []Write{{Table: "a", Key: "x", Value: "1"}}); got != Committed {
			t.Fatalf("Commit = %d", got)
		}
		secondDB.Close()
		if _, _, err := open(!postgres); err == nil {
			t.Fatal("a server with the other Store could start before all have stopped")
		}

		// The old server loses its connections, and one with the other Store comes before it.
		if _, err := db.Exec(`SELECT pg_terminate_backend(pid, 5000) FROM pg_locks WHERE locktype = 'advisory'
			AND objsubid = 2 AND objid = $1::regclass::oid`, table); err != nil {
			t.Fatal(err)
		}
		_, newDB, err := open(!postgres)
		if err != nil {
			t.Fatalf("no server uses the table: %v", err)
		}
		if got := old.Commit(nil, nil, []Write{{Table: "a", Key: "x", Value: "2"}}); got == Committed {
			t.Error("the old server went on")
		}
		if got := old.Commit(nil, nil, []Write{{Table: "a", Key: "x", Value: "3"}}); got != Failed {
			t.Errorf("Commit without a connection = %d", got)
		}
		if _, _, err := old.Get("a", "x"); err == nil {
			t.Error("the old server could read")
		}
		newDB.Close()
		waitFor(t, func() bool {
			value, _, err := old.Get("a", "x")
			return err == nil && value == "1"
		})
		oldDB.Close()
	}
	if _, err := OpenPostgres("pgx", dsn, "no_such_table"); err == nil {
		t.Error("a table that does not exist")
	}
}

// waitFor waits until ready returns true: PostgreSQL ends a session a moment after its connection is closed.
func waitFor(t *testing.T, ready func() bool) {
	t.Helper()
	for range 500 {
		if ready() {
			return
		}
		time.Sleep(10 * time.Millisecond)
	}
	t.Fatal("it took too long")
}

// Connections for both Stores come and go at the same time. None is open together with one for the other Store.
func TestPostgresKindsConcurrent(t *testing.T) {
	_, table := openPostgres(t)
	config, err := pgx.ParseConfig(os.Getenv("WANDLER_PG_DSN"))
	if err != nil {
		t.Fatal(err)
	}
	var inUse, entered [2]atomic.Int64
	var wg sync.WaitGroup
	end := time.Now().Add(2 * time.Second)
	for g := range 8 {
		wg.Go(func() {
			me := g % 2
			kinds := [2]kind{serializable, locking}
			for time.Now().Before(end) {
				conn, err := guarded{stdlib.GetConnector(*config), table, kinds[me], kinds[1-me], nil}.Connect(t.Context())
				if err != nil {
					time.Sleep(time.Duration(g) * time.Millisecond)
					continue
				}
				entered[me].Add(1)
				inUse[me].Add(1)
				if n := inUse[1-me].Load(); n > 0 {
					t.Errorf("%d connections of the other kind are in use", n)
				}
				time.Sleep(time.Millisecond)
				inUse[me].Add(-1)
				conn.Close()
				time.Sleep(3 * time.Millisecond)
			}
		})
	}
	wg.Wait()
	t.Logf("%d and %d connections were made", entered[0].Load(), entered[1].Load())
	if entered[0].Load() == 0 || entered[1].Load() == 0 {
		t.Error("one of the two kinds never had a connection")
	}
}
