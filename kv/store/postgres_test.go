//go:build pgx

package store

import (
	"fmt"
	"os"
	"sync"
	"testing"
	"time"

	"github.com/jackc/pgx/v5"
	"github.com/jackc/pgx/v5/stdlib"
)

// These tests run SQL on a real PostgreSQL, which WANDLER_PG_DSN names. Each makes a table of its own
// and drops it at the end:
//
//	WANDLER_PG_DSN=postgres://localhost/postgres go test -tags pgx ./kv/store

// openPostgres returns a SQL on a new table, with 8 connections to the database. They have the name of
// the table as their application_name.
func openPostgres(t *testing.T) *SQL {
	t.Helper()
	dsn := os.Getenv("WANDLER_PG_DSN")
	if dsn == "" {
		t.Skip("WANDLER_PG_DSN is not set")
	}
	config, err := pgx.ParseConfig(dsn)
	if err != nil {
		t.Fatal(err)
	}
	table := fmt.Sprintf("kv_test_%d", time.Now().UnixNano())
	config.RuntimeParams["application_name"] = table
	db := stdlib.OpenDB(*config)
	t.Cleanup(func() { db.Close() })
	db.SetMaxOpenConns(8)
	db.SetMaxIdleConns(8)
	if _, err := db.Exec("CREATE TABLE " + table +
		" (tab BYTEA NOT NULL, k BYTEA NOT NULL, v BYTEA NOT NULL, PRIMARY KEY (tab, k))"); err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { db.Exec("DROP TABLE " + table) })
	return &SQL{DB: db, Table: table, Numbered: true}
}

func TestPostgres(t *testing.T) {
	s := openPostgres(t)
	all := ""
	for b := range 256 {
		all += string([]byte{byte(b)})
	}
	if got := s.Commit([]Read{{Table: "a", Key: "x"}}, []Write{{Table: "a", Key: "x", Value: "1"},
		{Table: "a", Key: "y"}, {Table: "", Key: "", Value: all}, {Table: all, Key: all, Value: "all"},
		{Table: "a", Key: "x", Value: "2"}, {Table: "a", Key: "z", Value: "3"},
		{Table: "a", Key: "z", Delete: true}}); got != Committed {
		t.Fatalf("Commit = %d", got)
	}
	for _, c := range []Read{{"a", "x", "2", true}, {"a", "y", "", true}, {"", "", all, true},
		{all, all, "all", true}, {"a", "z", "", false}, {"b", "x", "", false}} {
		if got, found, err := s.Get(c.Table, c.Key); got != c.Value || found != c.Found || err != nil {
			t.Errorf("Get(%q, %q) = %q, %v, %v", c.Table, c.Key, got, found, err)
		}
		if got := s.Commit([]Read{c}, nil); got != Committed {
			t.Errorf("Commit with the read %+v = %d", c, got)
		}
		c.Found = !c.Found
		if got := s.Commit([]Read{c}, []Write{{Table: "a", Key: "x", Value: "9"}}); got != Failed {
			t.Errorf("Commit with the read %+v = %d", c, got)
		}
	}
	if got, _, _ := s.Get("a", "x"); got != "2" {
		t.Errorf("a failed Commit wrote: x = %q", got)
	}
}

func TestPostgresConcurrent(t *testing.T) {
	s := openPostgres(t)
	counts(t, s, func() string {
		got, _, _ := s.Get("a", "n")
		return got
	})
}

// While the connections to the database are cut at any moment, Committed means that the writes are
// there, and Failed that they are not and never will be.
func TestPostgresConnectionsCut(t *testing.T) {
	s := openPostgres(t)
	config, err := pgx.ParseConfig(os.Getenv("WANDLER_PG_DSN"))
	if err != nil {
		t.Fatal(err)
	}
	admin := stdlib.OpenDB(*config)
	defer admin.Close()
	stop := make(chan bool)
	var cutter sync.WaitGroup
	cutter.Go(func() {
		for {
			select {
			case <-stop:
				return
			case <-time.After(2 * time.Millisecond):
			}
			// Of a transaction that has written something.
			_, err := admin.Exec(`SELECT pg_terminate_backend(pid) FROM pg_stat_activity
				WHERE application_name = $1 AND backend_xid IS NOT NULL
				ORDER BY random() LIMIT 1`, s.Table)
			if err != nil {
				t.Errorf("cannot cut a connection: %v", err)
				return
			}
		}
	})
	const goroutines, times = 8, 200
	outcomes := [goroutines][times]uint64{}
	var wg sync.WaitGroup
	for g := range goroutines {
		wg.Go(func() {
			for i := range times {
				outcomes[g][i] = s.Commit(nil, []Write{{Table: fmt.Sprint(g), Key: fmt.Sprint(i), Value: "x"}})
			}
		})
	}
	wg.Wait()
	close(stop)
	cutter.Wait()
	counted := map[uint64]int{}
	for g := range goroutines {
		for i, outcome := range outcomes[g] {
			counted[outcome]++
			_, found, err := s.Get(fmt.Sprint(g), fmt.Sprint(i))
			for err != nil { // a connection that was cut
				_, found, err = s.Get(fmt.Sprint(g), fmt.Sprint(i))
			}
			if outcome == Committed && !found || outcome == Failed && found {
				t.Errorf("outcome %d, and the write is there: %v", outcome, found)
			}
		}
	}
	t.Logf("committed %d, failed %d, unknown %d", counted[Committed], counted[Failed], counted[Unknown])
}
