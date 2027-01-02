//go:build pgx

package store

import (
	"database/sql"
	"math/rand"
	"os"
	"testing"
	"time"

	"github.com/jackc/pgx/v5"
	"github.com/jackc/pgx/v5/stdlib"
)

// With the setting transaction_timeout, PostgreSQL may end the connection in the statement after the COMMIT, with an
// error of the class 25. Then Commit must not say that nothing was written.
func TestPostgresTimeoutAfterCommit(t *testing.T) {
	_, table := openPostgres(t)
	config, err := pgx.ParseConfig(os.Getenv("WANDLER_PG_DSN"))
	if err != nil {
		t.Fatal(err)
	}
	config.RuntimeParams["transaction_timeout"] = "200ms"
	db := stdlib.OpenDB(*config)
	defer db.Close()
	if err := db.Ping(); stateOf(err) == "42704" {
		t.Skip("this PostgreSQL has no transaction_timeout: 17 is the first that has it")
	}
	s := &Postgres{DB: db, Table: table}
	statements := s.transaction(nil, nil, []Write{{Table: "a", Key: "x", Value: "1"}})
	if got := s.commit(statements + ";\nSELECT 1 FROM pg_sleep(1)"); got != Unknown {
		t.Errorf("the last statement took too long: outcome %d, want %d", got, Unknown)
	}
	if value, found, err := s.Get("a", "x"); value != "1" || !found || err != nil {
		t.Errorf("Get = %q, %v, %v: the COMMIT came before", value, found, err)
	}
	// Before the COMMIT the connection is ended in the same way, and Commit cannot tell.
	slow := begin + s.expect() + "SELECT pg_sleep(1);\n" + s.checkAndWrite(nil, nil, []Write{{Table: "a", Key: "y", Value: "1"}})
	if got := s.commit(slow); got == Committed {
		t.Errorf("the transaction took too long: outcome %d", got)
	}
	if _, found, err := s.Get("a", "y"); found || err != nil {
		t.Errorf("Get = %v, %v: there was no COMMIT", found, err)
	}
}

// With the setting lock_timeout, a statement fails if it waits too long for a lock. The last one, after the COMMIT, may
// wait for a lock of the catalog, and then Commit must not say that nothing was written. Here the COMMIT is slow. Meanwhile
// a VACUUM FULL of the functions makes the connection forget what it knows of them, and then somebody locks them.
func TestPostgresLockAfterCommit(t *testing.T) {
	all, table := openPostgres(t)
	// A database of its own, as the other tests need the functions.
	if _, err := all.Exec("CREATE DATABASE " + table); err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { all.Exec("DROP DATABASE " + table + " WITH (FORCE)") })
	open := func(settings map[string]string) *sql.DB {
		config, err := pgx.ParseConfig(os.Getenv("WANDLER_PG_DSN"))
		if err != nil {
			t.Fatal(err)
		}
		config.Database = table
		for name, value := range settings {
			config.RuntimeParams[name] = value
		}
		db := stdlib.OpenDB(*config)
		t.Cleanup(func() { db.Close() })
		db.SetMaxOpenConns(1)
		return db
	}
	admin, db := open(nil), open(map[string]string{"lock_timeout": "300ms"})
	if _, err := admin.Exec(`CREATE TABLE kv (tab BYTEA NOT NULL, k BYTEA NOT NULL, v BYTEA NOT NULL, PRIMARY KEY (tab, k));
		CREATE FUNCTION wait() RETURNS trigger LANGUAGE plpgsql AS 'BEGIN PERFORM pg_sleep(2); RETURN NULL; END';
		CREATE CONSTRAINT TRIGGER wait AFTER INSERT ON kv DEFERRABLE INITIALLY DEFERRED
			FOR EACH ROW WHEN (NEW.k = 'slow') EXECUTE FUNCTION wait()`); err != nil {
		t.Fatal(err)
	}
	s := &Postgres{DB: db, Table: "kv"}
	if got := s.Commit(nil, nil, []Write{{Table: "a", Key: "fast", Value: "1"}}); got != Committed {
		t.Fatalf("Commit = %d", got)
	}
	outcome := make(chan uint64)
	go func() { outcome <- s.Commit(nil, nil, []Write{{Table: "a", Key: "slow", Value: "1"}}) }()
	time.Sleep(500 * time.Millisecond)
	if _, err := admin.Exec("VACUUM FULL pg_proc"); err != nil {
		t.Fatal(err)
	}
	if _, err := admin.Exec("BEGIN; LOCK TABLE pg_proc IN ACCESS EXCLUSIVE MODE"); err != nil {
		t.Fatal(err)
	}
	got := <-outcome
	if _, err := admin.Exec("ROLLBACK"); err != nil {
		t.Fatal(err)
	}
	if _, found, err := s.Get("a", "slow"); err != nil || got == Failed || !found {
		t.Errorf("outcome %d, and the write is there: %v, %v", got, found, err)
	}
}

// A transaction that waits too long for a lock has written nothing, and Commit knows it: after Unknown the services end.
func TestPostgresTimeoutBeforeCommit(t *testing.T) {
	for _, setting := range []string{"lock_timeout", "statement_timeout"} {
		t.Run(setting, func(t *testing.T) {
			other, table := openPostgres(t)
			config, err := pgx.ParseConfig(os.Getenv("WANDLER_PG_DSN"))
			if err != nil {
				t.Fatal(err)
			}
			config.RuntimeParams[setting] = "200ms"
			db := stdlib.OpenDB(*config)
			defer db.Close()
			holder, err := (&Postgres{DB: other, Table: table}).Hold()
			if err != nil {
				t.Fatal(err)
			}
			if _, _, err := holder.GetForUpdate("a", "x"); err != nil {
				t.Fatal(err)
			}
			s := &Postgres{DB: db, Table: table}
			writes := []Write{{Table: "a", Key: "x", Value: "1"}}
			if got := s.Commit(nil, nil, writes); got != Failed {
				t.Errorf("while another transaction has the lock, Commit = %d", got)
			}
			holder.Abort()
			if got := s.Commit([]Read{{Table: "a", Key: "x"}}, nil, writes); got != Committed {
				t.Errorf("then Commit = %d", got)
			}
		})
	}
}

// A key that is too long for the index of the table fails, with an error of the class 54. Commit knows that nothing was
// written: after Unknown a service ends, and any client that may choose a key could end it.
func TestPostgresLongKey(t *testing.T) {
	db, table := openPostgres(t)
	s := &Postgres{DB: db, Table: table}
	long := make([]byte, 4000)
	rand.New(rand.NewSource(1)).Read(long) // PostgreSQL would compress a text that repeats itself
	writes := []Write{{Table: "a", Key: "x", Value: "1"}, {Table: "a", Key: string(long), Value: "1"}}
	if got := s.Commit(nil, nil, writes); got != Failed {
		t.Errorf("Commit = %d", got)
	}
	if got := s.Commit([]Read{{Table: "a", Key: "x"}}, nil, writes[:1]); got != Committed {
		t.Errorf("then Commit = %d", got)
	}
	// The longest that a Client lets through fits.
	for _, table := range []string{"a", string(long[2000:3000]), string(long[:MaxKey])} {
		if got := s.Commit(nil, nil, []Write{{Table: table, Key: string(long[:MaxKey-len(table)]), Value: "1"}}); got != Committed {
			t.Errorf("Commit with a table of %d bytes and the longest key = %d", len(table), got)
		}
	}
}
