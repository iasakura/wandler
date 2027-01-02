//go:build pgx

package store

import (
	"os"
	"testing"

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
	if got := s.commit(statements + " AND pg_sleep(1) IS NOT NULL"); got != Unknown {
		t.Errorf("the last statement took too long: outcome %d, want %d", got, Unknown)
	}
	if value, found, err := s.Get("a", "x"); value != "1" || !found || err != nil {
		t.Errorf("Get = %q, %v, %v: the COMMIT came before", value, found, err)
	}
	// A transaction that takes too long before its COMMIT has written nothing. Commit need not know that.
	slow := begin + s.expect() + "SELECT pg_sleep(1);\n" + s.checkAndWrite(nil, nil, []Write{{Table: "a", Key: "y", Value: "1"}})
	if got := s.commit(slow); got == Committed {
		t.Errorf("the transaction took too long: outcome %d", got)
	}
	if _, found, err := s.Get("a", "y"); found || err != nil {
		t.Errorf("Get = %v, %v: there was no COMMIT", found, err)
	}
}
