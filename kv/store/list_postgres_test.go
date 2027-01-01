//go:build pgx

package store

import (
	"context"
	"database/sql"
	"fmt"
	"sync"
	"testing"
	"time"
)

func TestPostgresList(t *testing.T) {
	onPostgres(t, func(t *testing.T, s Store, _ string) { testList(t, s) })
}

// Two transactions list a table and then each adds a key to it. Each has changed what the other has read, so they must
// not both be committed.
func TestPostgresListThenAdd(t *testing.T) {
	onPostgres(t, func(t *testing.T, s Store, _ string) {
		committed := 0
		const rounds = 200
		for round := range rounds {
			table := fmt.Sprint(round)
			s.Commit(nil, nil, []Write{{Table: table, Key: "b"}})
			var outcomes [2]uint64
			var wg sync.WaitGroup
			seen := []Row{{"b", ""}} // by both
			for i, key := range []string{"a", "c"} {
				wg.Go(func() {
					outcomes[i] = s.Commit(nil, []Page{{table, "", 10, seen}}, []Write{{Table: table, Key: key}})
				})
			}
			wg.Wait()
			for _, outcome := range outcomes {
				if outcome == Committed {
					committed++
				}
			}
			rows, err := s.List(table, "", 10)
			if err != nil || outcomes[0] == Committed && outcomes[1] == Committed {
				t.Fatalf("outcomes %d, rows %q, %v", outcomes, rows, err)
			}
		}
		t.Logf("one of the two was committed in %d of %d rounds", committed, rounds)
	})
}

// The same, statement by statement, with both transactions open at the same time: it is the isolation level that
// makes one of them fail. At REPEATABLE READ both are committed.
func TestPostgresSerializableCoversPages(t *testing.T) {
	for _, level := range []sql.IsolationLevel{sql.LevelSerializable, sql.LevelRepeatableRead} {
		t.Run(level.String(), func(t *testing.T) {
			db, table := openPostgres(t)
			s := &SQL{DB: db, Table: table, Numbered: true}
			s.Commit(nil, nil, []Write{{Table: "t", Key: "b"}})
			var open [2]*sql.Tx
			for i := range open {
				var err error
				if open[i], err = db.BeginTx(context.Background(), &sql.TxOptions{Isolation: level}); err != nil {
					t.Fatal(err)
				}
				if rows, err := s.page(open[i], "t", "", 10); err != nil || len(rows) != 1 {
					t.Fatalf("rows %q, %v", rows, err)
				}
			}
			committed := 0
			for i, x := range open {
				_, err := x.Exec("INSERT INTO "+table+" (tab, k, v) VALUES ($1, $2, '')", []byte("t"), []byte{"ac"[i]})
				if err == nil {
					err = x.Commit()
				} else {
					x.Rollback()
				}
				if err == nil {
					committed++
				} else if !rolledBack(err) {
					t.Errorf("transaction %d: %v", i, err)
				}
			}
			want := map[sql.IsolationLevel]int{sql.LevelSerializable: 1, sql.LevelRepeatableRead: 2}[level]
			if committed != want {
				t.Errorf("%d transactions were committed, not %d", committed, want)
			}
		})
	}
}

// With Postgres a transaction that writes nothing waits for nobody, also if it lists a table that another has locked
// as a whole, and writers of one table do not wait for each other.
func TestPostgresListDoesNotWait(t *testing.T) {
	db, name := openPostgres(t)
	s := &Postgres{DB: db, Table: name}
	s.Commit(nil, nil, []Write{{Table: "t", Key: "a"}})
	rows := []Row{{"a", ""}}
	hold := func(isExclusive bool) *sql.Tx {
		tx, err := db.Begin()
		if err == nil {
			_, err = tx.Exec(lockOne(tableNumber("t"), isExclusive))
		}
		if err != nil {
			t.Fatal(err)
		}
		return tx
	}
	page := []Page{{"t", "", 5, rows}}
	waits := func(pages []Page, writes []Write) bool {
		done := make(chan uint64)
		go func() { done <- s.Commit(nil, pages, writes) }()
		select {
		case got := <-done:
			if got != Committed {
				t.Errorf("Commit = %d", got)
			}
			return false
		case <-time.After(300 * time.Millisecond):
			go func() { <-done }()
			return true
		}
	}
	lister := hold(true) // as a transaction that has listed t and writes, in its Commit
	if got, err := s.List("t", "", 5); err != nil || len(got) != 1 {
		t.Errorf("List = %q, %v", got, err)
	}
	if waits(page, nil) {
		t.Error("a transaction that only lists waits for one that has listed and writes")
	}
	if !waits(nil, []Write{{Table: "t", Key: "b"}}) {
		t.Error("a transaction that writes to a table does not wait for one that has listed it")
	}
	lister.Rollback()
	s.Commit(nil, nil, []Write{{Table: "t", Key: "b", Delete: true}})
	writer := hold(false)
	if waits(page, nil) {
		t.Error("a transaction that only lists waits for one that writes")
	}
	if waits(nil, []Write{{Table: "t", Key: "a"}}) {
		t.Error("a transaction that writes waits for another that writes")
	}
	if !waits(page, []Write{{Table: "u", Key: "a"}}) {
		t.Error("a transaction that has listed a table and writes does not wait for one that writes to it")
	}
	writer.Rollback()
}
