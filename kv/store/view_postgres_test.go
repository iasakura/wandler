//go:build pgx

package store

import (
	"context"
	"database/sql"
	"strings"
	"testing"
	"time"
)

func TestPostgresView(t *testing.T) {
	onPostgres(t, func(t *testing.T, s Store, _ string) { testView(t, s) })
}

// A view of Postgres waits for nobody: not for a transaction that has locks and has written, in the middle of its
// Commit. And nobody waits for a view.
func TestPostgresViewDoesNotWait(t *testing.T) {
	db, name := openPostgres(t)
	s := &Postgres{DB: db, Table: name}
	s.Commit(nil, nil, []Write{{Table: "t", Key: "x", Value: "1"}})
	writer, err := db.Begin()
	if err != nil {
		t.Fatal(err)
	}
	defer writer.Rollback()
	text := s.transaction(nil, []Page{{"t", "", 5, []Row{{"x", "1"}}}}, []Write{{Table: "t", Key: "x", Value: "2"}})
	// Without its first line, BEGIN, and its last, COMMIT.
	text = text[strings.Index(text, "\n")+1 : strings.LastIndex(text, "COMMIT")]
	if _, err := writer.Exec(text); err != nil {
		t.Fatal(err)
	}
	done := make(chan string)
	go func() {
		v, err := s.View()
		if err != nil {
			done <- err.Error()
			return
		}
		rows, err := v.List("t", "", 5)
		if err != nil || len(rows) != 1 || rows[0].Value != "1" {
			t.Errorf("rows %q, %v", rows, err)
		}
		if err := writer.Commit(); err != nil { // it does not wait for the view, which has read x
			t.Error(err)
		}
		if value, _, err := v.Get("t", "x"); err != nil || value != "1" {
			t.Errorf("after the Commit: %q, %v", value, err)
		}
		if err := v.End(); err != nil {
			t.Error(err)
		}
		done <- ""
	}()
	select {
	case problem := <-done:
		if problem != "" {
			t.Error(problem)
		}
	case <-time.After(3 * time.Second):
		t.Error("the view waits, or the transaction that writes does")
	}
	if value, _, err := s.Get("t", "x"); err != nil || value != "2" {
		t.Errorf("x = %q, %v", value, err)
	}
}

// The example of Fekete, O'Neil and O'Neil. A transaction has read x and y, and will write x. Before it does, another
// one writes y. Both can be committed at SERIALIZABLE, in this order, in which y is never new while x is old. But a
// snapshot from between the two commits has that. View waits for a better one.
func TestPostgresViewOfSQLIsInTheOrder(t *testing.T) {
	for _, isRight := range []bool{false, true} {
		db, name := openPostgres(t)
		s := &SQL{DB: db, Table: name, Numbered: true}
		s.Commit(nil, nil, []Write{{Table: "t", Key: "x", Value: "old"}, {Table: "t", Key: "y", Value: "old"}})
		first, err := db.BeginTx(context.Background(), &sql.TxOptions{Isolation: sql.LevelSerializable})
		if err != nil {
			t.Fatal(err)
		}
		if rows, err := s.page(first, "t", "", 5); err != nil || len(rows) != 2 {
			t.Fatalf("rows %q, %v", rows, err)
		}
		got := s.Commit([]Read{{"t", "y", "old", true}}, nil, []Write{{Table: "t", Key: "y", Value: "new"}})
		if got != Committed {
			t.Fatalf("the second Commit = %d", got)
		}
		seen := make(chan [2]string, 1)
		look := func() {
			view := s.View
			if !isRight {
				view = (&Postgres{DB: db, Table: name}).View // at REPEATABLE READ
			}
			v, err := view()
			if err != nil {
				t.Error(err)
				seen <- [2]string{}
				return
			}
			x, _, err := v.Get("t", "x")
			y, _, err2 := v.Get("t", "y")
			if err3 := v.End(); err != nil || err2 != nil || err3 != nil {
				t.Error(err, err2, err3)
			}
			seen <- [2]string{x, y}
		}
		go look()
		var has [2]string
		isEarly := false
		select {
		case has = <-seen:
			isEarly = true
		case <-time.After(300 * time.Millisecond):
		}
		if _, err := first.Exec("UPDATE " + name + " SET v = 'new' WHERE k = 'x'"); err != nil {
			t.Fatal(err)
		}
		if err := first.Commit(); err != nil {
			t.Fatal(err) // it has not failed because of the view
		}
		if !isEarly {
			has = <-seen
		}
		if isRight && (isEarly || has != [2]string{"new", "new"}) {
			t.Errorf("View: %q, before the end of the first transaction: %t", has, isEarly)
		}
		if !isRight && has != [2]string{"old", "new"} {
			t.Errorf("at REPEATABLE READ: %q", has)
		}
	}
}

// A view that nobody ends is ended by PostgreSQL, and then says that it failed.
func TestPostgresViewIsNotForever(t *testing.T) {
	if testing.Short() {
		t.Skip("takes longer than idleLimit")
	}
	t.Parallel()
	db, name := openPostgres(t)
	s := &Postgres{DB: db, Table: name}
	v, err := s.View()
	if err != nil {
		t.Fatal(err)
	}
	// PostgreSQL measures idleLimit with the computer's clock. If that is set back, it takes longer.
	idle := 1
	for end := time.Now().Add(30 * time.Second); idle > 0 && time.Now().Before(end); time.Sleep(100 * time.Millisecond) {
		if err := db.QueryRow(`SELECT count(*) FROM pg_stat_activity
			WHERE application_name = $1 AND state = 'idle in transaction'`, name).Scan(&idle); err != nil {
			t.Fatal(err)
		}
	}
	_, _, err = v.Get("t", "x")
	if end := v.End(); err == nil || end == nil {
		t.Errorf("Get: %v, End: %v", err, end)
	}
	if v, err = s.View(); err != nil || v.End() != nil {
		t.Errorf("the next view: %v", err)
	}
}
