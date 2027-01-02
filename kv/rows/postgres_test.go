//go:build pgx

package rows_test

import (
	"database/sql"
	"fmt"
	"os"
	"slices"
	"testing"
	"time"

	_ "github.com/jackc/pgx/v5/stdlib"

	"github.com/iasakura/wandler/kv"
	"github.com/iasakura/wandler/kv/rows"
	"github.com/iasakura/wandler/kv/store"
)

// TestPostgresRows puts rows into a real PostgreSQL, which WANDLER_PG_DSN names, with store.Postgres. It reads them
// back with package rows, and with plain SQL from the tables with columns that the store has made.
func TestPostgresRows(t *testing.T) {
	dsn := os.Getenv("WANDLER_PG_DSN")
	if dsn == "" {
		t.Skip("WANDLER_PG_DSN is not set")
	}
	db, err := sql.Open("pgx", dsn)
	if err != nil {
		t.Fatal(err)
	}
	defer db.Close()
	suffix := fmt.Sprintf("%d", time.Now().UnixNano())
	table, name := "kv_rows_"+suffix, "notes_"+suffix
	if _, err := db.Exec("CREATE TABLE " + table +
		" (tab BYTEA NOT NULL, k BYTEA NOT NULL, v BYTEA NOT NULL, PRIMARY KEY (tab, k))"); err != nil {
		t.Fatal(err)
	}
	defer db.Exec("DROP TABLE IF EXISTS " + table + ", " + name + ", " + name + "_by_owner, " + name + "_by_done")
	notes := newNotes(name)
	s, err := store.OpenPostgres("pgx", dsn, table)
	if err != nil {
		t.Fatal(err)
	}
	defer s.DB.Close()
	kv.Use(s)

	first := note("n1", "anna", "bread: two, and \"milk\"", 1767312000, false)
	second := note("n2", "anna", "", 0, true)
	third := note("N3", "ben", "née ✓", 253402300799, false)
	commit(t, func(tx uint64) {
		rows.Put(tx, notes, first)
		rows.Put(tx, notes, second)
		rows.Insert(tx, notes, third)
	})
	commit(t, func(tx uint64) {
		for _, want := range [][]rows.Value{first, second, third} {
			got, found := rows.Get(tx, notes, want[id].Text)
			if !found || !slices.Equal(got, want) {
				t.Errorf("Get %q = %v, %v, want %v", want[id].Text, got, found, want)
			}
		}
		// The keys are in the order of their bytes, so N comes before n.
		if got := keysOf(rows.List(tx, notes, "", 10)); !slices.Equal(got, []string{"N3", "n1", "n2"}) {
			t.Errorf("List = %q", got)
		}
		page := rows.ListBy(tx, notes, owner, rows.Text("anna"), "n1", 10)
		if got := keysOf(page); !slices.Equal(got, []string{"n2"}) {
			t.Errorf("ListBy anna after n1 = %q", got)
		} else if row := rows.Read(notes, page[0]); !slices.Equal(row, second) {
			t.Errorf("Read = %v, want %v", row, second)
		}
		if got := keysOf(rows.ListBy(tx, notes, done, rows.Bool(true), "", 10)); !slices.Equal(got, []string{"n2"}) {
			t.Errorf("ListBy done = %q", got)
		}
	})

	// What another program sees: a table with a column of its own type for each column.
	type seen struct {
		id, owner, title string
		due              time.Time
		done             bool
	}
	read := func(query string) []seen {
		t.Helper()
		result, err := db.Query(query)
		if err != nil {
			t.Fatal(err)
		}
		defer result.Close()
		var all []seen
		for result.Next() {
			var row seen
			if err := result.Scan(&row.id, &row.owner, &row.title, &row.due, &row.done); err != nil {
				t.Fatal(err)
			}
			row.due = row.due.UTC()
			all = append(all, row)
		}
		if err := result.Err(); err != nil {
			t.Fatal(err)
		}
		return all
	}
	want := []seen{
		{"N3", "ben", "née ✓", time.Date(9999, 12, 31, 23, 59, 59, 0, time.UTC), false},
		{"n1", "anna", "bread: two, and \"milk\"", time.Date(2026, 1, 2, 0, 0, 0, 0, time.UTC), false},
		{"n2", "anna", "", time.Unix(0, 0).UTC(), true},
	}
	if got := read("SELECT id, owner, title, due, done FROM " + name + " ORDER BY id"); !slices.Equal(got, want) {
		t.Errorf("the SQL table has %v, want %v", got, want)
	}
	byOwner := "SELECT id, owner, title, due, done FROM " + name + "_by_owner WHERE owner = 'anna' ORDER BY id"
	if got := read(byOwner); !slices.Equal(got, want[1:]) {
		t.Errorf("the SQL table of the index has %v, want %v", got, want[1:])
	}

	// A row that PostgreSQL cannot keep as it is: the transaction does not commit, and nothing of it is written.
	for _, bad := range [][]rows.Value{
		note("n4", "anna", "a zero byte \x00", 1, false),
		note("n4", "anna", "no UTF-8 \xff", 1, false),
		note("n4", "anna", "", 253402300800, false),
		{rows.Text("n4"), rows.Text("anna"), rows.Text(""), rows.Number(1), rows.Number(2)},
	} {
		tx := kv.Begin()
		rows.Put(tx, notes, note("n5", "carl", "", 1, false))
		rows.Put(tx, notes, bad)
		if got := kv.Commit(tx); got != kv.Failed {
			t.Errorf("Commit with the row %v = %d, want Failed", bad, got)
		}
	}
	if got := read("SELECT id, owner, title, due, done FROM " + name + " ORDER BY id"); !slices.Equal(got, want) {
		t.Errorf("after transactions that failed, the SQL table has %v, want %v", got, want)
	}

	// Changes move a row in its indexes.
	commit(t, func(tx uint64) {
		rows.Put(tx, notes, note("n1", "ben", "moved", 5, true))
		old, _ := rows.Get(tx, notes, "n2")
		rows.Remove(tx, notes, old)
		rows.Delete(tx, notes, "N3")
	})
	v := kv.BeginView()
	if got := rows.ListByIn(v, notes, owner, rows.Text("anna"), "", 10); len(got) != 0 {
		t.Errorf("ListByIn anna has %d rows, want none", len(got))
	}
	if got := keysOf(rows.ListByIn(v, notes, owner, rows.Text("ben"), "", 10)); !slices.Equal(got, []string{"n1"}) {
		t.Errorf("ListByIn ben = %q", got)
	}
	if got, found := rows.GetIn(v, notes, "n1"); !found || got[title].Text != "moved" || got[done].Number != 1 {
		t.Errorf("GetIn n1 = %v, %v", got, found)
	}
	if !v.End() {
		t.Fatal("the view failed")
	}
	if got := read(byOwner); len(got) != 0 {
		t.Errorf("the SQL table of the index has %v for anna, want nothing", got)
	}
}

// TestPostgresAddIndex adds an index as docs/rows.md says, while a process of the old version, which does not know it,
// changes the table too. The index is wrong until somebody empties it, also when every row was put again.
func TestPostgresAddIndex(t *testing.T) {
	dsn := os.Getenv("WANDLER_PG_DSN")
	if dsn == "" {
		t.Skip("WANDLER_PG_DSN is not set")
	}
	db, err := sql.Open("pgx", dsn)
	if err != nil {
		t.Fatal(err)
	}
	defer db.Close()
	suffix := fmt.Sprintf("%d", time.Now().UnixNano())
	table, name := "kv_index_"+suffix, "indexed_"+suffix
	if _, err := db.Exec("CREATE TABLE " + table +
		" (tab BYTEA NOT NULL, k BYTEA NOT NULL, v BYTEA NOT NULL, PRIMARY KEY (tab, k))"); err != nil {
		t.Fatal(err)
	}
	defer db.Exec("DROP TABLE IF EXISTS " + table + ", " + name + ", " + name + "_by_owner, " + name + "_by_done")
	v1 := newNotes(name)
	old := &rows.Table{Name: name, Columns: v1.Columns} // it puts what a version without the indexes puts
	s, err := store.OpenPostgres("pgx", dsn, table)
	if err != nil {
		t.Fatal(err)
	}
	defer s.DB.Close()
	kv.Use(s)
	commit(t, func(tx uint64) { rows.Put(tx, old, note("n1", "anna", "from before", 1, false)) })
	commit(t, func(tx uint64) {
		rows.Put(tx, v1, note("n2", "anna", "", 1, false))
		rows.Put(tx, v1, note("n3", "anna", "", 1, false))
	})
	commit(t, func(tx uint64) {
		rows.Put(tx, old, note("n2", "ben", "", 1, false))
		rows.Delete(tx, old, "n3")
	})
	// Now the old version is not there any more.
	putAgain := func() {
		commit(t, func(tx uint64) {
			for _, kept := range rows.List(tx, v1, "", 100) {
				rows.Put(tx, v1, rows.Read(v1, kept))
			}
		})
	}
	look := func(when string, anna []string) {
		commit(t, func(tx uint64) {
			for who, want := range map[string][]string{"anna": anna, "ben": {"n2"}} {
				if got := keysOf(rows.ListBy(tx, v1, owner, rows.Text(who), "", 10)); !slices.Equal(got, want) {
					t.Errorf("%s, the index has %q for %s, want %q", when, got, who, want)
				}
			}
		})
	}
	putAgain()
	look("when every row was put again", []string{"n1", "n2", "n3"})
	if _, err := db.Exec("DELETE FROM " + name + "_by_owner; DELETE FROM " + name + "_by_done"); err != nil {
		t.Fatal(err)
	}
	putAgain()
	look("when it was emptied before", []string{"n1"})
}
