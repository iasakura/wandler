//go:build pgx

package store

import (
	"bytes"
	"database/sql"
	"fmt"
	"log"
	"math/rand"
	"os"
	"slices"
	"strings"
	"sync"
	"testing"
	"time"
	"unicode/utf8"

	"github.com/jackc/pgx/v5"
	"github.com/jackc/pgx/v5/stdlib"
)

// declareFor declares shape for a test, and drops its SQL tables at the end.
func declareFor(t *testing.T, db *sql.DB, shape Shape) {
	t.Helper()
	undeclareAfter(t)
	Declare(shape)
	t.Cleanup(func() { dropTables(t, db, shape) })
}

// dropTables drops the SQL tables of shape, if they are there.
func dropTables(t *testing.T, db *sql.DB, shape Shape) {
	for _, r := range shape.relations() {
		if _, err := db.Exec("DROP TABLE IF EXISTS " + r.name); err != nil {
			t.Error(err)
		}
	}
}

// openDeclared returns a Postgres on a new table, and the name of a table that is declared as everyKind.
func openDeclared(t *testing.T) (s *Postgres, name string) {
	t.Helper()
	db, table := openPostgres(t)
	name = table + "_rows"
	declareFor(t, db, everyKind(name))
	return &Postgres{DB: db, Table: table}, name
}

// put returns the writes that put a row into the table name, declared as everyKind, and into its indexes.
func putRow(name string, key string, plains ...string) []Write {
	writes := []Write{{Table: name, Key: key, Value: valueOfRow(plains...)}}
	for i, column := range []string{"user", "total", "end", "open"} {
		writes = append(writes, Write{Table: name + "/" + column + "/" + plains[i], Key: key, Value: valueOfRow(plains...)})
	}
	return writes
}

// textOf returns the rows of a query, each as PostgreSQL writes a row, with times in UTC.
func textOf(t *testing.T, db *sql.DB, query string) string {
	t.Helper()
	tx, err := db.Begin()
	if err != nil {
		t.Fatal(err)
	}
	defer tx.Rollback()
	// The connection may be one of those that avoid to read a whole table. Then PostgreSQL takes that for so much work that
	// it would compile the query.
	if _, err := tx.Exec("SET LOCAL timezone = 'UTC'; SET LOCAL jit = off"); err != nil {
		t.Fatal(err)
	}
	var text sql.NullString
	if err := tx.QueryRow("SELECT string_agg(q::text, ' ') FROM (" + query + ") AS q").Scan(&text); err != nil {
		t.Fatal(err)
	}
	return text.String
}

// The rows of a declared table are in SQL tables with typed columns, and the calls of a Client see them as in any other
// table.
func TestPostgresColumns(t *testing.T) {
	s, name := openDeclared(t)
	c := newClient(s)
	x := c.Begin()
	if value, found := c.Get(x, name, "o1"); value != "" || found {
		t.Errorf("Get = %q, %t", value, found)
	}
	writes := append(putRow(name, "o1", "anna", "42", "1767312000", "1"), putRow(name, "o2", "otto", "0", "0", "0")...)
	for _, w := range writes {
		c.Write(x, w)
	}
	c.Write(x, Write{Table: "other", Key: "o1", Value: "no row"})
	if got := c.Commit(x); got != Committed {
		t.Fatalf("Commit = %d", got)
	}

	if got, want := textOf(t, s.DB, `SELECT * FROM "`+name+`" ORDER BY id`), `(o1,anna,42,"2026-01-02 00:00:00+00",t) `+
		`(o2,otto,0,"1970-01-01 00:00:00+00",f)`; got != want {
		t.Errorf("the table has\n%s, and not\n%s", got, want)
	}
	if got, want := textOf(t, s.DB, `SELECT * FROM "`+name+`_by_user" WHERE "user" = 'anna'`),
		`(anna,o1,42,"2026-01-02 00:00:00+00",t)`; got != want {
		t.Errorf("the index has\n%s, and not\n%s", got, want)
	}
	query := `SELECT sum(total) + 1, max("end") - min("end") > '1 day', bool_or(open) FROM "` + name + `"`
	if got, want := textOf(t, s.DB, query), "(43,t,t)"; got != want {
		t.Errorf("a query of SQL returns %q", got)
	}
	query = `SELECT column_name, data_type, is_nullable, collation_name FROM information_schema.columns
		WHERE table_name = '` + name + `_by_end' ORDER BY ordinal_position`
	if got, want := textOf(t, s.DB, query), `(end,"timestamp with time zone",NO,) (id,text,NO,C) `+
		"(user,text,NO,C) (total,bigint,NO,) (open,boolean,NO,)"; got != want {
		t.Errorf("the columns are\n%s, and not\n%s", got, want)
	}
	if got := textOf(t, s.DB, "SELECT convert_from(tab, 'UTF8') FROM "+s.Table); got != "(other)" {
		t.Errorf("the table of the undeclared ones has %q", got)
	}

	x = c.Begin()
	first, second := valueOfRow("anna", "42", "1767312000", "1"), valueOfRow("otto", "0", "0", "0")
	if value, found := c.Get(x, name, "o1"); value != first || !found {
		t.Errorf("Get = %q, %t", value, found)
	}
	if n := c.List(x, name, "", 10); n != 2 {
		t.Errorf("List = %d", n)
	}
	for i, want := range []Row{{"o1", first}, {"o2", second}} {
		if key, value := c.Row(x, uint64(i)); key != want.Key || value != want.Value {
			t.Errorf("Row(%d) = %q, %q", i, key, value)
		}
	}
	for table, want := range map[string]string{"/user/otto": "o2", "/total/42": "o1", "/end/0": "o2", "/open/1": "o1"} {
		if n := c.List(x, name+table, "", 10); n != 1 {
			t.Errorf("List(%q) = %d", table, n)
		}
		if key, _ := c.Row(x, 0); key != want {
			t.Errorf("%q has %q", table, key)
		}
	}
	// The row goes from one value of an index to another.
	third := valueOfRow("otto", "43", "1767312000", "1")
	c.Write(x, Write{Table: name + "/user/anna", Key: "o1", Delete: true})
	c.Write(x, Write{Table: name + "/user/otto", Key: "o1", Value: third})
	c.Write(x, Write{Table: name, Key: "o1", Value: third})
	c.Write(x, Write{Table: name, Key: "o2", Delete: true})
	if got := c.Commit(x); got != Committed {
		t.Errorf("Commit = %d", got)
	}
	if got := textOf(t, s.DB, `SELECT id, "user", total FROM "`+name+`"`); got != "(o1,otto,43)" {
		t.Errorf("the table has %q", got)
	}
	query = `SELECT "user", id, total FROM "` + name + `_by_user" ORDER BY id`
	if got := textOf(t, s.DB, query); got != "(otto,o1,43) (otto,o2,0)" {
		t.Errorf("the index has %q", got)
	}
}

// Every value that is put comes back with the same bytes, in each way in which Postgres reads it, and the sessions may
// show times and numbers as they like.
func TestPostgresColumnsRoundTrip(t *testing.T) {
	s, name := openDeclared(t)
	config, err := pgx.ParseConfig(os.Getenv("WANDLER_PG_DSN"))
	if err != nil {
		t.Fatal(err)
	}
	for setting, value := range map[string]string{"timezone": "Asia/Kolkata", "datestyle": "SQL, DMY",
		"intervalstyle": "iso_8601", "extra_float_digits": "-15", "bytea_output": "escape"} {
		config.RuntimeParams[setting] = value
	}
	strange := &Postgres{DB: stdlib.OpenDB(*config), Table: s.Table}
	defer strange.DB.Close()
	rng := rand.New(rand.NewSource(time.Now().UnixNano()))
	for round := range 30 {
		var writes []Write
		rows := map[string]string{}
		for i := range 50 {
			key := fmt.Sprint(round, "-", i, "-", randomText(rng))
			plains := randomPlains(rng)
			rows[key] = valueOfRow(plains...)
			writes = append(writes, putRow(name, key, plains...)...)
		}
		stores := []*Postgres{s, strange}
		if got := stores[round%2].Commit(nil, nil, writes); got != Committed {
			t.Fatalf("Commit = %d", got)
		}
		var places []place
		var reads []Read
		for _, w := range writes {
			places = append(places, place{w.Table, w.Key})
			reads = append(reads, Read{w.Table, w.Key, rows[w.Key], true})
		}
		for _, s := range stores {
			contents, err := s.readAll(places)
			if err != nil {
				t.Fatal(err)
			}
			for i, p := range places {
				if got := contents[i]; !got.found || got.value != rows[p.key] {
					t.Errorf("%+v: %q, %t, and not %q", p, got.value, got.found, rows[p.key])
				}
			}
			for _, writes := range [][]Write{nil, {{Table: "other", Key: "x"}}} {
				if got := s.Commit(reads, nil, writes); got != Committed {
					t.Errorf("Commit with what was put = %d", got)
				}
			}
			for _, p := range places[:10] {
				if got, found, err := s.Get(p.table, p.key); got != rows[p.key] || !found || err != nil {
					t.Errorf("Get(%q, %q) = %q, %t, %v, and not %q", p.table, p.key, got, found, err, rows[p.key])
				}
			}
			all, err := s.List(name, fmt.Sprint(round, "-"), 50)
			if err != nil || len(all) != 50 {
				t.Errorf("List: %d rows, %v", len(all), err)
			}
			for _, row := range all {
				if row.Value != rows[row.Key] {
					t.Errorf("List has %q for %q, and not %q", row.Value, row.Key, rows[row.Key])
				}
			}
		}
	}
}

// A transaction that puts what is no row writes nothing at all.
func TestPostgresColumnsRefuses(t *testing.T) {
	s, name := openDeclared(t)
	row := valueOfRow("anna", "42", "9", "1")
	first := append(putRow(name, "o1", "anna", "42", "9", "1"), Write{Table: "other", Key: "x"})
	if got := s.Commit(nil, nil, first); got != Committed {
		t.Fatalf("Commit = %d", got)
	}
	state := func() string {
		text := textOf(t, s.DB, "SELECT tab, k, v FROM "+s.Table+" ORDER BY tab, k")
		for _, r := range everyKind(name).relations() {
			text += textOf(t, s.DB, "SELECT * FROM "+r.name+" ORDER BY id")
		}
		return text
	}
	before := state()
	for _, w := range []Write{
		{Table: name, Key: "o1", Value: "anna"},
		{Table: name, Key: "o1", Value: ""},
		{Table: name, Key: "o1", Value: row + " "},
		{Table: name, Key: "o1", Value: valueOfRow("anna", "042", "9", "1")},
		{Table: name, Key: "o1", Value: valueOfRow("anna\x00", "42", "9", "1")},
		{Table: name, Key: "o1", Value: valueOfRow("\xff", "42", "9", "1")},
		{Table: name, Key: "o1", Value: valueOfRow("anna", "9223372036854775808", "9", "1")},
		{Table: name, Key: "o1", Value: valueOfRow("anna", "42", "253402300800", "1")},
		{Table: name, Key: "o1", Value: valueOfRow("anna", "42", "9", "2")},
		{Table: name, Key: "\xff", Value: row},
		{Table: name, Key: "a\x00", Value: row},
		{Table: name + "/user/otto", Key: "o1", Value: row},
		{Table: name + "/user/\xff", Key: "o1", Value: valueOfRow("\xff", "42", "9", "1")},
		{Table: name + "/total/042", Key: "o1", Value: row},
		{Table: name + "/", Key: "o1", Value: row},
		{Table: name + "/user", Key: "o1", Value: row},
		{Table: name + "/id/o1", Key: "o1", Value: row},
		{Table: name + "/", Key: "o1", Delete: true},
	} {
		good := putRow(name, "o2", "otto", "1", "2", "0")
		good = append(good, Write{Table: "other", Key: "x", Value: "new"}, Write{Table: name, Key: "o1", Delete: true})
		if got := s.Commit(nil, nil, slices.Insert(good, 3, w)); got != Failed {
			t.Errorf("Commit with %+v = %d", w, got)
		}
		h, err := s.Hold()
		if err != nil {
			t.Fatal(err)
		}
		if _, _, err := h.GetForUpdate("other", "x"); err != nil {
			t.Fatal(err)
		}
		if got := h.Commit(nil, nil, append(good, w)); got != Failed {
			t.Errorf("Commit of a Holder with %+v = %d", w, got)
		}
		if after := state(); after != before {
			t.Fatalf("after %+v there is\n%s, and not\n%s", w, after, before)
		}
	}
	if n := s.DB.Stats().InUse; n != 0 {
		t.Errorf("%d connections are still in use", n)
	}
	// What cannot be there is not there, and that stays so. To remove it changes nothing.
	absent := []Read{{Table: name, Key: "\xff"}, {Table: name, Key: "a\x00"}, {Table: name + "/total/x", Key: "o1"},
		{Table: name + "/total/042", Key: "o1"}, {Table: name + "/user/\xff", Key: "o1"}}
	empty := []Page{{Table: name + "/total/x", Limit: 5}, {Table: name + "/total/x", After: "\xff"}}
	var removals []Write
	for _, r := range absent {
		if value, found, err := s.Get(r.Table, r.Key); value != "" || found || err != nil {
			t.Errorf("Get(%q, %q) = %q, %t, %v", r.Table, r.Key, value, found, err)
		}
		removals = append(removals, Write{Table: r.Table, Key: r.Key, Delete: true})
		for _, writes := range [][]Write{nil, removals, {{Table: "other", Key: "x"}}} {
			if got := s.Commit(absent, empty, writes); got != Committed {
				t.Errorf("Commit with absent keys and %d writes = %d", len(writes), got)
			}
			r.Found = true
			if got := s.Commit([]Read{r}, nil, writes); got != Failed {
				t.Errorf("Commit with %+v and %d writes = %d", r, len(writes), got)
			}
			if got := s.Commit(nil, []Page{{name + "/total/x", "", 5, []Row{{"o1", row}}}}, writes); got != Failed {
				t.Errorf("Commit with a row of a table that can have none and %d writes = %d", len(writes), got)
			}
		}
	}
	if rows, err := s.List(name+"/total/x", "", 5); len(rows) != 0 || err != nil {
		t.Errorf("List of a table that can have no rows = %q, %v", rows, err)
	}
	if got := s.Commit(absent, nil, removals); got != Committed {
		t.Errorf("Commit of removals only = %d", got)
	}
	// Here there is no answer.
	for _, after := range []string{"\xff", "a\x00"} {
		if rows, err := s.List(name, after, 5); err == nil {
			t.Errorf("List after %q = %q", after, rows)
		}
		for _, writes := range [][]Write{nil, {{Table: "other", Key: "x"}}} {
			if got := s.Commit(nil, []Page{{Table: name, After: after, Limit: 5}}, writes); got != Failed {
				t.Errorf("Commit with the page after %q = %d", after, got)
			}
		}
	}
	for _, table := range []string{"/", "/user", "/id/o1", "/users/anna"} {
		if _, _, err := s.Get(name+table, "o1"); err == nil {
			t.Errorf("Get in %q: no error", table)
		}
		if _, err := s.List(name+table, "", 5); err == nil {
			t.Errorf("List of %q: no error", table)
		}
		if got := s.Commit([]Read{{Table: name + table, Key: "o1"}}, nil, nil); got != Failed {
			t.Errorf("Commit with a read in %q = %d", table, got)
		}
		v, err := s.View()
		if err != nil {
			t.Fatal(err)
		}
		if _, err := v.List(name+table, "", 5); err == nil {
			t.Errorf("List of %q in a view: no error", table)
		}
		v.End()
	}
	if after := state(); after != before {
		t.Errorf("at the end there is\n%s, and not\n%s", after, before)
	}
}

// Postgres answers as Memory does, for random transactions on declared tables and another one. The columns have the
// names that the statements of Postgres use, and some that mean something in SQL.
func TestPostgresColumnsLikeMemory(t *testing.T) {
	for _, names := range [][5]string{{"id", "user", "total", "end", "open"}, {"v", "k", "t", "p", "number"},
		{"k", "v", "tab", "excluded", "select"}, {"page", "order", "value", "ctid_", "where"}} {
		t.Run(names[0], func(t *testing.T) {
			db, table := openPostgres(t)
			shape := everyKind(table + "_rows")
			for i, name := range names {
				shape.Columns[i].Name = name
			}
			declareFor(t, db, shape)
			s, m := &Postgres{DB: db, Table: table}, NewMemory()
			rng := rand.New(rand.NewSource(2))
			keys := []string{"", "A", "B", "a", "ab", "b", "Z", "1", "10", "2", "~", "é", "è", "ß", "日", "😀", "\uffff", "_", " "}
			plains := func() []string {
				return []string{[]string{"", "x", "X", "é", "a/b"}[rng.Intn(5)], fmt.Sprint(rng.Intn(3)),
					fmt.Sprint(rng.Intn(3) * lastSecond / 2), fmt.Sprint(rng.Intn(2))}
			}
			pick := func() (string, string) { // a table, and a value that it can have
				row := plains()
				i := rng.Intn(6)
				if i == 5 {
					return "other", fmt.Sprint(rng.Int())
				}
				if i == 0 {
					return shape.Name, valueOfRow(row...)
				}
				return shape.Name + "/" + names[i] + "/" + row[i-1], valueOfRow(row...)
			}
			key := func() string { return keys[rng.Intn(len(keys))] }
			outcomes := map[uint64]int{}
			for range 400 {
				var reads []Read
				var pages []Page
				var writes []Write
				for range rng.Intn(4) {
					table, _ := pick()
					r := Read{Table: table, Key: key()}
					r.Value, r.Found, _ = m.Get(r.Table, r.Key)
					if value, found, err := s.Get(r.Table, r.Key); value != r.Value || found != r.Found || err != nil {
						t.Fatalf("Get(%q, %q) = %q, %t, %v, and not %q, %t", r.Table, r.Key, value, found, err, r.Value, r.Found)
					}
					reads = append(reads, r)
				}
				for range rng.Intn(3) {
					table, _ := pick()
					p := Page{Table: table, After: key(), Limit: uint64(rng.Intn(8))}
					if rng.Intn(2) == 0 {
						p.After, p.Limit = "", 100
					}
					p.Rows, _ = m.List(p.Table, p.After, p.Limit)
					if rows, err := s.List(p.Table, p.After, p.Limit); !slices.Equal(rows, p.Rows) || err != nil {
						t.Fatalf("List(%q, %q, %d) = %q, %v, and not %q", p.Table, p.After, p.Limit, rows, err, p.Rows)
					}
					pages = append(pages, p)
				}
				for range rng.Intn(6) {
					table, value := pick()
					writes = append(writes, Write{Table: table, Key: key(), Value: value, Delete: rng.Intn(4) == 0})
				}
				// Something may have changed since it was read.
				if rng.Intn(2) == 0 {
					table, value := pick()
					change := []Write{{Table: table, Key: key(), Value: value}}
					if len(reads) > 0 && rng.Intn(2) == 0 {
						change[0] = Write{Table: reads[0].Table, Key: reads[0].Key, Delete: true}
					}
					if got := s.Commit(nil, nil, change); got != Committed || m.Commit(nil, nil, change) != Committed {
						t.Fatalf("Commit = %d", got)
					}
				}
				commit := s.Commit
				if rng.Intn(2) == 0 {
					h, err := s.Hold()
					if err != nil {
						t.Fatal(err)
					}
					table, _ := pick()
					if _, _, err := h.GetForUpdate(table, key()); err != nil {
						t.Fatal(err)
					}
					commit = h.Commit
				}
				got, want := commit(reads, pages, writes), m.Commit(reads, pages, writes)
				if got != want {
					t.Fatalf("Commit(%+v, %+v, %+v) = %d, and not %d", reads, pages, writes, got, want)
				}
				outcomes[got]++
			}
			t.Logf("outcomes: %v", outcomes)
			if outcomes[Committed] < 50 || outcomes[Failed] < 20 {
				t.Error("the transactions are too much alike")
			}
		})
	}
}

// A table may have only a key, an index may have all columns in its id, and a text may be long.
func TestPostgresFewColumns(t *testing.T) {
	db, table := openPostgres(t)
	only, two := table+"_only", table+"_two"
	declareFor(t, db, Shape{only, []ShapeColumn{{"id", ofText}}, nil})
	declareFor(t, db, Shape{two, []ShapeColumn{{"id", ofText}, {"n", ofInt}}, []uint64{1}})
	s := &Postgres{DB: db, Table: table}
	writes := []Write{{Table: only, Key: "b"}, {Table: only, Key: "a"}, {Table: two + "/n/7", Key: "b", Value: "1:7"}}
	for range 2 {
		if got := s.Commit(nil, nil, writes); got != Committed {
			t.Errorf("Commit = %d", got)
		}
	}
	if got := s.Commit(nil, nil, []Write{{Table: only, Key: "c", Value: "0:"}}); got != Failed {
		t.Errorf("Commit of what is no row = %d", got)
	}
	if rows, err := s.List(only, "", 5); !slices.Equal(rows, []Row{{"a", ""}, {"b", ""}}) || err != nil {
		t.Errorf("List = %q, %v", rows, err)
	}
	if rows, err := s.List(two+"/n/7", "", 5); !slices.Equal(rows, []Row{{"b", "1:7"}}) || err != nil {
		t.Errorf("List = %q, %v", rows, err)
	}
	long := table + "_long"
	declareFor(t, db, Shape{long, []ShapeColumn{{"id", ofText}, {"body", ofText}}, nil})
	value := valueOfRow(strings.Repeat("é:1", 1<<20))
	if got := s.Commit(nil, nil, []Write{{Table: long, Key: "a", Value: value}}); got != Committed {
		t.Errorf("Commit of a long text = %d", got)
	}
	if got, found, err := s.Get(long, "a"); got != value || !found || err != nil {
		t.Errorf("Get returns %d bytes, and not %d, %t, %v", len(got), len(value), found, err)
	}
}

// Of two transactions that list the rows of a value in an index and then each add one, one fails. One that adds a row
// with another value makes nobody fail.
func TestPostgresColumnsPageConflict(t *testing.T) {
	s, name := openDeclared(t)
	add := func(key string, user string) []Write { return putRow(name, key, user, "1", "1", "1")[:2] }
	s.Commit(nil, nil, add("b", "anna"))
	c := newClient(s)
	for _, test := range []struct {
		other []Write
		want  uint64
	}{
		{add("c", "otto"), Committed},
		{add("d", "anna"), Failed},
		{[]Write{{Table: name + "/user/anna", Key: "b", Delete: true}}, Failed},
		{[]Write{{Table: name + "/user/anna", Key: "b", Value: valueOfRow("anna", "2", "1", "1")}}, Failed},
		{[]Write{{Table: name + "/user/anna", Key: "a", Delete: true}}, Committed},
	} {
		x := c.Begin()
		c.List(x, name+"/user/anna", "", 10)
		if got := s.Commit(nil, nil, test.other); got != Committed {
			t.Fatalf("Commit = %d", got)
		}
		c.Write(x, Write{Table: "other", Key: "x"})
		if got := c.Commit(x); got != test.want {
			t.Errorf("after %+v, Commit = %d", test.other, got)
		}
	}
	for round := range 100 {
		user := fmt.Sprint("user ", round)
		var outcomes [2]uint64
		var wg sync.WaitGroup
		for i := range outcomes {
			wg.Go(func() {
				outcomes[i] = s.Commit(nil, []Page{{Table: name + "/user/" + user, Limit: 10}}, add(fmt.Sprint(round, "-", i), user))
			})
		}
		wg.Wait()
		rows, err := s.List(name+"/user/"+user, "", 10)
		if err != nil || len(rows) != 1 || outcomes[0]+outcomes[1] != Committed+Failed {
			t.Fatalf("outcomes %d, rows %q, %v", outcomes, rows, err)
		}
	}
}

// Transactions that lock a row of a declared table wait for each other, and none fails.
func TestPostgresColumnsForUpdate(t *testing.T) {
	s, name := openDeclared(t)
	s.DB.SetMaxOpenConns(4)
	c := newClient(s)
	const goroutines, each = 8, 30
	s.locate(name) // otherwise all connections may be in use when the tables are to be made
	var wg sync.WaitGroup
	for range goroutines {
		wg.Go(func() {
			for range each {
				x := c.Begin()
				value, found := c.GetForUpdate(x, name, "one")
				n := 0
				if found {
					plains, isRow := parse(s.uses.relations[0].fields, value)
					if _, err := fmt.Sscan(plains[1], &n); !isRow || err != nil {
						t.Errorf("%q, %v", value, err)
					}
				}
				c.Get(x, "other", "one")
				c.Write(x, Write{Table: fmt.Sprint(name, "/total/", n), Key: "one", Delete: true})
				value = valueOfRow("", fmt.Sprint(n+1), "0", "0")
				c.Write(x, Write{Table: fmt.Sprint(name, "/total/", n+1), Key: "one", Value: value})
				c.Write(x, Write{Table: name, Key: "one", Value: value})
				if got := c.Commit(x); got != Committed {
					t.Errorf("Commit = %d", got)
				}
			}
		})
	}
	wg.Wait()
	for _, table := range []string{name, name + "_by_total"} {
		if got := textOf(t, s.DB, `SELECT id, total FROM "`+table+`"`); got != fmt.Sprintf("(one,%d)", goroutines*each) {
			t.Errorf("%s has %q", table, got)
		}
	}
	if n := s.DB.Stats().InUse; n != 0 {
		t.Errorf("%d connections are still in use", n)
	}
}

// A view sees declared tables as of its moment too, also if their SQL tables were made after it.
func TestPostgresColumnsView(t *testing.T) {
	s, name := openDeclared(t)
	before, err := s.View()
	if err != nil {
		t.Fatal(err)
	}
	s.Commit(nil, nil, putRow(name, "a", "anna", "1", "1", "1"))
	v, err := s.View()
	if err != nil {
		t.Fatal(err)
	}
	s.Commit(nil, nil, append(putRow(name, "b", "anna", "1", "1", "1"), Write{Table: name, Key: "a", Delete: true}))
	for _, test := range []struct {
		view View
		want []Row
	}{{before, nil}, {v, []Row{{"a", valueOfRow("anna", "1", "1", "1")}}}} {
		for _, table := range []string{name, name + "/user/anna", name + "/open/1"} {
			if rows, err := test.view.List(table, "", 5); !slices.Equal(rows, test.want) || err != nil {
				t.Errorf("List(%q) = %q, %v, and not %q", table, rows, err, test.want)
			}
			if _, found, err := test.view.Get(table, "a"); found != (test.want != nil) || err != nil {
				t.Errorf("Get(%q) = %t, %v", table, found, err)
			}
		}
		if err := test.view.End(); err != nil {
			t.Error(err)
		}
	}
}

// One statement answers for declared tables, their indexes and other tables, each key with its own value.
func TestPostgresColumnsTogether(t *testing.T) {
	s, name := openDeclared(t)
	db, _ := openPostgres(t)
	second := s.Table + "_second"
	declareFor(t, db, everyKind(second))
	m := NewMemory()
	var places []place
	for i := range 40 {
		plains := []string{fmt.Sprint("user ", i%3), fmt.Sprint(i), fmt.Sprint(i * 1000), fmt.Sprint(i % 2)}
		writes := append(putRow(name, fmt.Sprint(i), plains...), putRow(second, fmt.Sprint(i), plains...)...)
		writes = append(writes, Write{Table: "other", Key: fmt.Sprint(i), Value: fmt.Sprint("v", i)})
		if got := s.Commit(nil, nil, writes); got != Committed || m.Commit(nil, nil, writes) != Committed {
			t.Fatalf("Commit = %d", got)
		}
		for _, w := range writes {
			places = append(places, place{w.Table, w.Key}, place{w.Table, "absent"}, place{w.Table, "\xff"})
		}
	}
	rng := rand.New(rand.NewSource(3))
	for _, size := range []int{0, 1, 2, 3, 10, 100, maxKeys} {
		for range 10 {
			rng.Shuffle(len(places), func(i, j int) { places[i], places[j] = places[j], places[i] })
			contents, err := s.readAll(places[:size])
			if err != nil || len(contents) != size {
				t.Fatalf("%d contents for %d places, %v", len(contents), size, err)
			}
			for i, p := range places[:size] {
				if value, found, _ := m.Get(p.table, p.key); contents[i] != (content{value, found}) {
					t.Errorf("%+v: %+v, and not %q, %t", p, contents[i], value, found)
				}
			}
		}
	}
	// One that asks for what is nowhere does not make the others fail.
	defer func(before int) { askers = before }(askers)
	askers = 1
	var wg sync.WaitGroup
	for g := range 200 {
		wg.Go(func() {
			if g%10 == 0 {
				if _, _, err := s.Get(name+"/", "1"); err == nil {
					t.Error("no error")
				}
				return
			}
			p := places[g]
			value, found, err := s.Get(p.table, p.key)
			if want, isThere, _ := m.Get(p.table, p.key); value != want || found != isThere || err != nil {
				t.Errorf("Get(%q, %q) = %q, %t, %v", p.table, p.key, value, found, err)
			}
		})
	}
	wg.Wait()
}

// The statements for a declared table are prepared where they are missing, and the transaction keeps its locks.
func TestPostgresColumnsPrepares(t *testing.T) {
	db, table := openPostgres(t)
	name := table + "_rows"
	declareFor(t, db, everyKind(name))
	s, err := OpenPostgres("pgx", os.Getenv("WANDLER_PG_DSN"), table)
	if err != nil {
		t.Fatal(err)
	}
	defer s.DB.Close()
	s.DB.SetMaxOpenConns(1)
	query := "SELECT count(*) FROM pg_class WHERE relkind = 'r' AND relname LIKE '" + name + "%'"
	if got := textOf(t, db, query); got != "(5)" {
		t.Errorf("OpenPostgres has made %q tables", got)
	}
	const all = 4 * 6 // for the undeclared ones, the table and four indexes
	writes := putRow(name, "a", "anna", "1", "1", "1")
	commit := func() uint64 { return s.Commit(nil, nil, writes) }
	held := func() uint64 {
		h, err := s.Hold()
		if err != nil {
			t.Fatal(err)
		}
		if _, _, err := h.GetForUpdate("other", "x"); err != nil {
			t.Fatal(err)
		}
		return h.Commit(nil, nil, writes)
	}
	relations := s.relations()
	for _, test := range []struct {
		name      string
		isMissing []*relation
		commit    func() uint64
	}{
		{"Commit, first", nil, commit},
		{"Commit, one is missing", relations[2:3], commit},
		{"Commit, those of the declared table are missing", relations[1:], commit},
		{"Commit, all are missing", relations, commit},
		{"Holder, nothing is missing", nil, held},
		{"Holder, one is missing", relations[3:4], held},
		{"Holder, those of the declared table are missing", relations[1:], held},
		{"Holder, all are missing", relations, held},
	} {
		for _, r := range test.isMissing {
			for _, p := range r.prepared() {
				if _, err := s.DB.Exec("DEALLOCATE " + r.statement(p.verb)); err != nil {
					t.Fatal(err)
				}
			}
		}
		if got := test.commit(); got != Committed {
			t.Errorf("%s: Commit = %d", test.name, got)
		}
		if own, _ := countPrepared(t, s); own != all {
			t.Errorf("%s: %d statements of Commit are prepared", test.name, own)
		}
	}
	// A connection that is made later has them from the start.
	s.DB.SetMaxIdleConns(0)
	if own, _ := countPrepared(t, s); own != all {
		t.Errorf("a new connection: %d statements of Commit are prepared", own)
	}
}

// A Holder keeps its lock while its Commit prepares statements.
func TestPostgresColumnsKeepsLocks(t *testing.T) {
	s, name := openDeclared(t)
	h, err := s.Hold()
	if err != nil {
		t.Fatal(err)
	}
	if _, _, err := h.GetForUpdate("other", "x"); err != nil {
		t.Fatal(err)
	}
	// Its Commit finds that the statements of the declared table are missing, and then waits for this lock.
	blocker, err := s.DB.Begin()
	if err != nil {
		t.Fatal(err)
	}
	defer blocker.Rollback()
	if _, err := blocker.Exec(lockOne(lockNumber(name, "a"), true)); err != nil {
		t.Fatal(err)
	}
	outcome := make(chan uint64)
	go func() { outcome <- h.Commit(nil, nil, putRow(name, "a", "anna", "1", "1", "1")) }()
	waitFor(t, func() bool {
		return textOf(t, s.DB, "SELECT count(*) FROM pg_stat_activity WHERE application_name = '"+s.Table+
			"' AND wait_event_type = 'Lock'") == "(1)"
	})
	var isFree bool
	err = blocker.QueryRow("SELECT pg_try_advisory_xact_lock($1)", lockNumber("other", "x")).Scan(&isFree)
	if err != nil || isFree {
		t.Errorf("the lock of the Holder is free: %t, %v", isFree, err)
	}
	blocker.Rollback()
	if got := <-outcome; got != Committed {
		t.Errorf("Commit = %d", got)
	}
}

// With one connection, a transaction that has it cannot wait for the tables of a declaration. It fails, and the next
// one finds them.
func TestPostgresColumnsOneConnection(t *testing.T) {
	defer func(before time.Duration) { patience = before }(patience)
	patience = 200 * time.Millisecond
	s, name := openDeclared(t)
	s.DB.SetMaxOpenConns(1)
	c := newClient(s)
	outcomes := []uint64{}
	for range 2 {
		x := c.Begin()
		c.GetForUpdate(x, "other", "x")
		c.Get(x, name, "a")
		c.Write(x, Write{Table: name, Key: "a", Value: valueOfRow("anna", "1", "1", "1")})
		outcomes = append(outcomes, c.Commit(x))
		waitFor(t, func() bool { return len(s.relations()) > 1 })
	}
	if !slices.Equal(outcomes, []uint64{Failed, Committed}) {
		t.Errorf("outcomes %d", outcomes)
	}
}

// Several servers that start at the same time make the tables together.
func TestPostgresColumnsAtOnce(t *testing.T) {
	for range 10 {
		first, name := openDeclared(t)
		var wg sync.WaitGroup
		for g := range 8 {
			s := &Postgres{DB: first.DB, Table: first.Table}
			wg.Go(func() {
				if got := s.Commit(nil, nil, putRow(name, fmt.Sprint(g), "anna", "1", "1", "1")); got != Committed {
					t.Errorf("Commit = %d", got)
				}
			})
		}
		wg.Wait()
		if rows, err := first.List(name+"/user/anna", "", 10); len(rows) != 8 || err != nil {
			t.Errorf("%d rows, %v", len(rows), err)
		}
	}
}

// If the database has something else under the name of a declared table, no call uses it, and the log says why once.
func TestPostgresColumnsWrongTable(t *testing.T) {
	const columns = `id text COLLATE "C" NOT NULL, "user" text COLLATE "C" NOT NULL, total bigint NOT NULL,
		"end" timestamptz NOT NULL`
	for name, test := range map[string]struct {
		before string // $T is the name of the declared table, and $KV that of the undeclared ones
		want   string // in the log, or "" if the table can be used
	}{
		"right":               {`CREATE TABLE $T (` + columns + `, open boolean NOT NULL, PRIMARY KEY (id))`, ""},
		"a column is missing": {`CREATE TABLE $T (` + columns + `, PRIMARY KEY (id))`, `has ("id" text COLLATE "C" NOT NULL, "user"`},
		"one more column":     {`CREATE TABLE $T (` + columns + `, open boolean NOT NULL, more int, PRIMARY KEY (id))`, `"more" integer`},
		"a dropped column": {`CREATE TABLE $T (` + columns + `, more int, open boolean NOT NULL, PRIMARY KEY (id));
			ALTER TABLE $T DROP COLUMN more`, ""},
		"another type":  {`CREATE TABLE $T (` + columns + `, open int NOT NULL, PRIMARY KEY (id))`, `"open" integer`},
		"another name":  {`CREATE TABLE $T (` + columns + `, "Open" boolean NOT NULL, PRIMARY KEY (id))`, `"Open"`},
		"a NULL":        {`CREATE TABLE $T (` + columns + `, open boolean, PRIMARY KEY (id))`, `"open" boolean, `},
		"no key":        {`CREATE TABLE $T (` + columns + `, open boolean NOT NULL)`, `has ()`},
		"another key":   {`CREATE TABLE $T (` + columns + `, open boolean NOT NULL, PRIMARY KEY (id, total))`, `("id", "total")`},
		"another order": {`CREATE TABLE $T (open boolean NOT NULL, ` + columns + `, PRIMARY KEY (id))`, `has ("open"`},
		"another collation": {`CREATE TABLE $T (` + strings.Replace(columns, `COLLATE "C"`, "", 1) +
			`, open boolean NOT NULL, PRIMARY KEY (id))`, `COLLATE "default"`},
		"a view":              {`CREATE VIEW $T AS SELECT 1 AS id`, "has ()"},
		"another index":       {`CREATE TABLE $T_by_total (id text PRIMARY KEY)`, `_by_total" has`},
		"rows from before":    {`INSERT INTO $KV VALUES ('$T', 'a', 'b')`, "has rows of"},
		"an index of before":  {`INSERT INTO $KV VALUES ('$T/user/anna', 'a', 'b')`, "has rows of"},
		"rows of other names": {`INSERT INTO $KV VALUES ('$T_2', 'a', 'b'), ('$T-', 'a', 'b'), ('$T0', 'a', 'b')`, ""},
	} {
		t.Run(name, func(t *testing.T) {
			logged := logOf(t)
			s, name := openDeclared(t)
			t.Cleanup(func() { s.DB.Exec("DROP VIEW " + name) }) // an error if there is none
			if _, err := s.DB.Exec(strings.NewReplacer("$T", name, "$KV", s.Table).Replace(test.before)); err != nil {
				t.Fatal(err)
			}
			row := putRow(name, "a", "anna", "1", "1", "1")
			if test.want == "" {
				if got := s.Commit(nil, nil, row); got != Committed || logged.String() != "" {
					t.Errorf("Commit = %d, and the log has %q", got, logged)
				}
				return
			}
			for range 2 {
				if got := s.Commit(nil, nil, append(row, Write{Table: "other", Key: "x"})); got != Failed {
					t.Errorf("Commit = %d", got)
				}
				if got := s.Commit([]Read{{Table: name, Key: "x"}}, []Page{{Table: name, Limit: 1}}, nil); got != Failed {
					t.Errorf("Commit that only reads = %d", got)
				}
				if _, _, err := s.Get(name, "x"); err == nil {
					t.Error("Get: no error")
				}
				if _, err := s.List(name+"/user/anna", "", 5); err == nil {
					t.Error("List: no error")
				}
			}
			if got := logged.String(); strings.Count(got, "\n") != 1 || !strings.Contains(got, test.want) {
				t.Errorf("the log has %q, and not once %q", got, test.want)
			}
			// The rest goes on.
			if got := s.Commit(nil, nil, []Write{{Table: "other", Key: "y"}}); got != Committed {
				t.Errorf("Commit without the table = %d", got)
			}
		})
	}
}

// logOf returns what the test writes to the log from now on.
func logOf(t *testing.T) *bytes.Buffer {
	var logged bytes.Buffer
	log.SetOutput(&logged)
	t.Cleanup(func() { log.SetOutput(os.Stderr) })
	return &logged
}

// In a database whose encoding is not UTF8 no declared table is used. A user who may not make tables can use those that
// are there.
func TestPostgresColumnsDatabases(t *testing.T) {
	admin, table := openPostgres(t)
	exec := func(db *sql.DB, statement string) {
		t.Helper()
		if _, err := db.Exec(statement); err != nil {
			t.Fatal(err)
		}
	}
	open := func(change func(*pgx.ConnConfig)) *sql.DB {
		config, err := pgx.ParseConfig(os.Getenv("WANDLER_PG_DSN"))
		if err != nil {
			t.Fatal(err)
		}
		change(config)
		db := stdlib.OpenDB(*config)
		t.Cleanup(func() { db.Close() })
		return db
	}
	name := table + "_rows"
	declareFor(t, admin, everyKind(name))
	row := putRow(name, "a", "anna", "1", "1", "1")

	exec(admin, "CREATE DATABASE "+table+" ENCODING 'SQL_ASCII' LOCALE 'C' TEMPLATE template0")
	t.Cleanup(func() { admin.Exec("DROP DATABASE " + table + " WITH (FORCE)") })
	ascii := open(func(config *pgx.ConnConfig) { config.Database = table })
	exec(ascii, "CREATE TABLE kv (tab BYTEA NOT NULL, k BYTEA NOT NULL, v BYTEA NOT NULL, PRIMARY KEY (tab, k))")
	logged := logOf(t)
	s := &Postgres{DB: ascii, Table: "kv"}
	if got := s.Commit(nil, nil, row); got != Failed || !strings.Contains(logged.String(), "SQL_ASCII") {
		t.Errorf("Commit = %d, and the log has %q", got, logged)
	}
	if got := s.Commit(nil, nil, []Write{{Table: "other", Key: "\xff", Value: "1"}}); got != Committed {
		t.Errorf("Commit to another table = %d", got)
	}

	role := table + "_role"
	exec(admin, "CREATE ROLE "+role+" LOGIN")
	t.Cleanup(func() { admin.Exec("DROP OWNED BY " + role + "; DROP ROLE " + role) })
	exec(admin, "GRANT SELECT, INSERT, UPDATE, DELETE ON "+table+" TO "+role)
	poor := &Postgres{DB: open(func(config *pgx.ConnConfig) { config.User = role }), Table: table}
	logged.Reset()
	for range 2 {
		if got := poor.Commit(nil, nil, row); got != Failed {
			t.Errorf("Commit of a user who may not make the tables = %d", got)
		}
	}
	if got := logged.String(); strings.Count(got, "\n") != 1 || !strings.Contains(got, "permission denied") {
		t.Errorf("the log has %q", got)
	}
	if got := (&Postgres{DB: admin, Table: table}).Commit(nil, nil, row); got != Committed {
		t.Errorf("Commit of the owner = %d", got)
	}
	exec(admin, "GRANT SELECT, INSERT, UPDATE, DELETE ON ALL TABLES IN SCHEMA public TO "+role)
	if got := poor.Commit(nil, nil, row); got != Committed {
		t.Errorf("Commit when the tables are there = %d, and the log has %q", got, logged)
	}
}

// Every statement finds its rows with the index of the primary key, also when a table has many.
func TestPostgresColumnsUseTheIndex(t *testing.T) {
	db, table := openPostgres(t)
	name := table + "_rows"
	declareFor(t, db, everyKind(name))
	s, err := OpenPostgres("pgx", os.Getenv("WANDLER_PG_DSN"), table)
	if err != nil {
		t.Fatal(err)
	}
	defer s.DB.Close()
	s.DB.SetMaxOpenConns(1)
	if _, err := db.Exec(strings.ReplaceAll(`CREATE TEMP TABLE numbers AS SELECT generate_series(1, 20000) AS n;
		INSERT INTO $T SELECT n::text, 'anna', n, to_timestamp(n), true FROM numbers;
		INSERT INTO $T_by_user SELECT 'anna', n::text, n, to_timestamp(n), true FROM numbers;
		INSERT INTO $T_by_total SELECT n % 10, n::text, 'anna', to_timestamp(n), true FROM numbers;
		ANALYZE $T, $T_by_user, $T_by_total`, "$T", name)); err != nil {
		t.Fatal(err)
	}
	// work returns how many rows PostgreSQL has looked at, in the tables and in their indexes.
	work := func() (n int) {
		t.Helper()
		if _, err := s.DB.Exec("SELECT pg_stat_force_next_flush()"); err != nil {
			t.Fatal(err)
		}
		if err := db.QueryRow(`SELECT sum(seq_tup_read) + sum(idx_tup_fetch) FROM pg_stat_user_tables WHERE relname LIKE $1`,
			name+"%").Scan(&n); err != nil {
			t.Fatal(err)
		}
		return n
	}
	before := work()
	const rounds, page = 10, 5
	for i := range rounds { // PostgreSQL keeps a plan from the sixth time on
		key := fmt.Sprint(10000 + i*10)
		var reads []Read
		for _, table := range []string{name, name + "/user/anna", name + "/total/0"} {
			value, found, err := s.Get(table, key)
			if !found || err != nil {
				t.Fatalf("Get(%q, %q) = %t, %v", table, key, found, err)
			}
			reads = append(reads, Read{table, key, value, true})
			p := Page{Table: table, After: key, Limit: page}
			if p.Rows, err = s.List(table, key, page); err != nil || len(p.Rows) != page {
				t.Fatalf("List(%q) = %q, %v", table, p.Rows, err)
			}
			writes := []Write{{Table: table, Key: key, Value: value}, {Table: table, Key: "absent", Delete: true}}
			if got := s.Commit(reads, []Page{p}, writes); got != Committed {
				t.Fatalf("Commit = %d", got)
			}
			if got := s.Commit(reads, []Page{p}, nil); got != Committed {
				t.Fatalf("Commit that only reads = %d", got)
			}
			if got := s.Commit(reads, nil, nil); got != Committed {
				t.Fatalf("Commit with keys only = %d", got)
			}
		}
	}
	got := work() - before
	t.Logf("%d rows were looked at", got)
	if most := rounds * 3 * (1 + 3*page + 3*3 + 1) * 2; got > most {
		t.Errorf("%d rows were looked at, more than %d", got, most)
	}
}

// Every character that a text can have comes back with the same bytes, and keys are in the order of their bytes.
func TestPostgresColumnsEveryCharacter(t *testing.T) {
	s, name := openDeclared(t)
	texts := []string{"", " ", "a", "a ", "a  ", "A", "\t", "a\n", "é", "e\u0301", strings.Repeat("é ", 1<<20)}
	var text strings.Builder
	for r := rune(1); r <= utf8.MaxRune; r++ {
		if utf8.ValidRune(r) {
			text.WriteRune(r)
		}
		if r%5000 == 0 || r == utf8.MaxRune {
			texts = append(texts, text.String())
			text.Reset()
		}
	}
	var writes []Write
	var reads []Read
	for i, text := range texts {
		value := valueOfRow(text, "1", "1", "1")
		writes = append(writes, Write{Table: name, Key: fmt.Sprint("text ", i), Value: value})
		reads = append(reads, Read{name, fmt.Sprint("text ", i), value, true})
	}
	if got := s.Commit(nil, nil, writes); got != Committed {
		t.Fatalf("Commit = %d", got)
	}
	for i, r := range reads {
		if value, found, err := s.Get(name, r.Key); value != r.Value || !found || err != nil {
			t.Errorf("the text %d, of %d bytes, comes back as another one: %t, %v", i, len(texts[i]), found, err)
		}
	}
	if got := s.Commit(reads, nil, []Write{{Table: "other", Key: "x"}}); got != Committed {
		t.Errorf("Commit with what was put = %d", got)
	}

	keys := []string{"a", "a ", "a/", "a/b", "a0", "A", "é", "e\u0301", "\u007f", "\u0080", "\uffff", "\U00010000"}
	for r := rune(1); r <= utf8.MaxRune; r += 397 {
		if utf8.ValidRune(r) {
			keys = append(keys, string(r), string(r)+"/1")
		}
	}
	slices.Sort(keys)
	keys = slices.Compact(keys)
	// A transaction holds a lock for each key that it writes, and PostgreSQL has room for 6400 unless it is set otherwise.
	for some := range slices.Chunk(keys, 200) {
		writes = nil
		for _, key := range some {
			writes = append(writes, putRow(name, key, "b/c", "7", "7", "0")...)
		}
		if got := s.Commit(nil, nil, writes); got != Committed {
			t.Fatalf("Commit = %d", got)
		}
	}
	for _, table := range []string{"/user/b/c", "/total/7", "/end/7", "/open/0"} {
		got := []string{}
		for after, isLast := "", false; !isLast; {
			rows, err := s.List(name+table, after, 1000)
			if err != nil {
				t.Fatal(err)
			}
			for _, row := range rows {
				got = append(got, row.Key)
				after = row.Key
			}
			isLast = len(rows) < 1000
		}
		if !slices.Equal(got, keys) {
			t.Errorf("%s: the pages have %d keys, and not the %d keys in the order of their bytes", table, len(got), len(keys))
		}
	}
}

// A declared table may have a name that means something in SQL. The other tables go on with it, also on new connections.
func TestPostgresColumnsNames(t *testing.T) {
	for _, name := range []string{"excluded", "select", "user", "t", "p", "page", "text"} {
		t.Run(name, func(t *testing.T) {
			db, table := openPostgres(t)
			if got := textOf(t, db, "SELECT to_regclass('public.\""+name+"\"')"); got != "()" {
				t.Skip("the database has a table with this name")
			}
			declareFor(t, db, everyKind(name))
			s, err := OpenPostgres("pgx", os.Getenv("WANDLER_PG_DSN"), table)
			if err != nil {
				t.Fatal(err)
			}
			defer s.DB.Close()
			s.DB.SetMaxIdleConns(0) // each call has a new connection
			row := putRow(name, "a", "anna", "1", "1", "1")
			for range 2 {
				if got := s.Commit(nil, nil, append(row, Write{Table: "other", Key: "x"})); got != Committed {
					t.Errorf("Commit = %d", got)
				}
			}
			if value, found, err := s.Get(name+"/user/anna", "a"); value != row[0].Value || !found || err != nil {
				t.Errorf("Get = %q, %t, %v", value, found, err)
			}
			if got := s.Commit(nil, nil, []Write{{Table: "other", Key: "x"}}); got != Committed {
				t.Errorf("Commit without the table = %d", got)
			}
		})
	}
}

// A server that ends while it makes the tables leaves none of them. The next call makes them all.
func TestPostgresColumnsHalfMade(t *testing.T) {
	logged := logOf(t)
	s, name := openDeclared(t)
	// Somebody makes the last table, so that s waits there.
	blocker, err := s.DB.Begin()
	if err != nil {
		t.Fatal(err)
	}
	defer blocker.Rollback()
	if _, err := blocker.Exec(`CREATE TABLE "` + name + `_by_open" (x int)`); err != nil {
		t.Fatal(err)
	}
	row := putRow(name, "a", "anna", "1", "1", "1")
	outcome := make(chan uint64, 1)
	go func() { outcome <- s.Commit(nil, nil, row) }()
	waiting := " FROM pg_stat_activity WHERE application_name = '" + s.Table + "' AND wait_event_type = 'Lock'"
	waitFor(t, func() bool { return textOf(t, s.DB, "SELECT count(*)"+waiting) == "(1)" })
	textOf(t, s.DB, "SELECT pg_terminate_backend(pid, 5000)"+waiting)
	if got := <-outcome; got != Failed {
		t.Errorf("Commit = %d", got)
	}
	tables := "SELECT count(*) FROM pg_class WHERE relkind = 'r' AND relname LIKE '" + name + "%'"
	if got := textOf(t, s.DB, tables); got != "(0)" {
		t.Errorf("%s tables are left", got)
	}
	blocker.Rollback()
	if got := s.Commit(nil, nil, row); got != Committed {
		t.Errorf("Commit = %d, and the log has %q", got, logged)
	}
	if got := textOf(t, s.DB, tables); got != "(5)" {
		t.Errorf("there are %s tables", got)
	}
}

// The Store of a database with declared tables cannot be changed while the one Store has rows that the other does not
// read.
func TestPostgresColumnsKinds(t *testing.T) {
	db, table := openPostgres(t)
	name := table + "_rows"
	declareFor(t, db, everyKind(name))
	dsn := os.Getenv("WANDLER_PG_DSN")
	stopped := func() { // PostgreSQL ends a session a moment after its connection is closed
		waitFor(t, func() bool {
			return textOf(t, db, "SELECT count(*) FROM pg_locks WHERE locktype = 'advisory' AND objsubid = 2 AND objid = '"+
				table+"'::regclass::oid") == "(0)"
		})
	}
	commit := func(s Store, writes []Write) {
		t.Helper()
		if got := s.Commit(nil, nil, writes); got != Committed {
			t.Errorf("Commit = %d", got)
		}
	}

	locks, err := OpenPostgres("pgx", dsn, table)
	if err != nil {
		t.Fatal(err)
	}
	commit(locks, putRow(name, "a", "anna", "1", "1", "1"))
	locks.DB.Close()
	stopped()
	for _, r := range everyKind(name).relations() {
		if _, err := OpenSerializable("pgx", dsn, table); err == nil || !strings.Contains(err.Error(), r.name) {
			t.Errorf("OpenSerializable with rows in %s: %v", r.name, err)
		}
		stopped()
		if _, err := db.Exec("DELETE FROM " + r.name); err != nil {
			t.Fatal(err)
		}
	}
	serial, err := OpenSerializable("pgx", dsn, table)
	if err != nil {
		t.Fatalf("OpenSerializable when the tables are empty: %v", err)
	}
	commit(serial, putRow(name, "b", "anna", "1", "1", "1"))
	serial.DB.Close()
	stopped()

	// The other way round, the Postgres opens, as the other tables can be used.
	logged := logOf(t)
	if locks, err = OpenPostgres("pgx", dsn, table); err != nil {
		t.Fatal(err)
	}
	defer locks.DB.Close()
	if _, _, err := locks.Get(name, "b"); err == nil || !strings.Contains(logged.String(), "has rows of") {
		t.Errorf("Get of a row that SQL has put: %v, and the log has %q", err, logged)
	}
	commit(locks, []Write{{Table: "other", Key: "x"}})
}
