//go:build pgx

package store

import (
	"os"
	"strconv"
	"testing"
)

// countPrepared returns how many statements the only connection of s has prepared, of Commit and in all.
func countPrepared(t *testing.T, s *Postgres) (own int, all int) {
	t.Helper()
	if err := s.DB.QueryRow(`SELECT count(*) FILTER (WHERE name LIKE 'wandler\_%'), count(*)
		FROM pg_prepared_statements`).Scan(&own, &all); err != nil {
		t.Fatal(err)
	}
	return own, all
}

// A Commit prepares its statements on a connection that does not have them, and is carried out once.
func TestPostgresPreparesWhatIsMissing(t *testing.T) {
	db, table := openPostgres(t)
	db.SetMaxOpenConns(1)
	s := &Postgres{DB: db, Table: table}
	c := newClient(s)
	forget := func() {
		for _, p := range s.undeclared().prepared() {
			if _, err := db.Exec("DEALLOCATE " + s.undeclared().statement(p.verb)); err != nil {
				t.Fatal(err)
			}
		}
	}
	get := func(forUpdate bool) func(uint64) (string, bool) {
		return func(x uint64) (string, bool) { return c.read(x, "a", "count", forUpdate) }
	}
	for i, test := range []struct {
		name     string
		get      func(x uint64) (string, bool)
		isMissed bool
	}{
		{"Commit, new connection", get(false), false},
		{"Commit, prepared", get(false), false},
		{"Commit, forgotten", get(false), true},
		{"GetForUpdate, prepared", get(true), false},
		{"GetForUpdate, forgotten", get(true), true},
	} {
		if test.isMissed {
			forget()
		}
		x := c.Begin()
		value, _ := test.get(x)
		if value != "" && value != strconv.Itoa(i) {
			t.Errorf("%s: the count is %q", test.name, value)
		}
		c.Write(x, Write{Table: "a", Key: "count", Value: strconv.Itoa(i + 1)})
		if got := c.Commit(x); got != Committed {
			t.Errorf("%s: Commit = %d", test.name, got)
		}
		if own, _ := countPrepared(t, s); own != 4 {
			t.Errorf("%s: %d statements of Commit are prepared", test.name, own)
		}
		if _, err := db.Exec("ROLLBACK"); err != nil { // a warning, if the transaction has ended
			t.Error(err)
		}
	}
	if value, _, err := s.Get("a", "count"); value != "5" || err != nil {
		t.Errorf("at the end the count is %q, %v", value, err)
	}
}

// OpenPostgres prepares the statements of Commit on each connection, for its table.
func TestPostgresPreparesAtOnce(t *testing.T) {
	_, table := openPostgres(t)
	s, err := OpenPostgres("pgx", os.Getenv("WANDLER_PG_DSN"), table)
	if err != nil {
		t.Fatal(err)
	}
	defer s.DB.Close()
	s.DB.SetMaxOpenConns(1)
	if own, _ := countPrepared(t, s); own != 4 {
		t.Errorf("%d statements of Commit are prepared", own)
	}
	if other := (&Postgres{Table: table + "x"}); other.expect() == s.expect() {
		t.Error("two tables have one name for a prepared statement")
	}
}

// What a connection keeps does not grow with the number of calls: a driver prepares a statement with a new text, which
// takes one more round trip.
func TestPostgresStatementsStayTheSame(t *testing.T) {
	db, table := openPostgres(t)
	db.SetMaxOpenConns(1)
	s := &Postgres{DB: db, Table: table}
	before := 0
	for i := range 4 {
		for n := range 5 {
			key := strconv.Itoa(5*i + n)
			_, found, err := s.Get("a", key)
			if found || err != nil {
				t.Fatalf("Get: %t, %v", found, err)
			}
			reads := make([]Read, n)
			for j := range reads {
				reads[j] = Read{Table: "a", Key: key + "-" + strconv.Itoa(j)}
			}
			page := Page{Table: "a", After: key, Limit: uint64(n + 1)}
			if page.Rows, err = s.List(page.Table, page.After, page.Limit); err != nil {
				t.Fatal(err)
			}
			v, err := s.View()
			if err != nil {
				t.Fatal(err)
			}
			if _, err := v.List("a", key, uint64(n+1)); err != nil {
				t.Error(err)
			}
			if err := v.End(); err != nil {
				t.Error(err)
			}
			if got := s.Commit(reads, nil, nil); got != Committed {
				t.Errorf("Commit = %d", got)
			}
			if got := s.Commit(reads, []Page{page}, nil); got != Committed {
				t.Errorf("Commit with a page = %d", got)
			}
			if got := s.Commit(reads, []Page{page}, []Write{{Table: "a", Key: key, Value: key}}); got != Committed {
				t.Errorf("Commit with a page and a write = %d", got)
			}
		}
		_, all := countPrepared(t, s)
		if i > 0 && all != before {
			t.Errorf("%d statements are prepared, and before there were %d", all, before)
		}
		before = all
	}
	t.Logf("%d statements are prepared", before)
}

// Every Commit compares and writes strings byte by byte, whatever they are, in each of the ways in which they are sent.
func TestPostgresAllBytes(t *testing.T) {
	db, table := openPostgres(t)
	s := &Postgres{DB: db, Table: table}
	every := ""
	for b := range 256 {
		every += string([]byte{byte(b)})
	}
	strange := []string{"", "NULL", `\x41`, `"`, `'`, `\`, `{a,b}`, "\x00", "A", every}
	var writes []Write
	var reads []Read
	for _, key := range strange {
		for _, value := range strange {
			w := Write{Table: "t" + key, Key: value, Value: value + key}
			writes = append(writes, w)
			reads = append(reads, Read{w.Table, w.Key, w.Value, true})
		}
	}
	absent := Read{Table: "t", Key: "absent"}
	if got := s.Commit([]Read{absent}, nil, writes); got != Committed {
		t.Fatalf("the first Commit = %d", got)
	}
	nobody := []Write{{Table: "other", Key: "x", Value: "y"}}
	for _, r := range reads {
		value, found, err := s.Get(r.Table, r.Key)
		if value != r.Value || !found || err != nil {
			t.Fatalf("Get(%q, %q) = %q, %t, %v", r.Table, r.Key, value, found, err)
		}
	}
	page := Page{Table: "t", Limit: 100}
	var err error
	if page.Rows, err = s.List("t", "", 100); err != nil || len(page.Rows) != len(strange)-1 { // without the key ""
		t.Fatalf("%d rows, %v", len(page.Rows), err)
	}
	for _, pages := range [][]Page{nil, {page}} {
		for _, writes := range [][]Write{nil, nobody} {
			if got := s.Commit(append(reads, absent), pages, writes); got != Committed {
				t.Errorf("Commit = %d, %d pages, %d writes", got, len(pages), len(writes))
			}
			for i := range strange {
				wrong := append([]Read{absent}, reads...)
				wrong[i+1].Value += "\x00"
				if got := s.Commit(wrong, pages, writes); got != Failed {
					t.Errorf("Commit = %d although %q has another value", got, wrong[i+1].Key)
				}
				wrong[i+1] = Read{Table: reads[i].Table, Key: reads[i].Key}
				if got := s.Commit(wrong, pages, writes); got != Failed {
					t.Errorf("Commit = %d although there is %q", got, wrong[i+1].Key)
				}
			}
			if got := s.Commit([]Read{{"t", "absent", "", true}}, pages, writes); got != Failed {
				t.Errorf("Commit = %d although a key is not there", got)
			}
		}
	}
}

// The plans that PostgreSQL keeps do not read the whole table, although they were made when it was small.
func TestPostgresUsesTheIndex(t *testing.T) {
	db, table := openPostgres(t)
	s, err := OpenPostgres("pgx", os.Getenv("WANDLER_PG_DSN"), table)
	if err != nil {
		t.Fatal(err)
	}
	defer s.DB.Close()
	s.DB.SetMaxOpenConns(1)
	// scans returns how often the whole table was read.
	scans := func() (n int) {
		t.Helper()
		if _, err := s.DB.Exec("SELECT pg_stat_force_next_flush()"); err != nil {
			t.Fatal(err)
		}
		if err := db.QueryRow("SELECT seq_scan FROM pg_stat_user_tables WHERE relname = $1", table).Scan(&n); err != nil {
			t.Fatal(err)
		}
		return n
	}
	if got := s.Commit(nil, nil, []Write{{Table: "a", Key: "x", Value: "1"}}); got != Committed {
		t.Fatalf("Commit = %d", got)
	}
	if _, err := db.Exec("VACUUM ANALYZE " + table); err != nil {
		t.Fatal(err)
	}
	before := scans()
	for i := range 10 { // PostgreSQL keeps a plan from the sixth time on
		key := strconv.Itoa(i)
		if _, _, err := s.Get("a", key); err != nil {
			t.Fatal(err)
		}
		if _, err := s.List("a", key, 10); err != nil {
			t.Fatal(err)
		}
		absent := Read{Table: "a", Key: key}
		if got := s.Commit([]Read{absent, {Table: "b", Key: key}}, nil, nil); got != Committed {
			t.Fatalf("Commit = %d", got)
		}
		if got := s.Commit([]Read{absent}, nil, []Write{{Table: "a", Key: key}, {Table: "c", Key: key, Delete: true}}); got != Committed {
			t.Fatalf("Commit = %d", got)
		}
	}
	if after := scans(); after != before {
		t.Errorf("the whole table was read %d times", after-before)
	}
}
