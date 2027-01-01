package store

import (
	"context"
	"database/sql"
	"database/sql/driver"
	"errors"
	"fmt"
	"io"
	"strconv"
	"strings"
	"sync"
	"testing"
)

// A fakeDB is a database for the tests of SQL. It understands the four statements that SQL
// sends, and runs one transaction at a time. Its fields say what goes wrong next.
type fakeDB struct {
	lock sync.Mutex // held by the transaction that is running
	rows map[[2]string]string

	mu         sync.Mutex // protects the rest
	failBegin  bool
	failQuery  bool
	failExec   bool
	commitErr  error
	commitDoes bool // with commitErr: the transaction is committed all the same
	levels     []driver.IsolationLevel
	statements []string
	numbered   bool
}

// A stateError is an error with an SQLSTATE, as the drivers of PostgreSQL return.
type stateError string

func (e stateError) Error() string    { return "SQLSTATE " + string(e) }
func (e stateError) SQLState() string { return string(e) }

func (db *fakeDB) Open(string) (driver.Conn, error) { return &fakeConn{db: db}, nil }

type fakeConn struct {
	db     *fakeDB
	staged map[[2]string]string // the rows as the open transaction has changed them
}

func (c *fakeConn) Prepare(string) (driver.Stmt, error) { return nil, errors.New("not used") }
func (c *fakeConn) Close() error                        { return nil }
func (c *fakeConn) Begin() (driver.Tx, error)           { return nil, errors.New("not used") }

func (c *fakeConn) BeginTx(_ context.Context, options driver.TxOptions) (driver.Tx, error) {
	c.db.mu.Lock()
	fail := c.db.failBegin
	c.db.failBegin = false
	c.db.levels = append(c.db.levels, options.Isolation)
	c.db.mu.Unlock()
	if fail {
		return nil, errors.New("cannot begin")
	}
	c.db.lock.Lock()
	c.staged = map[[2]string]string{}
	for key, value := range c.db.rows {
		c.staged[key] = value
	}
	return c, nil
}

func (c *fakeConn) Commit() error {
	defer c.db.lock.Unlock()
	c.db.mu.Lock()
	err, does := c.db.commitErr, c.db.commitDoes
	c.db.commitErr, c.db.commitDoes = nil, false
	c.db.mu.Unlock()
	if err == nil || does {
		c.db.rows = c.staged
	}
	return err
}

func (c *fakeConn) Rollback() error {
	c.db.lock.Unlock()
	return nil
}

// check notes the statement, and fails if it is not written for the table and the kind of
// parameters that the test expects, or if the test asked for a failure.
func (c *fakeConn) check(text string, want string, args []driver.NamedValue, fail *bool) ([]string, error) {
	c.db.mu.Lock()
	defer c.db.mu.Unlock()
	c.db.statements = append(c.db.statements, text)
	if !c.db.numbered {
		want = strings.NewReplacer("$1", "?", "$2", "?", "$3", "?").Replace(want)
	}
	if text != want {
		return nil, fmt.Errorf("statement %q, not %q", text, want)
	}
	if *fail {
		*fail = false
		return nil, errors.New("statement failed")
	}
	var strs []string
	for _, arg := range args {
		if limit, ok := arg.Value.(int64); ok && arg.Ordinal == 3 {
			strs = append(strs, strconv.FormatInt(limit, 10))
			continue
		}
		bytes, ok := arg.Value.([]byte)
		if !ok || bytes == nil {
			return nil, fmt.Errorf("argument %v is not a string of bytes", arg.Value)
		}
		strs = append(strs, string(bytes))
	}
	return strs, nil
}

func (c *fakeConn) QueryContext(_ context.Context, text string, args []driver.NamedValue) (driver.Rows, error) {
	if text == "SELECT 1" && c.db.numbered {
		_, err := c.check(text, text, args, &c.db.failQuery)
		return &fakeOnes{left: 1, values: []driver.Value{int64(1)}}, err
	}
	if strings.Contains(text, "sqlite_version") {
		want := "SELECT sqlite_version(), (SELECT count(*) FROM (SELECT 1 FROM docs LIMIT 1))"
		_, err := c.check(text, want, args, &c.db.failQuery)
		return &fakeOnes{left: 1, values: []driver.Value{"3", int64(1)}}, err
	}
	if strings.HasPrefix(text, "SELECT k") {
		strs, err := c.check(text, "SELECT k, v FROM docs WHERE tab = $1 AND k > $2 ORDER BY k LIMIT $3", args,
			&c.db.failQuery)
		if err != nil {
			return nil, err
		}
		limit, err := strconv.ParseUint(strs[2], 10, 64)
		return &fakePage{rows: (&Memory{rows: c.staged}).page(strs[0], strs[1], limit)}, err
	}
	strs, err := c.check(text, "SELECT v FROM docs WHERE tab = $1 AND k = $2", args, &c.db.failQuery)
	if err != nil {
		return nil, err
	}
	value, found := c.staged[[2]string{strs[0], strs[1]}]
	return &fakeRows{value: value, left: found}, nil
}

func (c *fakeConn) ExecContext(_ context.Context, text string, args []driver.NamedValue) (driver.Result, error) {
	if strings.HasPrefix(text, "SET TRANSACTION") && c.db.numbered {
		_, err := c.check(text, "SET TRANSACTION READ ONLY, DEFERRABLE", args, &c.db.failExec)
		return driver.RowsAffected(0), err
	}
	if strings.HasPrefix(text, "DELETE") {
		strs, err := c.check(text, "DELETE FROM docs WHERE tab = $1 AND k = $2", args, &c.db.failExec)
		if err != nil {
			return nil, err
		}
		delete(c.staged, [2]string{strs[0], strs[1]})
		return driver.RowsAffected(1), nil
	}
	strs, err := c.check(text, "INSERT INTO docs (tab, k, v) VALUES ($1, $2, $3)", args, &c.db.failExec)
	if err != nil {
		return nil, err
	}
	if _, found := c.staged[[2]string{strs[0], strs[1]}]; found {
		return nil, errors.New("duplicate key")
	}
	c.staged[[2]string{strs[0], strs[1]}] = strs[2]
	return driver.RowsAffected(1), nil
}

// fakeOnes are left rows with the same values.
type fakeOnes struct {
	left   int
	values []driver.Value
}

func (r *fakeOnes) Columns() []string { return make([]string, len(r.values)) }
func (r *fakeOnes) Close() error      { return nil }

func (r *fakeOnes) Next(dest []driver.Value) error {
	if r.left == 0 {
		return io.EOF
	}
	r.left--
	copy(dest, r.values)
	return nil
}

type fakeRows struct {
	value string
	left  bool
}

func (r *fakeRows) Columns() []string { return []string{"v"} }
func (r *fakeRows) Close() error      { return nil }
func (r *fakeRows) Next(dest []driver.Value) error {
	if !r.left {
		return io.EOF
	}
	r.left = false
	dest[0] = []byte(r.value)
	return nil
}

type fakePage struct{ rows []Row }

func (r *fakePage) Columns() []string { return []string{"k", "v"} }
func (r *fakePage) Close() error      { return nil }
func (r *fakePage) Next(dest []driver.Value) error {
	if len(r.rows) == 0 {
		return io.EOF
	}
	dest[0], dest[1] = []byte(r.rows[0].Key), []byte(r.rows[0].Value)
	r.rows = r.rows[1:]
	return nil
}

var fakes int

// openFake returns a SQL on a new fakeDB.
func openFake(t *testing.T, numbered bool) (*SQL, *fakeDB) {
	t.Helper()
	db := &fakeDB{rows: map[[2]string]string{}, numbered: numbered}
	fakes++
	name := fmt.Sprintf("fake%d", fakes)
	sql.Register(name, db)
	handle, err := sql.Open(name, "")
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { handle.Close() })
	return &SQL{DB: handle, Table: "docs", Numbered: numbered}, db
}

func TestSQL(t *testing.T) {
	for _, numbered := range []bool{false, true} {
		s, db := openFake(t, numbered)
		if got, found, err := s.Get("a", "x"); got != "" || found || err != nil {
			t.Errorf("Get of a missing key = %q, %v, %v", got, found, err)
		}
		writes := []Write{{Table: "a", Key: "x", Value: "1"}, {Table: "a", Key: "y", Value: ""},
			{Table: "", Key: "", Value: "empty"}, {Table: "a", Key: "x", Value: "2"},
			{Table: "a", Key: "z", Value: "3"}, {Table: "a", Key: "z", Delete: true}}
		if got := s.Commit([]Read{{Table: "a", Key: "x"}}, nil, writes); got != Committed {
			t.Fatalf("Commit = %d", got)
		}
		want := map[[2]string]string{{"a", "x"}: "2", {"a", "y"}: "", {"", ""}: "empty"}
		if fmt.Sprint(db.rows) != fmt.Sprint(want) {
			t.Errorf("rows %v, not %v", db.rows, want)
		}
		if got, found, err := s.Get("a", "y"); got != "" || !found || err != nil {
			t.Errorf("Get of an empty value = %q, %v, %v", got, found, err)
		}
		if got, found, err := s.Get("", ""); got != "empty" || !found || err != nil {
			t.Errorf("Get of the empty key = %q, %v, %v", got, found, err)
		}

		// Reads that do not hold: another value, a key that is there, a key that is not.
		for _, read := range []Read{{Table: "a", Key: "x", Value: "1", Found: true},
			{Table: "a", Key: "x"}, {Table: "a", Key: "w", Value: "", Found: true}} {
			reads := []Read{{Table: "a", Key: "y", Found: true}, read}
			if got := s.Commit(reads, nil, []Write{{Table: "a", Key: "x", Value: "9"}}); got != Failed {
				t.Errorf("Commit with the read %+v = %d", read, got)
			}
		}
		if got, _, _ := s.Get("a", "x"); got != "2" {
			t.Errorf("a failed Commit wrote: x = %q", got)
		}
		// Reads that hold, and no writes.
		reads := []Read{{Table: "a", Key: "x", Value: "2", Found: true}, {Table: "a", Key: "w"}}
		if got := s.Commit(reads, nil, nil); got != Committed {
			t.Errorf("Commit without writes = %d", got)
		}
		for _, level := range db.levels {
			if level != driver.IsolationLevel(sql.LevelSerializable) {
				t.Errorf("isolation level %d", level)
			}
		}
		if len(db.levels) == 0 || len(db.statements) == 0 {
			t.Error("the database was not used")
		}
	}

}

func TestSQLFailures(t *testing.T) {
	s, db := openFake(t, true)
	write := []Write{{Table: "a", Key: "x", Value: "new"}}
	old := func() {
		t.Helper()
		if got, found, err := s.Get("a", "x"); got != "old" || !found || err != nil {
			t.Errorf("x = %q, %v, %v", got, found, err)
		}
	}
	if got := s.Commit(nil, nil, []Write{{Table: "a", Key: "x", Value: "old"}}); got != Committed {
		t.Fatalf("Commit = %d", got)
	}

	db.failBegin = true
	if _, _, err := s.Get("a", "x"); err == nil {
		t.Error("Get, when no transaction begins: no error")
	}
	db.failQuery = true
	if _, _, err := s.Get("a", "x"); err == nil {
		t.Error("Get, when the query fails: no error")
	}
	db.commitErr = errors.New("connection lost")
	if _, _, err := s.Get("a", "x"); err == nil {
		t.Error("Get, when its transaction does not commit: no error")
	}

	db.failBegin = true
	if got := s.Commit(nil, nil, write); got != Failed {
		t.Errorf("Commit, when no transaction begins = %d", got)
	}
	db.failQuery = true
	if got := s.Commit([]Read{{Table: "a", Key: "x", Value: "old", Found: true}}, nil, write); got != Failed {
		t.Errorf("Commit, when a query fails = %d", got)
	}
	db.failExec = true
	if got := s.Commit(nil, nil, write); got != Failed {
		t.Errorf("Commit, when a write fails = %d", got)
	}
	old()

	// The database says that it rolled back.
	for _, state := range []string{"40001", "40P01"} {
		db.commitErr = fmt.Errorf("commit: %w", stateError(state))
		if got := s.Commit(nil, nil, write); got != Failed {
			t.Errorf("Commit, when the database rolled back (%s) = %d", state, got)
		}
		old()
	}
	// Any other answer, or none: unknown, whether the database committed or not.
	for _, err := range []error{errors.New("connection lost"), stateError("40003"), stateError("57P01")} {
		for _, does := range []bool{false, true} {
			db.commitErr, db.commitDoes = err, does
			if got := s.Commit(nil, nil, write); got != Unknown {
				t.Errorf("Commit, when COMMIT fails with %v = %d", err, got)
			}
			if got := s.Commit(nil, nil, []Write{{Table: "a", Key: "x", Value: "old"}}); got != Committed {
				t.Fatalf("Commit = %d", got)
			}
		}
	}
}

func TestSQLConcurrent(t *testing.T) {
	s, _ := openFake(t, true)
	counts(t, s, func() string {
		got, _, _ := s.Get("a", "n")
		return got
	})
}
