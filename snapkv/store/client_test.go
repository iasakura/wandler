package store

import (
	"errors"
	"testing"
)

// A flaky Store is a Memory whose next calls can be made to fail.
type flaky struct {
	*Memory
	failBegin bool
	failGet   bool
	// What the next Commit returns, and whether it writes first. Committed is the usual behaviour.
	next   uint64
	writes bool
}

func (f *flaky) Begin() (Txn, error) {
	if f.failBegin {
		f.failBegin = false
		return nil, errors.New("cannot begin")
	}
	tx, _ := f.Memory.Begin()
	return &flakyTxn{Txn: tx, f: f}, nil
}

type flakyTxn struct {
	Txn
	f       *flaky
	aborted bool
}

func (x *flakyTxn) Get(table string, key string) (string, bool, error) {
	if x.f.failGet {
		x.f.failGet = false
		return "", false, errors.New("cannot read")
	}
	return x.Txn.Get(table, key)
}

func (x *flakyTxn) Commit(writes []Write) uint64 {
	next, write := x.f.next, x.f.writes
	x.f.next, x.f.writes = Committed, false
	if next == Committed {
		return x.Txn.Commit(writes)
	}
	if write {
		x.Txn.Commit(writes)
	}
	return next
}

func (x *flakyTxn) Abort() {
	x.aborted = true
	x.Txn.Abort()
}

func (c *Client) Put(t uint64, table string, key string, value string) {
	c.Write(t, Write{Table: table, Key: key, Value: value})
}

func (c *Client) Delete(t uint64, table string, key string) {
	c.Write(t, Write{Table: table, Key: key, Delete: true})
}

// value returns what a new transaction of m reads.
func value(t *testing.T, m *Memory, table string, key string) string {
	t.Helper()
	tx, _ := m.Begin()
	got, found, _ := tx.Get(table, key)
	if !found {
		return "(none)"
	}
	return got
}

func TestSnapshot(t *testing.T) {
	c := NewClient()
	m := NewMemory()
	m.Set("a", "x", "1")
	c.Use(m)

	// A transaction reads its snapshot, also after another has committed.
	reader := c.Begin()
	writer := c.Begin()
	c.Put(writer, "a", "x", "2")
	c.Put(writer, "a", "y", "new")
	c.Delete(writer, "a", "z")
	if got := c.Commit(writer); got != Committed {
		t.Fatalf("Commit = %d", got)
	}
	if got, found := c.Get(reader, "a", "x"); got != "1" || !found {
		t.Errorf("Get in the old snapshot = %q, %v", got, found)
	}
	if got, found := c.Get(reader, "a", "y"); got != "" || found {
		t.Errorf("Get of a key that was set later = %q, %v", got, found)
	}
	if got, found := c.Get(reader, "b", "x"); got != "" || found {
		t.Errorf("Get in another table = %q, %v", got, found)
	}
	if got := c.Commit(reader); got != Committed {
		t.Errorf("Commit of a transaction that only read = %d", got)
	}
	if got := value(t, m, "a", "x"); got != "2" {
		t.Errorf("x = %q", got)
	}

	// It does not see what it has Put itself.
	tx := c.Begin()
	c.Put(tx, "a", "x", "3")
	if got, _ := c.Get(tx, "a", "x"); got != "2" {
		t.Errorf("Get sees a Put of its transaction: %q", got)
	}
	c.Abort(tx)
	if got := value(t, m, "a", "x"); got != "2" {
		t.Errorf("x after Abort = %q", got)
	}

	// The writes are made in their order.
	tx = c.Begin()
	c.Put(tx, "a", "p", "1")
	c.Delete(tx, "a", "p")
	c.Delete(tx, "a", "q")
	c.Put(tx, "a", "q", "2")
	c.Commit(tx)
	if got := value(t, m, "a", "p"); got != "(none)" {
		t.Errorf("p = %q", got)
	}
	if got := value(t, m, "a", "q"); got != "2" {
		t.Errorf("q = %q", got)
	}
}

func TestFirstCommitterWins(t *testing.T) {
	c := NewClient()
	m := NewMemory()
	m.Set("a", "x", "1")
	c.Use(m)

	// Two transactions write the same key: the second to commit fails.
	first, second := c.Begin(), c.Begin()
	c.Put(first, "a", "x", "first")
	c.Put(second, "a", "x", "second")
	if got := c.Commit(first); got != Committed {
		t.Fatalf("the first Commit = %d", got)
	}
	if got := c.Commit(second); got != Failed {
		t.Errorf("the second Commit = %d", got)
	}
	if got := value(t, m, "a", "x"); got != "first" {
		t.Errorf("x = %q", got)
	}

	// A removal is a write, and so is a write of the value that the key has.
	first, second = c.Begin(), c.Begin()
	c.Delete(first, "a", "x")
	c.Put(second, "a", "x", "again")
	c.Commit(first)
	if got := c.Commit(second); got != Failed {
		t.Errorf("Commit after a removal = %d", got)
	}
	first, second = c.Begin(), c.Begin()
	c.Put(first, "a", "y", "same")
	c.Put(second, "a", "y", "same")
	c.Commit(first)
	if got := c.Commit(second); got != Failed {
		t.Errorf("Commit of the same value = %d", got)
	}

	// A transaction that began after the other committed does not conflict with it.
	later := c.Begin()
	c.Put(later, "a", "y", "later")
	if got := c.Commit(later); got != Committed {
		t.Errorf("Commit of a later transaction = %d", got)
	}
}

// Two transactions read the same keys and write different ones: both commit. This is write
// skew, which snapshot isolation allows. Writing back the key that was only read prevents it.
func TestWriteSkew(t *testing.T) {
	c := NewClient()
	m := NewMemory()
	m.Set("oncall", "a", "yes")
	m.Set("oncall", "b", "yes")
	c.Use(m)

	off := func(tx uint64, doctor string, other string, safely bool) {
		a, _ := c.Get(tx, "oncall", "a")
		b, _ := c.Get(tx, "oncall", "b")
		if a == "yes" && b == "yes" {
			c.Put(tx, "oncall", doctor, "no")
			if safely {
				c.Put(tx, "oncall", other, "yes")
			}
		}
	}
	first, second := c.Begin(), c.Begin()
	off(first, "a", "b", false)
	off(second, "b", "a", false)
	if c.Commit(first) != Committed || c.Commit(second) != Committed {
		t.Fatal("the transactions that write different keys did not both commit")
	}
	if value(t, m, "oncall", "a") != "no" || value(t, m, "oncall", "b") != "no" {
		t.Error("write skew did not happen")
	}

	m.Set("oncall", "a", "yes")
	m.Set("oncall", "b", "yes")
	first, second = c.Begin(), c.Begin()
	off(first, "a", "b", true)
	off(second, "b", "a", true)
	if c.Commit(first) != Committed {
		t.Fatal("the first Commit failed")
	}
	if got := c.Commit(second); got != Failed {
		t.Errorf("the second Commit, which writes what it read = %d", got)
	}
	if value(t, m, "oncall", "b") != "yes" {
		t.Error("nobody is on call")
	}
}

func TestFailures(t *testing.T) {
	c := NewClient()

	// Without a database every transaction fails.
	tx := c.Begin()
	if got, found := c.Get(tx, "a", "x"); got != "" || found {
		t.Errorf("Get without a database = %q, %v", got, found)
	}
	if got := c.Commit(tx); got != Failed {
		t.Errorf("Commit without a database = %d", got)
	}

	f := &flaky{Memory: NewMemory(), next: Committed}
	f.Set("a", "x", "1")
	c.Use(f)

	// A transaction that is not open.
	if got := c.Commit(tx); got != Failed {
		t.Errorf("a second Commit = %d", got)
	}
	if got, found := c.Get(tx, "a", "x"); got != "" || found {
		t.Errorf("Get after Commit = %q, %v", got, found)
	}
	c.Put(tx, "a", "x", "late")
	c.Abort(tx)

	// Begin fails: the transaction reads nothing and does not commit.
	f.failBegin = true
	tx = c.Begin()
	if got, found := c.Get(tx, "a", "x"); got != "" || found {
		t.Errorf("Get after a failed Begin = %q, %v", got, found)
	}
	if got := c.Commit(tx); got != Failed {
		t.Errorf("Commit after a failed Begin = %d", got)
	}

	// A Get fails: so do the later ones, and Commit, also without writes.
	tx = c.Begin()
	f.failGet = true
	if got, found := c.Get(tx, "a", "x"); got != "" || found {
		t.Errorf("a failed Get = %q, %v", got, found)
	}
	if got, found := c.Get(tx, "a", "x"); got != "" || found {
		t.Errorf("Get after a failed Get = %q, %v", got, found)
	}
	if got := c.Commit(tx); got != Failed {
		t.Errorf("Commit after a failed Get = %d", got)
	}
	tx = c.Begin()
	f.failGet = true
	c.Get(tx, "a", "x")
	c.Put(tx, "a", "x", "2")
	if got := c.Commit(tx); got != Failed {
		t.Errorf("Commit with writes after a failed Get = %d", got)
	}
	if got := value(t, f.Memory, "a", "x"); got != "1" {
		t.Errorf("x = %q", got)
	}

	// The database refuses the commit.
	tx = c.Begin()
	c.Put(tx, "a", "x", "2")
	f.next = Failed
	if got := c.Commit(tx); got != Failed {
		t.Errorf("a refused Commit = %d", got)
	}

	// A transaction that writes nothing is committed without the database.
	tx = c.Begin()
	c.Get(tx, "a", "x")
	f.next = Unknown
	if got := c.Commit(tx); got != Committed {
		t.Errorf("Commit without writes = %d", got)
	}
	f.next = Committed
}

func TestUnknown(t *testing.T) {
	for _, written := range []bool{false, true} {
		c := NewClient()
		f := &flaky{Memory: NewMemory(), next: Committed}
		f.Set("a", "x", "1")
		c.Use(f)

		open := c.Begin()
		c.Get(open, "a", "x")
		tx := c.Begin()
		c.Put(tx, "a", "x", "2")
		f.next, f.writes = Unknown, written
		if got := c.Commit(tx); got != Unknown {
			t.Fatalf("Commit = %d", got)
		}
		want := "1"
		if written {
			want = "2"
		}
		if got := value(t, f.Memory, "a", "x"); got != want {
			t.Errorf("x = %q, want %q", got, want)
		}

		// From now on the database is not asked.
		if got, found := c.Get(open, "a", "x"); got != "" || found {
			t.Errorf("Get after Unknown = %q, %v", got, found)
		}
		if got := c.Commit(open); got != Failed {
			t.Errorf("Commit of an open transaction after Unknown = %d", got)
		}
		tx = c.Begin()
		if got, found := c.Get(tx, "a", "x"); got != "" || found {
			t.Errorf("Get of a new transaction after Unknown = %q, %v", got, found)
		}
		c.Put(tx, "a", "x", "3")
		if got := c.Commit(tx); got != Failed {
			t.Errorf("Commit of a new transaction after Unknown = %d", got)
		}
		if got := value(t, f.Memory, "a", "x"); got != want {
			t.Errorf("x after Unknown = %q, want %q", got, want)
		}

		// Use starts anew.
		c.Use(f)
		tx = c.Begin()
		if got, found := c.Get(tx, "a", "x"); got != want || !found {
			t.Errorf("Get after Use = %q, %v", got, found)
		}
		c.Abort(tx)
	}
}

func TestAbortEndsTheTransaction(t *testing.T) {
	c := NewClient()
	f := &flaky{Memory: NewMemory(), next: Committed}
	c.Use(f)
	tx := c.Begin()
	x := c.find(tx, false).tx.(*flakyTxn)
	c.Abort(tx)
	if !x.aborted {
		t.Error("Abort did not end the transaction of the database")
	}
	tx = c.Begin()
	x = c.find(tx, false).tx.(*flakyTxn)
	f.failGet = true
	c.Get(tx, "a", "x")
	if !x.aborted {
		t.Error("a failed Get did not end the transaction of the database")
	}
	tx = c.Begin()
	x = c.find(tx, false).tx.(*flakyTxn)
	c.Commit(tx)
	if !x.aborted {
		t.Error("Commit without writes did not end the transaction of the database")
	}
}

func TestNumbers(t *testing.T) {
	c := NewClient()
	seen := map[uint64]bool{}
	for i := 0; i < 100; i++ {
		tx := c.Begin()
		if seen[tx] {
			t.Fatalf("the number %d was given twice", tx)
		}
		seen[tx] = true
	}
}
