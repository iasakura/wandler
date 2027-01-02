package store

import (
	"errors"
	"strconv"
	"strings"
	"sync"
	"testing"
)

// A flaky Store is a Memory whose next calls can be made to fail.
type flaky struct {
	*Memory
	failGet bool
	// What the next Commit returns, and whether it writes first. Committed is the usual behaviour.
	next   uint64
	writes bool
}

func (f *flaky) Get(table string, key string) (string, bool, error) {
	if f.failGet {
		f.failGet = false
		return "", false, errors.New("cannot read")
	}
	return f.Memory.Get(table, key)
}

func (f *flaky) Commit(reads []Read, pages []Page, writes []Write) uint64 {
	next, write := f.next, f.writes
	f.next, f.writes = Committed, false
	if next == Committed {
		return f.Memory.Commit(reads, pages, writes)
	}
	if write {
		f.Memory.Commit(reads, pages, writes)
	}
	return next
}

func (c *Client) Put(t uint64, table string, key string, value string) {
	c.Write(t, Write{Table: table, Key: key, Value: value})
}

func (c *Client) Delete(t uint64, table string, key string) {
	c.Write(t, Write{Table: table, Key: key, Delete: true})
}

func value(t *testing.T, m *Memory, table string, key string) string {
	t.Helper()
	got, found, _ := m.Get(table, key)
	if !found {
		return "(none)"
	}
	return got
}

func TestTransaction(t *testing.T) {
	c := NewClient()
	m := NewMemory()
	m.Set("a", "x", "1")
	c.Use(m)

	// What a transaction reads and writes.
	tx := c.Begin()
	if got, found := c.Get(tx, "a", "x"); got != "1" || !found {
		t.Errorf("Get = %q, %v", got, found)
	}
	if got, found := c.Get(tx, "a", "y"); got != "" || found {
		t.Errorf("Get of a missing key = %q, %v", got, found)
	}
	if got, found := c.Get(tx, "b", "x"); got != "" || found {
		t.Errorf("Get in another table = %q, %v", got, found)
	}
	c.Put(tx, "a", "y", "2")
	c.Put(tx, "a", "z", "3")
	c.Delete(tx, "a", "z")
	c.Delete(tx, "a", "x")
	c.Put(tx, "a", "x", "4")
	if got, found := c.Get(tx, "a", "y"); got != "" || found {
		t.Errorf("Get sees a Put of its transaction: %q, %v", got, found)
	}
	if got := value(t, m, "a", "y"); got != "(none)" {
		t.Errorf("written before Commit: %q", got)
	}
	if got := c.Commit(tx); got != Committed {
		t.Fatalf("Commit = %d", got)
	}
	for key, want := range map[string]string{"x": "4", "y": "2", "z": "(none)"} {
		if got := value(t, m, "a", key); got != want {
			t.Errorf("after Commit, %s = %q, not %q", key, got, want)
		}
	}

	// A transaction that has ended does nothing.
	c.Put(tx, "a", "x", "5")
	if got, found := c.Get(tx, "a", "x"); got != "" || found {
		t.Errorf("Get of an ended transaction = %q, %v", got, found)
	}
	if got := c.Commit(tx); got != Failed {
		t.Errorf("second Commit = %d", got)
	}
	if got := value(t, m, "a", "x"); got != "4" {
		t.Errorf("an ended transaction wrote: x = %q", got)
	}

	// Abort writes nothing.
	tx = c.Begin()
	c.Put(tx, "a", "x", "6")
	c.Abort(tx)
	if got := c.Commit(tx); got != Failed {
		t.Errorf("Commit after Abort = %d", got)
	}
	if got := value(t, m, "a", "x"); got != "4" {
		t.Errorf("an aborted transaction wrote: x = %q", got)
	}
}

func TestConflict(t *testing.T) {
	c := NewClient()
	m := NewMemory()
	m.Set("a", "x", "1")
	c.Use(m)

	// A key that changed after it was read: its value, its presence, its absence.
	for _, test := range []struct {
		key    string
		change func()
	}{
		{"x", func() { m.Set("a", "x", "2") }},
		{"x", func() { m.Commit(nil, nil, []Write{{Table: "a", Key: "x", Delete: true}}) }},
		{"y", func() { m.Set("a", "y", "") }},
	} {
		m.Set("a", "x", "1")
		m.Commit(nil, nil, []Write{{Table: "a", Key: "y", Delete: true}})
		tx := c.Begin()
		c.Get(tx, "a", test.key)
		c.Put(tx, "a", "w", "written")
		test.change()
		if got := c.Commit(tx); got != Failed {
			t.Errorf("Commit after a change of %s = %d", test.key, got)
		}
		if got := value(t, m, "a", "w"); got != "(none)" {
			t.Errorf("a failed transaction wrote %q", got)
		}
	}

	// A key that changed and changed back is as it was seen.
	tx := c.Begin()
	c.Get(tx, "a", "x")
	m.Set("a", "x", "2")
	m.Set("a", "x", "1")
	if got := c.Commit(tx); got != Committed {
		t.Errorf("Commit = %d", got)
	}
}

func TestFailures(t *testing.T) {
	c := NewClient()
	f := &flaky{Memory: NewMemory(), next: Committed}
	f.Set("a", "x", "1")
	c.Use(f)

	// After a Get that failed, the transaction does not commit.
	tx := c.Begin()
	f.failGet = true
	if got, found := c.Get(tx, "a", "x"); got != "" || found {
		t.Errorf("failed Get = %q, %v", got, found)
	}
	if got, found := c.Get(tx, "a", "x"); got != "" || found {
		t.Errorf("Get after a failed Get = %q, %v", got, found)
	}
	c.Put(tx, "a", "x", "2")
	if got := c.Commit(tx); got != Failed {
		t.Errorf("Commit after a failed Get = %d", got)
	}
	if got := value(t, f.Memory, "a", "x"); got != "1" {
		t.Errorf("x = %q", got)
	}

	// A Store that does not know whether it only read: nothing can have changed.
	tx = c.Begin()
	c.Get(tx, "a", "x")
	f.next = Unknown
	if got := c.Commit(tx); got != Failed {
		t.Errorf("Commit without writes, of unknown outcome = %d", got)
	}
	tx = c.Begin()
	if got, found := c.Get(tx, "a", "x"); got != "1" || !found {
		t.Errorf("Get = %q, %v", got, found)
	}
	c.Abort(tx)

	// A Store that does not know whether it wrote.
	for _, wrote := range []bool{false, true} {
		f.Set("a", "x", "1")
		tx = c.Begin()
		c.Put(tx, "a", "x", "2")
		f.next, f.writes = Unknown, wrote
		if got := c.Commit(tx); got != Unknown {
			t.Errorf("Commit of unknown outcome = %d", got)
		}
		want := "1"
		if wrote {
			want = "2"
		}
		// Later transactions see the database as it is.
		tx = c.Begin()
		if got, found := c.Get(tx, "a", "x"); got != want || !found {
			t.Errorf("Get after an unknown outcome = %q, %v, not %q", got, found, want)
		}
		c.Put(tx, "a", "x", "3")
		if got := c.Commit(tx); got != Committed {
			t.Errorf("Commit after an unknown outcome = %d", got)
		}
		if got := value(t, f.Memory, "a", "x"); got != "3" {
			t.Errorf("x = %q", got)
		}
	}

	// Without a database.
	c = NewClient()
	tx = c.Begin()
	if got, found := c.Get(tx, "a", "x"); got != "" || found {
		t.Errorf("Get without a database = %q, %v", got, found)
	}
	if got := c.Commit(tx); got != Failed {
		t.Errorf("Commit without a database = %d", got)
	}
}

// counts runs goroutines that each add one to a counter until they have done so times times, and
// checks that no addition is lost.
func counts(t *testing.T, s Store, read func() string) {
	t.Helper()
	c := NewClient()
	c.Use(s)
	const goroutines, times = 8, 50
	var wg sync.WaitGroup
	for range goroutines {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for done := 0; done < times; {
				tx := c.Begin()
				old, _ := c.Get(tx, "a", "n")
				n, _ := strconv.Atoi(old)
				c.Put(tx, "a", "n", strconv.Itoa(n+1))
				switch c.Commit(tx) {
				case Committed:
					done++
				case Unknown:
					t.Error("unknown outcome")
					return
				}
			}
		}()
	}
	wg.Wait()
	if got := read(); got != strconv.Itoa(goroutines*times) {
		t.Errorf("counter = %s", got)
	}
}

func TestConcurrent(t *testing.T) {
	m := NewMemory()
	counts(t, m, func() string { return value(t, m, "a", "n") })
}

// A lockingStore counts the transactions with locks that have not ended.
type lockingStore struct {
	*Memory
	open int
	err  error // of the calls of its transactions
}

type lockedKeys struct{ s *lockingStore }

func (s *lockingStore) Hold() (Holder, error) {
	s.open++
	return lockedKeys{s}, nil
}

func (h lockedKeys) GetForUpdate(table string, key string) (string, bool, error) {
	return h.Get(table, key)
}

func (h lockedKeys) Get(table string, key string) (string, bool, error) {
	if h.s.err != nil {
		return "", false, h.s.err
	}
	return h.s.Memory.Get(table, key)
}

func (h lockedKeys) List(table string, after string, limit uint64) ([]Row, error) {
	if h.s.err != nil {
		return nil, h.s.err
	}
	return h.s.Memory.List(table, after, limit)
}

func (h lockedKeys) Commit(reads []Read, pages []Page, writes []Write) uint64 {
	h.s.open--
	return h.s.Memory.Commit(reads, pages, writes)
}

func (h lockedKeys) Abort() { h.s.open-- }

// A transaction with locks is ended once, whatever becomes of it. Without a Locker, GetForUpdate is Get.
func TestGetForUpdate(t *testing.T) {
	s := &lockingStore{Memory: NewMemory()}
	s.Set("a", "x", "1")
	for _, used := range []Store{s, s.Memory} {
		c := NewClient()
		c.Use(used)
		one, two, three, four := c.Begin(), c.Begin(), c.Begin(), c.Begin()
		for _, x := range []uint64{one, two, three, four} {
			if value, found := c.GetForUpdate(x, "a", "x"); value != "1" || !found {
				t.Errorf("GetForUpdate = %q, %t", value, found)
			}
			if value, found := c.GetForUpdate(x, "a", "y"); value != "" || found {
				t.Errorf("GetForUpdate = %q, %t", value, found)
			}
		}
		if want := map[bool]int{true: 4}[used == Store(s)]; s.open != want {
			t.Errorf("%d transactions have locks, not %d", s.open, want)
		}
		c.Write(one, Write{Table: "a", Key: "z", Value: "1"})
		if got := c.Commit(one); got != Committed {
			t.Errorf("Commit = %d", got)
		}
		s.Set("a", "y", "changed")
		if got := c.Commit(two); got != Failed {
			t.Errorf("Commit after a change = %d", got)
		}
		c.Abort(three)
		c.Abort(three)
		if used == Store(s) {
			s.err = errors.New("no connection")
			c.Get(four, "a", "x")
			if got := c.Commit(four); got != Failed {
				t.Errorf("Commit after a Get that failed = %d", got)
			}
			s.err = nil
		} else {
			c.Abort(four)
		}
		if s.open != 0 {
			t.Errorf("%d transactions still have locks", s.open)
		}
		s.Commit(nil, nil, []Write{{Table: "a", Key: "y", Delete: true}})
	}
}

// A transaction that sets a key that is too long fails, whatever the Store is, and writes nothing.
func TestMaxKey(t *testing.T) {
	c := NewClient()
	m := NewMemory()
	c.Use(m)
	for _, test := range []struct {
		table, key int
		want       uint64
	}{{1, MaxKey - 1, Committed}, {MaxKey, 0, Committed}, {1, MaxKey, Failed}, {MaxKey + 1, 0, Failed}} {
		table, key := strings.Repeat("t", test.table), strings.Repeat("k", test.key)
		tx := c.Begin()
		c.Put(tx, "a", "x", "1")
		c.Put(tx, table, key, "2")
		c.Put(tx, "a", "y", "3")
		if got := c.Commit(tx); got != test.want {
			t.Errorf("Commit with a table of %d bytes and a key of %d = %d", test.table, test.key, got)
		}
		want := "1"
		if test.want == Failed {
			want = "(none)"
		}
		if got := value(t, m, "a", "x"); got != want {
			t.Errorf("x = %q", got)
		}
		tx = c.Begin()
		c.Delete(tx, "a", "x")
		c.Delete(tx, table, key) // no such key can be there
		if got := c.Commit(tx); got != Committed {
			t.Errorf("Commit that deletes = %d", got)
		}
	}
}
