package store

import (
	"errors"
	"fmt"
	"math"
	"slices"
	"testing"
)

// testList checks List and the pages of Commit on a Store that holds nothing.
func testList(t *testing.T, s Store) {
	t.Helper()
	var writes []Write
	// In the order of their bytes. None of them is a letter as a database may compare letters.
	keys := []string{"", "\x00", "\x00\x00", "A", "B", "a", "a\x00", "ab", "b", "\x7f", "\x80", "é", "\xff", "\xff\xff"}
	for i, key := range slices.Backward(keys) {
		writes = append(writes, Write{Table: "t", Key: key, Value: fmt.Sprint(i)}, Write{Table: "u", Key: key + "u"})
	}
	if got := s.Commit(nil, nil, writes); got != Committed {
		t.Fatalf("Commit = %d", got)
	}
	var all []Row
	for i, key := range keys[1:] {
		all = append(all, Row{Key: key, Value: fmt.Sprint(i + 1)})
	}
	check := func(table string, after string, limit uint64, want []Row) {
		t.Helper()
		got, err := s.List(table, after, limit)
		if err != nil || !slices.Equal(got, want) {
			t.Errorf("List(%q, %q, %d) = %q, %v, not %q", table, after, limit, got, err, want)
		}
		// The page is so at a commit too, without writes and with them.
		for _, writes := range [][]Write{nil, {{Table: "w", Key: "x", Value: "1"}}} {
			if got := s.Commit(nil, []Page{{table, after, limit, want}}, writes); got != Committed {
				t.Errorf("Commit with the page after %q, %d at most = %d", after, limit, got)
			}
			for _, wrong := range [][]Row{append(slices.Clone(want), Row{"\xff\xff\xff", ""}), want[:max(len(want), 1)-1]} {
				if slices.Equal(wrong, want) {
					continue
				}
				if got := s.Commit(nil, []Page{{table, after, limit, wrong}}, writes); got != Failed {
					t.Errorf("Commit with a wrong page after %q, %d at most = %d", after, limit, got)
				}
			}
		}
	}
	for _, limit := range []uint64{0, 1, 5, 13, 14, math.MaxInt64, math.MaxUint64} {
		check("t", "", limit, all[:min(limit, uint64(len(all)))])
	}
	for i := range all {
		check("t", all[i].Key, 3, all[i+1:min(i+4, len(all))])
	}
	check("t", "aa", 1, all[6:7]) // after a key that is not there
	check("v", "", 5, nil)

	// What a page is about: its keys and values, no key after a full page, and no other table.
	full := Page{"t", "A", 2, all[3:5]}
	rest := Page{"t", "\xff", 2, all[12:]}
	for _, c := range []struct {
		name   string
		change Write
		want   [2]uint64 // with full, and with rest
	}{
		{"nothing", Write{Table: "u", Key: "B", Value: "new"}, [2]uint64{Committed, Committed}},
		{"a value in the first page", Write{Table: "t", Key: "B", Value: "new"}, [2]uint64{Failed, Committed}},
		{"a key that goes into the first page", Write{Table: "t", Key: "AA"}, [2]uint64{Failed, Committed}},
		{"a key that leaves the first page", Write{Table: "t", Key: "a", Delete: true}, [2]uint64{Failed, Committed}},
		{"a key after the first page", Write{Table: "t", Key: "aa"}, [2]uint64{Committed, Committed}},
		{"a key before the last page", Write{Table: "t", Key: "c"}, [2]uint64{Committed, Committed}},
		{"a key after the last one", Write{Table: "t", Key: "\xff\xff\xff"}, [2]uint64{Committed, Failed}},
	} {
		if got := s.Commit(nil, nil, []Write{c.change}); got != Committed {
			t.Fatalf("Commit = %d", got)
		}
		for i, p := range []Page{full, rest} {
			if got := s.Commit(nil, []Page{p}, []Write{{Table: "w", Key: "x", Value: "1"}}); got != c.want[i] {
				t.Errorf("%s has changed: Commit with page %d = %d", c.name, i, got)
			}
		}
		undo := []Write{{Table: "t", Key: c.change.Key, Delete: true}}
		if i := slices.Index(keys, c.change.Key); i >= 0 {
			undo = []Write{{Table: "t", Key: c.change.Key, Value: fmt.Sprint(i)}}
		}
		s.Commit(nil, nil, undo)
	}
}

func TestMemoryList(t *testing.T) { testList(t, NewMemory()) }

func TestSQLList(t *testing.T) {
	for _, numbered := range []bool{false, true} {
		s, db := openFake(t, numbered)
		testList(t, s)
		db.failQuery = true
		if _, err := s.List("t", "", 5); err == nil {
			t.Error("List, when the query fails: no error")
		}
		db.commitErr = errors.New("connection lost")
		if _, err := s.List("t", "", 5); err == nil {
			t.Error("List, when its transaction does not commit: no error")
		}
	}
}

// failingList is a Memory whose List fails.
type failingList struct{ *Memory }

func (failingList) List(string, string, uint64) ([]Row, error) { return nil, errors.New("cannot read") }

func TestClientList(t *testing.T) {
	m := NewMemory()
	m.Set("a", "x", "1")
	m.Set("a", "y", "2")
	c := NewClient()
	c.Use(m)
	tx := c.Begin()
	if got := c.List(tx, "a", "", 5); got != 2 {
		t.Fatalf("List = %d", got)
	}
	for i, want := range []Row{{"x", "1"}, {"y", "2"}, {}, {}} {
		if key, value := c.Row(tx, uint64(i)); (Row{key, value}) != want {
			t.Errorf("Row(%d) = %q, %q", i, key, value)
		}
	}
	// Row is about the last List, and Commit about all.
	if got := c.List(tx, "a", "x", 5); got != 1 {
		t.Errorf("List = %d", got)
	}
	if key, value := c.Row(tx, 0); key != "y" || value != "2" {
		t.Errorf("Row(0) = %q, %q", key, value)
	}
	m.Set("a", "x", "3")
	if got := c.Commit(tx); got != Failed {
		t.Errorf("Commit after a change = %d", got)
	}
	if got := c.List(tx, "a", "", 5); got != 0 {
		t.Errorf("List in a transaction that has ended = %d", got)
	}
	// After a List that failed, the transaction does not commit.
	tx = c.Begin()
	c.List(tx, "a", "", 5)
	c.Use(failingList{m})
	if got := c.List(tx, "a", "", 5); got != 0 {
		t.Errorf("a failed List = %d", got)
	}
	if key, value := c.Row(tx, 0); key != "" || value != "" {
		t.Errorf("Row after a failed List = %q, %q", key, value)
	}
	c.Use(m)
	if got := c.Commit(tx); got != Failed {
		t.Errorf("Commit after a failed List = %d", got)
	}
}
