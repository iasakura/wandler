package rows_test

import (
	"math/rand"
	"slices"
	"testing"

	"github.com/iasakura/wandler/kv"
	"github.com/iasakura/wandler/kv/rows"
	"github.com/iasakura/wandler/kv/store"
)

// The columns of the table of the tests.
const (
	id    = 0
	owner = 1
	title = 2
	due   = 3
	done  = 4
)

func newNotes(name string) *rows.Table {
	return rows.NewTable(name, []rows.Column{
		{Name: "id", Kind: rows.KindText},
		{Name: "owner", Kind: rows.KindText},
		{Name: "title", Kind: rows.KindText},
		{Name: "due", Kind: rows.KindTime},
		{Name: "done", Kind: rows.KindBool},
	}, []uint64{owner, done})
}

func note(key string, who string, text string, when uint64, isDone bool) []rows.Value {
	return []rows.Value{rows.Text(key), rows.Text(who), rows.Text(text), rows.Number(when), rows.Bool(isDone)}
}

// commit does f in a transaction, and fails the test if it does not commit.
func commit(t *testing.T, f func(tx uint64)) {
	t.Helper()
	tx := kv.Begin()
	f(tx)
	if got := kv.Commit(tx); got != kv.Committed {
		t.Fatalf("Commit = %d", got)
	}
}

// keysOf returns the keys of a page.
func keysOf(page []kv.Row) []string {
	var keys []string
	for _, row := range page {
		keys = append(keys, row.Key)
	}
	return keys
}

func TestRows(t *testing.T) {
	m := store.NewMemory()
	kv.Use(m)
	notes := newNotes("notes")
	// Texts with the bytes of the format, with no bytes, and with bytes that are no text.
	first := note("n1", "anna", "3:a:b\x00\xff", 1767312000, false)
	second := note("n2", "anna", "", 0, true)
	third := note("n3", "ben/x", "milk", 1<<64-1, false)
	commit(t, func(tx uint64) {
		rows.Put(tx, notes, first)
		rows.Put(tx, notes, second)
		rows.Put(tx, notes, third)
	})
	commit(t, func(tx uint64) {
		for _, want := range [][]rows.Value{first, second, third} {
			got, found := rows.Get(tx, notes, want[id].Text)
			if !found || !slices.Equal(got, want) {
				t.Errorf("Get %q = %v, %v, want %v", want[id].Text, got, found, want)
			}
		}
		if _, found := rows.Get(tx, notes, "n4"); found {
			t.Error("Get found a row that nobody has put")
		}
		if got := keysOf(rows.List(tx, notes, "n1", 10)); !slices.Equal(got, []string{"n2", "n3"}) {
			t.Errorf("List after n1 = %q", got)
		}
		page := rows.ListBy(tx, notes, owner, rows.Text("anna"), "", 10)
		if got := keysOf(page); !slices.Equal(got, []string{"n1", "n2"}) {
			t.Errorf("ListBy anna = %q", got)
		}
		if got := rows.Read(notes, page[0]); !slices.Equal(got, first) {
			t.Errorf("Read = %v, want %v", got, first)
		}
		if got := keysOf(rows.ListBy(tx, notes, owner, rows.Text("anna"), "n1", 1)); !slices.Equal(got, []string{"n2"}) {
			t.Errorf("ListBy anna after n1 = %q", got)
		}
		if got := keysOf(rows.ListBy(tx, notes, done, rows.Bool(true), "", 10)); !slices.Equal(got, []string{"n2"}) {
			t.Errorf("ListBy done = %q", got)
		}
	})

	// A row that changes its owner leaves the index of the old one.
	commit(t, func(tx uint64) {
		rows.Put(tx, notes, note("n1", "ben/x", "moved", 5, false))
		rows.Delete(tx, notes, "n2")
		rows.Delete(tx, notes, "n9")
	})
	v := kv.BeginView()
	if got := keysOf(rows.ListByIn(v, notes, owner, rows.Text("anna"), "", 10)); len(got) != 0 {
		t.Errorf("ListByIn anna = %q, want none", got)
	}
	if got := keysOf(rows.ListByIn(v, notes, owner, rows.Text("ben/x"), "", 10)); !slices.Equal(got, []string{"n1", "n3"}) {
		t.Errorf("ListByIn ben/x = %q", got)
	}
	if got := keysOf(rows.ListIn(v, notes, "", 10)); !slices.Equal(got, []string{"n1", "n3"}) {
		t.Errorf("ListIn = %q", got)
	}
	if got, found := rows.GetIn(v, notes, "n1"); !found || got[title].Text != "moved" || got[due].Number != 5 {
		t.Errorf("GetIn n1 = %v, %v", got, found)
	}
	if _, found := rows.GetIn(v, notes, "n2"); found {
		t.Error("GetIn found a row that was deleted")
	}
	if !v.End() {
		t.Fatal("the view failed")
	}

	// A transaction that has listed the rows of an owner does not commit if another one adds a row of that owner.
	tx := kv.Begin()
	rows.ListBy(tx, notes, owner, rows.Text("carl"), "", 10)
	kv.Put(tx, "other", "key", "value")
	commit(t, func(other uint64) { rows.Put(other, notes, note("n5", "carl", "", 1, false)) })
	if got := kv.Commit(tx); got != kv.Failed {
		t.Errorf("Commit after another put a row into the page = %d", got)
	}
}

// TestRowsKnown is about Insert and Remove, which do not read the row that is there.
func TestRowsKnown(t *testing.T) {
	kv.Use(store.NewMemory())
	notes := newNotes("known")
	first := note("n1", "anna", "one", 1, false)
	commit(t, func(tx uint64) { rows.Insert(tx, notes, first) })
	commit(t, func(tx uint64) {
		old, found := rows.Get(tx, notes, "n1")
		if !found || !slices.Equal(old, first) {
			t.Fatalf("Get = %v, %v", old, found)
		}
		// A changed row: out with the old one, in with the new one.
		rows.Remove(tx, notes, old)
		rows.Insert(tx, notes, note("n1", "ben", "one", 1, true))
	})
	commit(t, func(tx uint64) {
		if got := keysOf(rows.ListBy(tx, notes, owner, rows.Text("anna"), "", 10)); len(got) != 0 {
			t.Errorf("the index of anna has %q after the row has moved", got)
		}
		if got := keysOf(rows.ListBy(tx, notes, owner, rows.Text("ben"), "", 10)); !slices.Equal(got, []string{"n1"}) {
			t.Errorf("the index of ben has %q", got)
		}
		if got := keysOf(rows.ListBy(tx, notes, done, rows.Bool(true), "", 10)); !slices.Equal(got, []string{"n1"}) {
			t.Errorf("the index of done has %q", got)
		}
		old, _ := rows.Get(tx, notes, "n1")
		rows.Remove(tx, notes, old)
	})
	commit(t, func(tx uint64) {
		if got := rows.List(tx, notes, "", 10); len(got) != 0 {
			t.Errorf("the table has %d rows after Remove", len(got))
		}
		if got := rows.ListBy(tx, notes, owner, rows.Text("ben"), "", 10); len(got) != 0 {
			t.Errorf("the index of ben has %d rows after Remove", len(got))
		}
	})
}

// TestRowsIndexes puts and deletes rows at random, and compares the table and its indexes with a map.
func TestRowsIndexes(t *testing.T) {
	kv.Use(store.NewMemory())
	notes := newNotes("random")
	random := rand.New(rand.NewSource(1))
	owners := []string{"a", "b", "c/d", ""}
	want := map[string][]rows.Value{}
	for step := 0; step < 2000; step++ {
		key := string(rune('a' + random.Intn(20)))
		commit(t, func(tx uint64) {
			if random.Intn(3) == 0 {
				rows.Delete(tx, notes, key)
				delete(want, key)
				return
			}
			row := note(key, owners[random.Intn(len(owners))], string(rune(random.Intn(300))), uint64(random.Intn(3)),
				random.Intn(2) == 0)
			rows.Put(tx, notes, row)
			want[key] = row
		})
	}
	commit(t, func(tx uint64) {
		page := rows.List(tx, notes, "", 100)
		if len(page) != len(want) {
			t.Errorf("the table has %d rows, want %d", len(page), len(want))
		}
		for _, kept := range page {
			if got := rows.Read(notes, kept); !slices.Equal(got, want[kept.Key]) {
				t.Errorf("row %q = %v, want %v", kept.Key, got, want[kept.Key])
			}
		}
		for _, who := range owners {
			var keys []string
			for key, row := range want {
				if row[owner].Text == who {
					keys = append(keys, key)
				}
			}
			slices.Sort(keys)
			if got := keysOf(rows.ListBy(tx, notes, owner, rows.Text(who), "", 100)); !slices.Equal(got, keys) {
				t.Errorf("the index of owner %q has %q, want %q", who, got, keys)
			}
		}
	})
}
