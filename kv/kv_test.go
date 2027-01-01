package kv_test

import (
	"slices"
	"testing"

	"github.com/iasakura/wandler/kv"
	"github.com/iasakura/wandler/kv/store"
)

func TestKv(t *testing.T) {
	m := store.NewMemory()
	m.Set("a", "x", "1")
	m.Set("a", "z", "3")
	kv.Use(m)
	tx := kv.Begin()
	if got, found := kv.Get(tx, "a", "x"); got != "1" || !found {
		t.Errorf("Get = %q, %v", got, found)
	}
	kv.Put(tx, "a", "y", "2")
	kv.Delete(tx, "a", "z")
	if got := kv.Commit(tx); got != kv.Committed {
		t.Fatalf("Commit = %d", got)
	}
	if got, found, _ := m.Get("a", "y"); got != "2" || !found {
		t.Errorf("y = %q, %v", got, found)
	}
	if _, found, _ := m.Get("a", "z"); found {
		t.Error("z was not deleted")
	}

	tx = kv.Begin()
	kv.Get(tx, "a", "x")
	kv.Put(tx, "a", "x", "changed")
	m.Set("a", "x", "5")
	if got := kv.Commit(tx); got != kv.Failed {
		t.Errorf("Commit after a change = %d", got)
	}
	tx = kv.Begin()
	kv.Put(tx, "a", "x", "aborted")
	kv.Abort(tx)
	if got, _, _ := m.Get("a", "x"); got != "5" {
		t.Errorf("x = %q", got)
	}

	// Page by page, and then somebody adds a key to the last page.
	m.Set("b", "x", "1")
	m.Set("b", "y", "2")
	m.Set("b", "z", "3")
	for _, isAdded := range []bool{false, true} {
		tx = kv.Begin()
		var all []kv.Row
		for after := ""; ; after = all[len(all)-1].Key {
			page := kv.List(tx, "b", after, 2)
			all = append(all, page...)
			if len(page) < 2 {
				break
			}
		}
		if want := []kv.Row{{"x", "1"}, {"y", "2"}, {"z", "3"}}; !slices.Equal(all, want) {
			t.Errorf("the pages are %q", all)
		}
		if isAdded {
			m.Set("b", "zz", "4")
		}
		if got, want := kv.Commit(tx), map[bool]uint64{false: kv.Committed, true: kv.Failed}[isAdded]; got != want {
			t.Errorf("Commit = %d, a key was added: %t", got, isAdded)
		}
	}
	if kv.Failed != 0 || kv.Committed != 1 || kv.Unknown != 2 {
		t.Error("the outcomes are not those of the model")
	}
}
