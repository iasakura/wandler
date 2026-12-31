package kv_test

import (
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
	if kv.Failed != 0 || kv.Committed != 1 || kv.Unknown != 2 {
		t.Error("the outcomes are not those of the model")
	}
}
