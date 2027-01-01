package snapkv_test

import (
	"testing"

	"github.com/iasakura/wandler/snapkv"
	"github.com/iasakura/wandler/snapkv/store"
)

func TestSnapkv(t *testing.T) {
	m := store.NewMemory()
	m.Set("a", "x", "1")
	m.Set("a", "z", "3")
	snapkv.Use(m)
	tx := snapkv.Begin()
	if got, found := snapkv.Get(tx, "a", "x"); got != "1" || !found {
		t.Errorf("Get = %q, %v", got, found)
	}
	snapkv.Put(tx, "a", "y", "2")
	snapkv.Delete(tx, "a", "z")
	old := snapkv.Begin()
	if got := snapkv.Commit(tx); got != snapkv.Committed {
		t.Fatalf("Commit = %d", got)
	}
	if _, found := snapkv.Get(old, "a", "y"); found {
		t.Error("a transaction sees what was committed after it began")
	}
	if got, found := snapkv.Get(old, "a", "z"); got != "3" || !found {
		t.Errorf("z in the old snapshot = %q, %v", got, found)
	}
	snapkv.Put(old, "a", "y", "old")
	if got := snapkv.Commit(old); got != snapkv.Failed {
		t.Errorf("Commit of a key that was written since Begin = %d", got)
	}

	tx = snapkv.Begin()
	if got, found := snapkv.Get(tx, "a", "y"); got != "2" || !found {
		t.Errorf("y = %q, %v", got, found)
	}
	if _, found := snapkv.Get(tx, "a", "z"); found {
		t.Error("z was not deleted")
	}
	snapkv.Put(tx, "a", "x", "aborted")
	snapkv.Abort(tx)
	tx = snapkv.Begin()
	if got, _ := snapkv.Get(tx, "a", "x"); got != "1" {
		t.Errorf("x = %q", got)
	}
	if got := snapkv.Commit(tx); got != snapkv.Committed {
		t.Errorf("Commit without writes = %d", got)
	}
	if snapkv.Failed != 0 || snapkv.Committed != 1 || snapkv.Unknown != 2 {
		t.Error("the outcomes are not those of the model")
	}
}
