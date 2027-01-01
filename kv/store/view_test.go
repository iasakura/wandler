package store

import (
	"errors"
	"fmt"
	"testing"
)

// testView checks that a View has what was there when it began, and that others can write meanwhile.
func testView(t *testing.T, s Store) {
	t.Helper()
	commit := func(writes ...Write) {
		t.Helper()
		if got := s.Commit(nil, nil, writes); got != Committed {
			t.Fatalf("Commit = %d", got)
		}
	}
	look := func(v View) string {
		t.Helper()
		x, hasX, err := v.Get("t", "x")
		y, hasY, err2 := v.Get("t", "y")
		rows, err3 := v.List("t", "", 5)
		if err := errors.Join(err, err2, err3); err != nil {
			t.Fatal(err)
		}
		return fmt.Sprintf("%q %t, %q %t, %s", x, hasX, y, hasY, rows)
	}
	commit(Write{Table: "t", Key: "x", Value: "1"})
	old, err := s.View()
	if err != nil {
		t.Fatal(err)
	}
	commit(Write{Table: "t", Key: "x", Value: "2"}, Write{Table: "t", Key: "y", Value: "2"})
	young, err := s.View()
	if err != nil {
		t.Fatal(err)
	}
	commit(Write{Table: "t", Key: "x", Delete: true})
	for range 2 {
		if got := look(old); got != `"1" true, "" false, [{x 1}]` {
			t.Errorf("the first view: %s", got)
		}
		if got := look(young); got != `"2" true, "2" true, [{x 2} {y 2}]` {
			t.Errorf("the second view: %s", got)
		}
		commit(Write{Table: "t", Key: "y", Value: "3"})
	}
	if err := errors.Join(old.End(), young.End()); err != nil {
		t.Error(err)
	}
	last, err := s.View()
	if err != nil {
		t.Fatal(err)
	}
	if got := look(last); got != `"" false, "3" true, [{y 3}]` {
		t.Errorf("the last view: %s", got)
	}
	if err := last.End(); err != nil {
		t.Error(err)
	}
}

func TestMemoryView(t *testing.T) {
	m := NewMemory()
	testView(t, m)
	v, _ := m.View()
	m.Set("t", "y", "4")
	if got, _, _ := v.Get("t", "y"); got != "3" {
		t.Errorf("after a Set the view has y = %q", got)
	}
}

// A brokenView is a View whose next call fails.
type brokenView struct {
	View
	failGet, failList, failEnd bool
	ends                       int
}

func (v *brokenView) Get(table string, key string) (string, bool, error) {
	if v.failGet {
		return "half", true, errors.New("cannot read")
	}
	return v.View.Get(table, key)
}

func (v *brokenView) List(table string, after string, limit uint64) ([]Row, error) {
	if v.failList {
		return []Row{{"half", ""}}, errors.New("cannot list")
	}
	return v.View.List(table, after, limit)
}

func (v *brokenView) End() error {
	v.ends++
	if v.failEnd {
		return errors.New("cannot end")
	}
	return v.View.End()
}

// A viewer is a Memory whose View is view, or that has none.
type viewer struct {
	*Memory
	view View
}

func (s viewer) View() (View, error) {
	if s.view == nil {
		return nil, errors.New("cannot begin")
	}
	return s.view, nil
}

// A view says at its end that it failed if any of its calls did.
func TestClientView(t *testing.T) {
	m := NewMemory()
	m.Set("t", "x", "1")
	for _, test := range []struct {
		name   string
		broken brokenView
		isGood bool
	}{
		{"good", brokenView{}, true},
		{"failed Get", brokenView{failGet: true}, false},
		{"failed List", brokenView{failList: true}, false},
		{"failed End", brokenView{failEnd: true}, false},
	} {
		c := NewClient()
		broken := test.broken
		broken.View, _ = m.View()
		c.Use(viewer{m, &broken})
		v := c.BeginView()
		value, found := c.GetIn(v, "t", "x")
		if isRead := value == "1" && found; isRead == broken.failGet || !isRead && (value != "" || found) {
			t.Errorf("%s: GetIn = %q, %t", test.name, value, found)
		}
		n := c.ListIn(v, "t", "", 5)
		key, value := c.RowIn(v, 0)
		if isRead := n == 1 && key == "x" && value == "1"; isRead == (broken.failGet || broken.failList) ||
			!isRead && (n != 0 || key != "" || value != "") {
			t.Errorf("%s: %d rows, the first %q, %q", test.name, n, key, value)
		}
		if key, value := c.RowIn(v, n); key != "" || value != "" {
			t.Errorf("%s: a row after the last: %q, %q", test.name, key, value)
		}
		if got := c.EndView(v); got != test.isGood {
			t.Errorf("%s: EndView = %t", test.name, got)
		}
		if broken.ends != 1 {
			t.Errorf("%s: ended %d times", test.name, broken.ends)
		}
		if c.EndView(v) || len(c.views) != 0 {
			t.Errorf("%s: the view is still there", test.name)
		}
	}
}

// Without a database, and with one that cannot begin a view, a view fails at its end.
func TestClientViewWithoutStore(t *testing.T) {
	for _, s := range []Store{nil, viewer{NewMemory(), nil}} {
		c := NewClient()
		if s != nil {
			c.Use(s)
		}
		v := c.BeginView()
		if _, found := c.GetIn(v, "t", "x"); found || c.ListIn(v, "t", "", 5) != 0 || c.EndView(v) {
			t.Error("a view without a database")
		}
	}
}

// The number of a view is not that of a transaction: who takes one for the other reads, writes and commits nothing.
func TestClientViewIsNoTransaction(t *testing.T) {
	m := NewMemory()
	m.Set("t", "x", "1")
	c := NewClient()
	c.Use(m)
	v, txn := c.BeginView(), c.Begin()
	c.Put(v, "t", "x", "2")
	if got := c.Commit(v); got != Failed || value(t, m, "t", "x") != "1" {
		t.Errorf("Commit of a view = %d, x = %q", got, value(t, m, "t", "x"))
	}
	if _, found := c.GetIn(txn, "t", "x"); found || c.ListIn(txn, "t", "", 5) != 0 || c.EndView(txn) {
		t.Error("a transaction is a view")
	}
	if !c.EndView(v) || c.Commit(txn) != Committed {
		t.Error("the view or the transaction is gone")
	}
}

func TestSQLView(t *testing.T) {
	for _, numbered := range []bool{false, true} {
		s, db := openFake(t, numbered)
		s.Commit(nil, nil, []Write{{Table: "a", Key: "x", Value: "1"}})
		db.statements = nil
		v, err := s.View()
		if err != nil {
			t.Fatal(err)
		}
		value, found, err := v.Get("a", "x")
		rows, err2 := v.List("a", "", 5)
		if value != "1" || !found || len(rows) != 1 || errors.Join(err, err2, v.End()) != nil {
			t.Errorf("Get = %q, %t, %v; List = %q, %v", value, found, err, rows, err2)
		}
		// The view takes its moment before View returns: these come before the first Get.
		want := "SELECT sqlite_version(), (SELECT count(*) FROM (SELECT 1 FROM docs LIMIT 1))"
		if numbered {
			want = "SET TRANSACTION READ ONLY, DEFERRABLE SELECT 1"
		}
		if got := fmt.Sprint(db.statements); len(got) < len(want)+2 || got[1:len(want)+1] != want {
			t.Errorf("statements %s", got)
		}
		// As on a database that has no such function.
		db.failQuery = true
		if _, err := s.View(); err == nil {
			t.Error("no error of a view without its first statement")
		}
		db.failBegin = true
		if _, err := s.View(); err == nil {
			t.Error("no error of a view without a transaction")
		}
	}
}
