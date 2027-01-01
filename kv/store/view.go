package store

import "sync"

// A View reads a Store as it was at one moment. One goroutine at a time uses it. It has to be ended, whatever its other
// calls return. After an error it can only be ended.
type View interface {
	// Get is as that of Store, at the moment of the View.
	Get(table string, key string) (value string, found bool, err error)
	// List is as that of Store, at the moment of the View.
	List(table string, after string, limit uint64) ([]Row, error)
	// End ends the View. If it returns no error, and no other call did, then all that the View has returned is what
	// the Store held at its moment.
	End() error
}

// An openView is a View that the program has begun. The View is nil if it has failed.
type openView struct {
	mu   sync.Mutex // one call at a time, even if a caller shares a view
	view View
	rows []Row // of the last ListIn, or none if it failed
}

// fail ends a view that has failed.
func (x *openView) fail() {
	if x.view != nil {
		x.view.End()
		x.view = nil
	}
}

// BeginView begins a view of the database.
func (c *Client) BeginView() uint64 {
	c.mu.Lock()
	s := c.store
	c.mu.Unlock()
	x := &openView{}
	if s != nil {
		if view, err := s.View(); err == nil {
			x.view = view
		}
	}
	c.mu.Lock()
	defer c.mu.Unlock()
	c.last++
	c.views[c.last] = x
	return c.last
}

// findView returns the view v, or nil if there is none. With end it is not open any more.
func (c *Client) findView(v uint64, end bool) *openView {
	c.mu.Lock()
	defer c.mu.Unlock()
	x := c.views[v]
	if end {
		delete(c.views, v)
	}
	return x
}

// GetIn reads key in table in the view v.
func (c *Client) GetIn(v uint64, table string, key string) (string, bool) {
	x := c.findView(v, false)
	if x == nil {
		return "", false
	}
	x.mu.Lock()
	defer x.mu.Unlock()
	if x.view == nil {
		return "", false
	}
	value, found, err := x.view.Get(table, key)
	if err != nil {
		x.fail()
		return "", false
	}
	return value, found
}

// ListIn reads a page of table in the view v. It returns the number of its rows, which RowIn returns.
func (c *Client) ListIn(v uint64, table string, after string, limit uint64) uint64 {
	x := c.findView(v, false)
	if x == nil {
		return 0
	}
	x.mu.Lock()
	defer x.mu.Unlock()
	x.rows = nil
	if x.view == nil {
		return 0
	}
	rows, err := x.view.List(table, after, limit)
	if err != nil {
		x.fail()
		return 0
	}
	x.rows = rows
	return uint64(len(rows))
}

// RowIn returns the key and the value of the row i of the last ListIn of the view v, or "" and "" if there is no such
// row.
func (c *Client) RowIn(v uint64, i uint64) (string, string) {
	x := c.findView(v, false)
	if x == nil {
		return "", ""
	}
	x.mu.Lock()
	defer x.mu.Unlock()
	if i >= uint64(len(x.rows)) {
		return "", ""
	}
	return x.rows[i].Key, x.rows[i].Value
}

// EndView ends the view v, and says whether all that was read in it was read at its moment.
func (c *Client) EndView(v uint64) bool {
	x := c.findView(v, true)
	if x == nil {
		return false
	}
	x.mu.Lock()
	defer x.mu.Unlock()
	if x.view == nil {
		return false
	}
	err := x.view.End()
	x.view = nil // for a GetIn that had found x before it ended
	return err == nil
}

// View implements Store.
//
// The view has the map of the moment. Commit and Set do not change a map that a view has, but put a copy in its
// place.
func (m *Memory) View() (View, error) {
	m.mu.Lock()
	defer m.mu.Unlock()
	m.isShared = true
	return &memoryView{rows: m.rows}, nil
}

type memoryView struct {
	rows map[[2]string]string // nobody changes it
}

func (v *memoryView) Get(table string, key string) (string, bool, error) {
	value, found := v.rows[[2]string{table, key}]
	return value, found, nil
}

func (v *memoryView) List(table string, after string, limit uint64) ([]Row, error) {
	return pageOf(v.rows, table, after, limit), nil
}

func (v *memoryView) End() error { return nil }
