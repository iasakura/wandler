// Package store has the databases that package kv can use, and the bookkeeping of kv's
// transactions. It is trusted with kv: see there.
package store

import "sync"

// What Commit returns.
const (
	// Failed: nothing was written.
	Failed uint64 = 0
	// Committed: every key and every page that the transaction read was still as it saw it, and the
	// writes were made, at one moment.
	Committed uint64 = 1
	// Unknown: the transaction is in doubt. It was committed as for Committed, or will be at
	// some later moment, once, or never. A transaction that writes nothing
	// never ends so.
	Unknown uint64 = 2
)

// A Read is what a transaction saw of a key: its value, or that it had none.
type Read struct {
	Table string
	Key   string
	Value string
	Found bool
}

// A Row is a key of a table and its value.
type Row struct {
	Key   string
	Value string
}

// A Page is what a transaction saw of a part of a table: the rows whose keys come after After, in the order of the
// bytes of the keys, the first Limit of them.
type Page struct {
	Table string
	After string
	Limit uint64
	Rows  []Row
}

// MaxKey is how many bytes the name of a table and a key in it may have together. A Client refuses a transaction that
// sets a longer one. Databases have such limits, as both are in an index: that of PostgreSQL is about 2,700 bytes. This
// one is the same for every Store, so that a test with Memory finds what would fail on another.
const MaxKey = 2000

// A Write sets the value of a key, or with Delete removes it.
type Write struct {
	Table  string
	Key    string
	Value  string
	Delete bool
}

// A Store is a database. Any number of goroutines and processes may use it at once.
//
// The model takes each call of Get, List, Commit and View to happen at one moment between the call and its
// return, so the database must be strict serializable for them: there is an order of all the
// calls that explains every result, in which a call that returned before another began comes
// first. It must also keep what it has committed. SQL says which settings of which databases
// do so, and Postgres how it does so itself.
type Store interface {
	// Get returns the value of key in table, and whether it has one.
	Get(table string, key string) (value string, found bool, err error)

	// List returns the rows of table whose keys come after the key after, in the order of the bytes of the
	// keys, the first limit of them.
	List(table string, after string, limit uint64) ([]Row, error)

	// Commit checks that every key in reads has the value given there, or none if Found is
	// false, and that List would return the rows of every page in pages. If so it makes the writes, in their
	// order, and returns Committed. The check and the writes are one step. Otherwise it returns Failed and
	// writes nothing.
	//
	// Failed means that nothing was written and nothing will be. If the Store cannot tell, it
	// returns Unknown: then the step happens as for Committed, once, now or at any later
	// moment, or never. A Store that returns from Commit without knowing must return Unknown.
	Commit(reads []Read, pages []Page, writes []Write) uint64

	// View returns what the Store holds at one moment between the call and the return. That moment is in the
	// same order as those of the other calls: the View has what every Commit before it has written, and nothing of
	// those after it. In particular, a Commit that returned before the call is seen, and one that is called after the
	// return is not. A View does not fail because others write, and nobody waits for it.
	//
	// A Store that cannot do so must return an error.
	View() (View, error)
}

// A Locker is a Store that can lock the keys that a transaction reads, until its Commit. That changes nothing of what
// its calls may return: it lets others who want the same key wait, where they would fail without it. A Store that
// is no Locker is as good for proofs.
type Locker interface {
	Store
	// Hold begins a transaction that will lock keys.
	Hold() (Holder, error)
}

// A Holder is a transaction that has locks. One goroutine at a time uses it, and ends it with Commit or Abort, whatever
// its other calls return. After an error it can only be ended.
type Holder interface {
	// GetForUpdate waits until no other transaction has locked key in table, locks it, and reads it. Like that of Get,
	// its answer is the value at one moment between the call and the return.
	GetForUpdate(table string, key string) (value string, found bool, err error)
	// Get is as that of Store.
	Get(table string, key string) (value string, found bool, err error)
	// List is as that of Store.
	List(table string, after string, limit uint64) ([]Row, error)
	// Commit is as that of Store. It checks the values of locked keys too.
	Commit(reads []Read, pages []Page, writes []Write) uint64
	// Abort ends the transaction without writing.
	Abort()
}

// A txn is a transaction that is being built.
type txn struct {
	mu     sync.Mutex // one call at a time, even if a caller shares a transaction
	failed bool       // a Get or List failed, a key is too long, or the transaction has ended: Commit will not try
	holder Holder     // what it has locked, or nil if nothing
	reads  []Read
	pages  []Page
	rows   []Row // of the last List, or none if it failed
	writes []Write
}

// A Client builds transactions and views on a Store. Package kv has one.
type Client struct {
	mu    sync.Mutex
	store Store
	last  uint64 // the last number given out
	open  map[uint64]*txn
	views map[uint64]*openView // by numbers that are not in open
}

// NewClient returns a Client without a database: every Get, List and Commit fails, and every view.
func NewClient() *Client {
	return &Client{open: map[uint64]*txn{}, views: map[uint64]*openView{}}
}

// Use makes s the database.
func (c *Client) Use(s Store) {
	c.mu.Lock()
	defer c.mu.Unlock()
	c.store = s
}

// Begin starts a transaction.
func (c *Client) Begin() uint64 {
	c.mu.Lock()
	defer c.mu.Unlock()
	c.last++
	c.open[c.last] = &txn{}
	return c.last
}

// find returns the transaction t, or nil if there is none, and the database, or nil if there
// is none. With end it also ends the transaction.
func (c *Client) find(t uint64, end bool) (*txn, Store) {
	c.mu.Lock()
	defer c.mu.Unlock()
	x := c.open[t]
	if end {
		delete(c.open, t)
	}
	return x, c.store
}

// Get reads key in table for the transaction t.
func (c *Client) Get(t uint64, table string, key string) (string, bool) {
	return c.read(t, table, key, false)
}

// GetForUpdate is Get, and locks key until the end of the transaction t if the database is a Locker.
func (c *Client) GetForUpdate(t uint64, table string, key string) (string, bool) {
	return c.read(t, table, key, true)
}

func (c *Client) read(t uint64, table string, key string, forUpdate bool) (string, bool) {
	x, s := c.find(t, false)
	if x == nil {
		return "", false
	}
	x.mu.Lock()
	defer x.mu.Unlock()
	if s == nil || x.failed {
		x.failed = true
		return "", false
	}
	value, found, err := x.get(s, table, key, forUpdate)
	if err != nil {
		x.failed = true
		return "", false
	}
	x.reads = append(x.reads, Read{Table: table, Key: key, Value: value, Found: found})
	return value, found
}

// get reads key in table from s, and locks it before with forUpdate, if s can.
func (x *txn) get(s Store, table string, key string, forUpdate bool) (string, bool, error) {
	if locker, ok := s.(Locker); ok && forUpdate {
		if x.holder == nil {
			holder, err := locker.Hold()
			if err != nil {
				return "", false, err
			}
			x.holder = holder
		}
		return x.holder.GetForUpdate(table, key)
	}
	if x.holder != nil {
		// Not from s: it may have to wait for a connection that only comes free when this transaction ends.
		return x.holder.Get(table, key)
	}
	return s.Get(table, key)
}

// List reads a page of table for the transaction t. It returns the number of its rows, which Row returns.
func (c *Client) List(t uint64, table string, after string, limit uint64) uint64 {
	x, s := c.find(t, false)
	if x == nil {
		return 0
	}
	x.mu.Lock()
	defer x.mu.Unlock()
	x.rows = nil
	if s == nil || x.failed {
		x.failed = true
		return 0
	}
	list := s.List
	if x.holder != nil {
		list = x.holder.List // as in get
	}
	rows, err := list(table, after, limit)
	if err != nil {
		x.failed = true
		return 0
	}
	x.rows = rows
	x.pages = append(x.pages, Page{Table: table, After: after, Limit: limit, Rows: rows})
	return uint64(len(rows))
}

// Row returns the key and the value of the row i of the last List of the transaction t, or "" and "" if there is no
// such row.
func (c *Client) Row(t uint64, i uint64) (string, string) {
	x, _ := c.find(t, false)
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

// Write notes w for the transaction t. If w sets a key that is too long, the transaction fails (MaxKey).
func (c *Client) Write(t uint64, w Write) {
	x, _ := c.find(t, false)
	if x == nil {
		return
	}
	x.mu.Lock()
	defer x.mu.Unlock()
	if !w.Delete && len(w.Table)+len(w.Key) > MaxKey {
		x.failed = true
		return
	}
	x.writes = append(x.writes, w)
}

// Commit ends the transaction t and returns Committed, Failed or Unknown.
//
// After Unknown the transaction is in doubt: the database may still commit it, when it gets to
// it. Later calls, of this process or of the next one after a crash, see the database with or
// without its writes.
func (c *Client) Commit(t uint64) uint64 {
	x, s := c.find(t, true)
	if x == nil {
		return Failed
	}
	x.mu.Lock()
	defer x.mu.Unlock()
	if s == nil || x.failed {
		x.abort()
		return Failed
	}
	var outcome uint64
	if x.holder != nil {
		outcome = x.holder.Commit(x.reads, x.pages, x.writes)
	} else {
		outcome = s.Commit(x.reads, x.pages, x.writes)
	}
	x.failed = true // for a Get or List that had found x before it ended: it must not lock anything now
	if outcome == Committed {
		return Committed
	}
	if outcome == Failed || len(x.writes) == 0 {
		return Failed
	}
	return Unknown
}

// Abort ends the transaction t without writing.
func (c *Client) Abort(t uint64) {
	x, _ := c.find(t, true)
	if x == nil {
		return
	}
	x.mu.Lock()
	defer x.mu.Unlock()
	x.abort()
}

// abort lets go of what the transaction has locked.
func (x *txn) abort() {
	x.failed = true // as in Commit
	if x.holder != nil {
		x.holder.Abort()
	}
}
