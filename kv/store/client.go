// Package store has the databases that package kv can use, and the bookkeeping of kv's
// transactions. It is trusted with kv: see there.
package store

import "sync"

// What Commit returns.
const (
	// Failed: nothing was written.
	Failed uint64 = 0
	// Committed: every key that the transaction read still had the value that it saw, and the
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

// A Write sets the value of a key, or with Delete removes it.
type Write struct {
	Table  string
	Key    string
	Value  string
	Delete bool
}

// A Store is a database. Any number of goroutines and processes may use it at once.
//
// The model takes each call of Get and Commit to happen at one moment between the call and its
// return, so the database must be strict serializable for them: there is an order of all the
// calls that explains every result, in which a call that returned before another began comes
// first. It must also keep what it has committed. SQL says which settings of which databases
// do so, and Postgres how it does so itself.
type Store interface {
	// Get returns the value of key in table, and whether it has one.
	Get(table string, key string) (value string, found bool, err error)

	// Commit checks that every key in reads has the value given there, or none if Found is
	// false. If so it makes the writes, in their order, and returns Committed. The check and
	// the writes are one step. Otherwise it returns Failed and writes nothing.
	//
	// Failed means that nothing was written and nothing will be. If the Store cannot tell, it
	// returns Unknown: then the step happens as for Committed, once, now or at any later
	// moment, or never. A Store that returns from Commit without knowing must return Unknown.
	Commit(reads []Read, writes []Write) uint64
}

// A txn is a transaction that is being built.
type txn struct {
	mu     sync.Mutex // one call at a time, even if a caller shares a transaction
	failed bool       // a Get failed: Commit will not try
	reads  []Read
	writes []Write
}

// A Client builds transactions on a Store. Package kv has one.
type Client struct {
	mu    sync.Mutex
	store Store
	last  uint64 // the last number given out
	open  map[uint64]*txn
}

// NewClient returns a Client without a database: every Get and Commit fails.
func NewClient() *Client {
	return &Client{open: map[uint64]*txn{}}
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
	value, found, err := s.Get(table, key)
	if err != nil {
		x.failed = true
		return "", false
	}
	x.reads = append(x.reads, Read{Table: table, Key: key, Value: value, Found: found})
	return value, found
}

// Write notes w for the transaction t.
func (c *Client) Write(t uint64, w Write) {
	x, _ := c.find(t, false)
	if x == nil {
		return
	}
	x.mu.Lock()
	defer x.mu.Unlock()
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
		return Failed
	}
	outcome := s.Commit(x.reads, x.writes)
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
	c.find(t, true)
}
