// Package store has the databases that package snapkv can use, and the bookkeeping of snapkv's
// transactions. It is trusted with snapkv: see there.
package store

import "sync"

// What Commit returns.
const (
	// Failed: nothing was written.
	Failed uint64 = 0
	// Committed: the writes were made, at one moment, and no transaction that committed after
	// the snapshot was taken had written one of the keys.
	Committed uint64 = 1
	// Unknown: either as Committed, or nothing was written. A transaction that writes nothing
	// never ends so.
	Unknown uint64 = 2
)

// A Write sets the value of a key, or with Delete removes it.
type Write struct {
	Table  string
	Key    string
	Value  string
	Delete bool
}

// A Store is a database with snapshot isolation. Any number of goroutines and processes may
// use it at once.
//
// The model takes a transaction to happen at two moments: Begin takes the snapshot at a moment
// between its call and its return, and Commit writes at a moment between its call and its
// return. The database must fit that: see Txn. It must also keep what it has committed.
//
// The only Store here is Memory. One on a real database would keep a transaction of the
// database open from Begin to Commit, at the level that the database calls snapshot isolation
// (REPEATABLE READ in PostgreSQL), and would have to see to three things. The database takes
// the snapshot when Begin says, which for many is at the first read and not at BEGIN. A
// removed key stays a row that says so, because a database finds a conflict by a row that
// both transactions wrote. And an error of COMMIT that does not say that the database rolled
// back is Unknown.
type Store interface {
	// Begin starts a transaction and takes its snapshot: what every transaction that
	// committed before some moment has written, and nothing else. That moment is between the
	// call and the return. So the snapshot has every commit that had returned before the call.
	Begin() (Txn, error)
}

// A Txn is a transaction of a Store. It is used by one goroutine at a time.
type Txn interface {
	// Get returns the value of key in table in the snapshot, and whether it has one. It
	// does not see what other transactions have committed since Begin.
	Get(table string, key string) (value string, found bool, err error)

	// Commit makes the writes, in their order, and ends the transaction. The writes are one
	// step. Commit succeeds only if no transaction that committed after the snapshot was
	// taken has written (set or removed) one of the keys that the writes name: the first
	// committer wins. Otherwise it returns Failed and writes nothing.
	//
	// Failed means that nothing was written and nothing will be. If the Store cannot tell, it
	// returns Unknown: then the step happened as for Committed, once, or will never happen. It
	// may happen after the return, which is why a Client stops using the database after an
	// Unknown (see Client.Commit).
	Commit(writes []Write) uint64

	// Abort ends the transaction without writing.
	Abort()
}

// A txn is a transaction that is being built.
type txn struct {
	mu     sync.Mutex // one call at a time, even if a caller shares a transaction
	tx     Txn        // nil when Begin or a Get failed: Commit will not try
	writes []Write
}

// A Client builds transactions on a Store. Package snapkv has one.
type Client struct {
	mu     sync.Mutex
	store  Store
	last   uint64 // the last number given out
	open   map[uint64]*txn
	broken bool // a Commit returned Unknown
}

// NewClient returns a Client without a database: every transaction fails.
func NewClient() *Client {
	return &Client{open: map[uint64]*txn{}}
}

// Use makes s the database.
func (c *Client) Use(s Store) {
	c.mu.Lock()
	defer c.mu.Unlock()
	c.store = s
	c.broken = false
}

// database returns the database, or nil if it is not to be used.
func (c *Client) database() Store {
	c.mu.Lock()
	defer c.mu.Unlock()
	if c.broken {
		return nil
	}
	return c.store
}

// Begin starts a transaction, and takes its snapshot. If that fails, the transaction is one
// whose Gets and Commit fail.
func (c *Client) Begin() uint64 {
	x := &txn{}
	if s := c.database(); s != nil {
		tx, err := s.Begin()
		if err == nil {
			x.tx = tx
		}
	}
	c.mu.Lock()
	defer c.mu.Unlock()
	c.last++
	c.open[c.last] = x
	return c.last
}

// find returns the transaction t, or nil if there is none. With end it also ends it.
func (c *Client) find(t uint64, end bool) *txn {
	c.mu.Lock()
	defer c.mu.Unlock()
	x := c.open[t]
	if end {
		delete(c.open, t)
	}
	return x
}

// fail makes x a transaction that has failed. The caller holds x.mu.
func (x *txn) fail() {
	if x.tx != nil {
		x.tx.Abort()
		x.tx = nil
	}
}

// Get reads key in table in the snapshot of the transaction t.
func (c *Client) Get(t uint64, table string, key string) (string, bool) {
	x := c.find(t, false)
	if x == nil {
		return "", false
	}
	x.mu.Lock()
	defer x.mu.Unlock()
	if x.tx == nil {
		return "", false
	}
	if c.database() == nil {
		x.fail()
		return "", false
	}
	value, found, err := x.tx.Get(table, key)
	if err != nil {
		x.fail()
		return "", false
	}
	return value, found
}

// Write notes w for the transaction t.
func (c *Client) Write(t uint64, w Write) {
	x := c.find(t, false)
	if x == nil {
		return
	}
	x.mu.Lock()
	defer x.mu.Unlock()
	x.writes = append(x.writes, w)
}

// Commit ends the transaction t and returns Committed, Failed or Unknown. It returns Failed if
// Begin or a Get of the transaction failed. A transaction that has read all it asked for and
// writes nothing is Committed without asking the database.
//
// After Unknown the writes may still be made later, when the database gets to them. A snapshot
// that this process takes after that could then lack a commit that, in the model, happened
// before Commit returned. So from then on every Begin, every Get and every Commit that writes
// fails without asking the database.
func (c *Client) Commit(t uint64) uint64 {
	x := c.find(t, true)
	if x == nil {
		return Failed
	}
	x.mu.Lock()
	defer x.mu.Unlock()
	if x.tx == nil {
		return Failed
	}
	if len(x.writes) == 0 {
		x.tx.Abort()
		return Committed
	}
	if c.database() == nil {
		x.tx.Abort()
		return Failed
	}
	outcome := x.tx.Commit(x.writes)
	if outcome == Committed || outcome == Failed {
		return outcome
	}
	c.mu.Lock()
	c.broken = true
	c.mu.Unlock()
	return Unknown
}

// Abort ends the transaction t without writing.
func (c *Client) Abort(t uint64) {
	x := c.find(t, true)
	if x == nil {
		return
	}
	x.mu.Lock()
	defer x.mu.Unlock()
	x.fail()
}
