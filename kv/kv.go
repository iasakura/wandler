// Package kv is what the verified code knows of a database: tables of keys and values, changed
// by transactions.
//
//	t := kv.Begin()
//	balance, found := kv.Get(t, "accounts", "alice")
//	if found {
//		kv.Put(t, "accounts", "alice", balance+"0")
//	}
//	switch kv.Commit(t) {
//	case kv.Committed: // "alice" still had the value that Get saw, and now has the new one
//	case kv.Failed:    // nothing was written
//	case kv.Unknown:   // written or not
//	}
//
// A transaction is optimistic. Get reads the database when it is called. Put and Delete only
// note what to write. Commit checks, at one moment, that every key that Get read still has the
// value that Get saw, and if so writes; otherwise it fails and writes nothing. So a committed
// transaction is one step: at that moment the database is as the transaction saw it, and
// changes as the transaction asked. Get does not see what the transaction itself has Put.
//
// It is trusted. Proofs use the model in Wandler/Kv/Impl.lean instead of this code, so this
// code, with the database behind it, must do nothing the model does not allow. The model is
// generous: Get and Commit may fail or wait forever, and after Unknown the writes may have been
// made or not. What it asks of the database is in the comment of Store.
//
// Transactions are numbers, and tables, keys and values are strings, so that all are plain
// values in the proofs.
package kv

import "sync"

// What Commit returns.
const (
	// Failed: nothing was written.
	Failed uint64 = 0
	// Committed: every key that the transaction read still had the value that it saw, and the
	// writes were made, at one moment.
	Committed uint64 = 1
	// Unknown: either as Committed, or nothing was written. A transaction that writes nothing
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
// do so.
type Store interface {
	// Get returns the value of key in table, and whether it has one.
	Get(table string, key string) (value string, found bool, err error)

	// Commit checks that every key in reads has the value given there, or none if Found is
	// false. If so it makes the writes, in their order, and returns Committed. The check and
	// the writes are one step. Otherwise it returns Failed and writes nothing.
	//
	// Failed means that nothing was written and nothing will be. If the Store cannot tell, it
	// returns Unknown: then the step happened as for Committed, once, or will never happen. It
	// may happen after the return, which is why this package stops using the database after an
	// Unknown (see Commit).
	Commit(reads []Read, writes []Write) uint64
}

// A txn is a transaction that is being built.
type txn struct {
	mu     sync.Mutex // one call at a time, even if a caller shares a transaction
	failed bool       // a Get failed: Commit will not try
	reads  []Read
	writes []Write
}

var (
	mu     sync.Mutex
	store  Store
	last   uint64 // the last number given out
	open   = map[uint64]*txn{}
	broken bool // a Commit returned Unknown
)

// Use makes s the database of this process. Call it once, before any transaction. It is not
// part of the model: the model has one database, which holds anything when the program starts.
// Without it, every Get and Commit fails.
func Use(s Store) {
	mu.Lock()
	defer mu.Unlock()
	store = s
	broken = false
}

// Begin starts a transaction. The number it returns is not that of another transaction that
// has not ended. It does not talk to the database.
func Begin() uint64 {
	mu.Lock()
	defer mu.Unlock()
	last++
	open[last] = &txn{}
	return last
}

// find returns the transaction t, or nil if there is none, and the database, or nil if it is
// not to be used. With end it also ends the transaction.
func find(t uint64, end bool) (*txn, Store) {
	mu.Lock()
	defer mu.Unlock()
	x := open[t]
	if end {
		delete(open, t)
	}
	if broken {
		return x, nil
	}
	return x, store
}

// Get reads key in table: its value, and whether it has one. The transaction t will commit only
// if key has not changed by then.
//
// If the read fails, Get returns "" and false, and t will not commit: its Commit returns Failed.
func Get(t uint64, table string, key string) (string, bool) {
	x, s := find(t, false)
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

// Put makes the transaction t set key in table to value when it commits.
func Put(t uint64, table string, key string, value string) {
	write(t, Write{Table: table, Key: key, Value: value})
}

// Delete makes the transaction t remove key from table when it commits.
func Delete(t uint64, table string, key string) {
	write(t, Write{Table: table, Key: key, Delete: true})
}

func write(t uint64, w Write) {
	x, _ := find(t, false)
	if x == nil {
		return
	}
	x.mu.Lock()
	defer x.mu.Unlock()
	x.writes = append(x.writes, w)
}

// Commit ends the transaction t and returns Committed, Failed or Unknown.
//
// After Unknown the writes may still be made later, when the database gets to them. Nothing
// that this process learns from the database after that could be explained by a step that
// happened before Commit returned. So from then on every Get and Commit of this process fails
// without asking the database, and the program should end: a new process starts with whatever
// the database then holds.
func Commit(t uint64) uint64 {
	x, s := find(t, true)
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
	mu.Lock()
	broken = true
	mu.Unlock()
	return Unknown
}

// Abort ends the transaction t without writing.
func Abort(t uint64) {
	find(t, true)
}
