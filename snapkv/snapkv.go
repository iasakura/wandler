// Package snapkv is what the verified code knows of a database with snapshot isolation: tables
// of keys and values, changed by transactions.
//
//	t := snapkv.Begin()
//	balance, found := snapkv.Get(t, "accounts", "alice")
//	if found {
//		snapkv.Put(t, "accounts", "alice", balance+"0")
//	}
//	switch snapkv.Commit(t) {
//	case snapkv.Committed: // "alice" was not written since Begin, and has the new value
//	case snapkv.Failed:    // nothing was written, and what Get returned may be wrong
//	case snapkv.Unknown:   // written or not
//	}
//
// Begin takes a snapshot of the database. Get reads the snapshot: it does not see what other
// transactions commit after Begin, nor what its own transaction has Put. Put and Delete only
// note what to write. Commit writes, at one moment, unless a transaction that committed after
// Begin has written one of the same keys; then it fails and writes nothing. Commit does not
// look at what the transaction read. So two transactions that read the same keys and write
// different ones can both commit (write skew); a transaction that must not be overtaken on a
// key that it only reads has to write the key back.
//
// A Get can fail, and the transaction learns of it only from Commit, which then returns
// Failed. So nothing that Get returned is to be used before Commit has returned Committed,
// also in a transaction that writes nothing.
//
// It is trusted, with package store, which does the work. Proofs use the model in
// Wandler/SnapKv/Impl.lean instead of this code, so this code, with the database behind it,
// must do nothing the model does not allow. The model is generous: Begin, Get and Commit may
// fail or wait forever, and after Unknown the writes may have been made or not. What it asks
// of the database is in the comments of store.Store and store.Txn.
//
// Transactions are numbers, and tables, keys and values are strings, so that all are plain
// values in the proofs.
package snapkv

import "github.com/iasakura/wandler/snapkv/store"

// What Commit returns.
const (
	// Failed: nothing was written.
	Failed uint64 = store.Failed
	// Committed: the writes were made, at one moment, and no transaction that committed after
	// Begin had written one of the keys. Every Get of the transaction returned what the key
	// had at Begin.
	Committed uint64 = store.Committed
	// Unknown: either as Committed, or nothing was written. A transaction that writes nothing
	// never ends so.
	Unknown uint64 = store.Unknown
)

var client = store.NewClient()

// Use makes s the database of this process. Call it once, before any transaction. It is not
// part of the model: the model has one database, which holds anything when the program starts.
// Without it, every transaction fails.
func Use(s store.Store) {
	client.Use(s)
}

// Begin starts a transaction and takes its snapshot. The number it returns is not that of
// another transaction that has not ended.
//
// If the database does not answer, the transaction is one whose Gets return "" and false and
// whose Commit returns Failed.
func Begin() uint64 {
	return client.Begin()
}

// Get reads key in table in the snapshot of t: its value, and whether it has one.
//
// If the read fails, Get returns "" and false, and t will not commit: its Commit returns Failed.
func Get(t uint64, table string, key string) (string, bool) {
	return client.Get(t, table, key)
}

// Put makes the transaction t set key in table to value when it commits.
func Put(t uint64, table string, key string, value string) {
	client.Write(t, store.Write{Table: table, Key: key, Value: value})
}

// Delete makes the transaction t remove key from table when it commits. For other
// transactions that is a write of key, as Put is.
func Delete(t uint64, table string, key string) {
	client.Write(t, store.Write{Table: table, Key: key, Delete: true})
}

// Commit ends the transaction t and returns Committed, Failed or Unknown.
//
// After Unknown the writes may still be made later, when the database gets to them. A snapshot
// that this process takes after that could lack a commit that, in the model, happened before
// Commit returned. So from then on every transaction of this process fails without asking the
// database, and the program should end: a new process starts with whatever the database then
// holds.
func Commit(t uint64) uint64 {
	return client.Commit(t)
}

// Abort ends the transaction t without writing.
func Abort(t uint64) {
	client.Abort(t)
}
