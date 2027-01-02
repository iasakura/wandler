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
//	case kv.Unknown:   // in doubt: written, or will be, or never
//	}
//
// A transaction is optimistic. Get reads the database when it is called. Put and Delete only
// note what to write. Commit checks, at one moment, that every key that Get read still has the
// value that Get saw, and if so writes; otherwise it fails and writes nothing. So a committed
// transaction is one step: at that moment the database is as the transaction saw it, and
// changes as the transaction asked. Get does not see what the transaction itself has Put.
//
// A transaction that failed can be done again, as a new one: package retry does that.
//
// List reads many keys at once (list.go). A View is a transaction that only reads, and that never fails because of
// others (view.go).
//
// It is trusted, with package store, which does the work, but for List, BeginView and the methods of View.
// Proofs use the model in Wandler/Kv/Impl.lean instead of this code, so this code, with the database behind it, must do
// nothing the model does not allow. The model is generous: Get, List, Commit and a View may fail or wait
// forever, and after Unknown, or when the process dies in a Commit, the database may commit the
// transaction at any later moment, or never. What it asks of the database is in the comment of
// store.Store.
//
// Transactions are numbers, and tables, keys and values are strings, so that all are plain
// values in the proofs.
package kv

import "github.com/iasakura/wandler/kv/store"

// What Commit returns.
const (
	// Failed: nothing was written.
	Failed uint64 = store.Failed
	// Committed: every key and every page that the transaction read was still as it saw it, and the
	// writes were made, at one moment.
	Committed uint64 = store.Committed
	// Unknown: the transaction is in doubt. It was committed as for Committed, or will be at
	// some later moment, or never. A transaction that writes nothing never ends so.
	Unknown uint64 = store.Unknown
)

var client = store.NewClient()

// Use makes s the database of this process. Call it once, before any transaction. It is not
// part of the model: the model has one database, which holds anything when the program starts.
// Without it, every Get, List and Commit fails, and every View.
func Use(s store.Store) {
	client.Use(s)
}

// Begin starts a transaction. The number it returns is not that of another transaction that
// has not ended. It does not talk to the database.
func Begin() uint64 {
	return client.Begin()
}

// Get reads key in table: its value, and whether it has one. The transaction t will commit only
// if key has not changed by then.
//
// If the read fails, Get returns "" and false, and t will not commit: its Commit returns Failed.
func Get(t uint64, table string, key string) (string, bool) {
	return client.Get(t, table, key)
}

// GetForUpdate is Get for a key that the transaction will change, or that many others change at the same time.
//
// With Get, all but one of the transactions that have read the same value of a key and change it fail. GetForUpdate
// locks the key until the transaction ends, if the database can do that (store.Postgres): others who want to lock or
// change the key wait, and then see the new value. So they seldom fail, which matters for a counter or a
// stock. Proofs know nothing of the lock. It is the same as Get in the model, and Commit may fail
// after it as well, so a caller has to be ready to do the transaction again (package retry).
//
// Some things to keep in mind:
//
//   - Two transactions that lock the same two keys in different orders wait for each other. The database ends one
//     of them, which fails, but only after a second or so. So lock keys in the same order everywhere.
//   - A transaction that has locked a key has a connection to the database until it ends. It must end, by Commit or
//     Abort, and soon: no requests to other servers, and no other transactions, in between. If it does nothing for
//     10 seconds the database ends it, and it will not commit.
func GetForUpdate(t uint64, table string, key string) (string, bool) {
	return client.GetForUpdate(t, table, key)
}

// Put makes the transaction t set key in table to value when it commits.
//
// The name of the table and the key may have store.MaxKey (2000) bytes together. If they have more, t will not commit: its
// Commit returns Failed, and doing it again does not help. Proofs need not show that keys are short enough, as in the
// model Commit may fail at any time. But a client whose text is part of a key should hear of the mistake before (see
// input.IsName), and not that the service is unavailable.
func Put(t uint64, table string, key string, value string) {
	client.Write(t, store.Write{Table: table, Key: key, Value: value})
}

// Delete makes the transaction t remove key from table when it commits.
func Delete(t uint64, table string, key string) {
	client.Write(t, store.Write{Table: table, Key: key, Delete: true})
}

// Commit ends the transaction t and returns Committed, Failed or Unknown.
//
// After Unknown the transaction is in doubt: the database may still commit it, when it gets to
// it. Later transactions, of this process or of the next one after a crash, see the database
// with or without its writes.
func Commit(t uint64) uint64 {
	return client.Commit(t)
}

// Abort ends the transaction t without writing.
func Abort(t uint64) {
	client.Abort(t)
}
