// Package retry does a transaction of package kv again if it fails.
//
// A transaction fails if another one changes a key that it has read before it commits. That is no error:
// the same transaction, begun anew, sees the new value. So an application that answers every failure
// with an error refuses requests only because others come at the same time.
//
//	balance := ""
//	outcome := retry.Do(3, func(t uint64) bool {
//		b, found := kv.Get(t, "accounts", "alice")
//		if !found {
//			return false
//		}
//		kv.Put(t, "accounts", "alice", b+"0")
//		balance = b + "0"
//		return true
//	})
//	if outcome == kv.Committed {
//		// the account now has balance
//	}
//
// It is verified: Wandler/Proof/Retry.lean has what Do does.
package retry

import "github.com/iasakura/wandler/kv"

// Refused is what Do returns if f returned false. It is none of kv.Failed, kv.Committed and kv.Unknown.
const Refused uint64 = 3

// Do begins a transaction, calls f with it, and commits it. If Commit fails, Do begins again with a new
// transaction, and calls f at most tries times in all (and at least once).
//
// So f may run several times, and only its last run counts. What it has seen and kept in variables holds if Do
// returns kv.Committed: at the moment of the commit, the database was as that run saw it. f must not end
// the transaction. If it returns false, Do ends the transaction without writing and returns Refused. Then,
// and when Do returns kv.Failed, nothing was written.
//
// After kv.Unknown the transaction is in doubt, and the database may still commit it. So Do does not
// try again, and the caller must not either, unless it does no harm to do the transaction twice.
func Do(tries uint64, f func(t uint64) bool) uint64 {
	for i := uint64(1); ; i++ {
		t := kv.Begin()
		if !f(t) {
			kv.Abort(t)
			return Refused
		}
		outcome := kv.Commit(t)
		if outcome != kv.Failed || i >= tries {
			return outcome
		}
	}
}

// DoOrStop is Do for a program that ends when it does not know whether a transaction was committed: then it calls stop,
// which must not return. Whoever starts the program again finds out from the database. DoOrStop returns whether the
// transaction was committed. If not, nothing was written.
func DoOrStop(tries uint64, stop func(), f func(t uint64) bool) bool {
	outcome := Do(tries, f)
	if outcome == kv.Unknown {
		stop()
	}
	return outcome == kv.Committed
}
