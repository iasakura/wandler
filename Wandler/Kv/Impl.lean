/-
The database as the server sees it: a GooseLang extension [Trusted definitions!].

The database holds tables of keys and values (`KvStore`). A program changes it by transactions.
A transaction (`KvTxn`) is built in the program: `Get` reads a key and notes what it saw, `Put`
and `Delete` note what to write. `Commit` is the only operation that writes. In one step it
checks that every key that the transaction read still has the value that it saw
(`KvTxn.Current`), and writes (`KvTxn.apply`). So a transaction that commits is one step: the
database is as the transaction saw it, and changes as the transaction asked.

This is a specification of what `kv/` and the database behind it may do, for one server
process:

* `Begin` returns a number that no open transaction has.
* `Get` returns the value that the key has at that step, or fails, or waits. A failed `Get`
  returns what it does for a key without a value, and its transaction does not commit.
* `Commit` writes if the check holds, or fails without writing, or waits. Failure needs no
  reason.
* `Commit` may also answer that it does not know (`kvUnknown`): then it has written as a commit
  would, or not at all. A transaction that writes nothing never ends so.

What the model assumes of the real database: each `Get` and each `Commit` takes effect at one
moment between its call and its return (the database is strict serializable for these
operations), a `Commit` that failed has written nothing, and nothing else changes the database.
`kv/store/sql.go` says which settings of which databases give that. The model has no crash of the
server or of the database, no other program that writes, and no weaker isolation.

When the program starts, the database may hold anything.
-/
module

public import Perennial.Std.GMap
public import Perennial.GooseLang.Lang

@[expose] public section

namespace Wandler
open Perennial

/-- A place in the database: a table, and a key in it. -/
abbrev KvKey : Type := GoString × GoString

/-- What the database holds: the value of each key that has one. -/
abbrev KvStore : Type := GMap KvKey GoString

/-- A transaction that the program is building. -/
structure KvTxn where
  /-- What each `Get` saw, the first one first: the key, and `some` of what the key had, which is
  its value or `none` if it had no value. For a `Get` that failed it is `none`. -/
  reads : List (KvKey × Option (Option GoString)) := []
  /-- What each `Put` and `Delete` asked for, the first one first: the key, and the value to give
  it, `none` to remove it. -/
  writes : List (KvKey × Option GoString) := []

namespace KvTxn

/-- After a `Get` of `key` that saw `seen`. -/
def read (txn : KvTxn) (key : KvKey) (seen : Option (Option GoString)) : KvTxn :=
  { txn with reads := txn.reads ++ [(key, seen)] }

/-- After a `Put` (`some value`) or a `Delete` (`none`) of `key`. -/
def write (txn : KvTxn) (key : KvKey) (value : Option GoString) : KvTxn :=
  { txn with writes := txn.writes ++ [(key, value)] }

/-- No `Get` of the transaction failed, and every key that it read has, in `store`, what the
transaction saw. -/
def Current (txn : KvTxn) (store : KvStore) : Prop :=
  ∀ key seen, (key, seen) ∈ txn.reads → seen = some (store !! key)

/-- `store` after one write. -/
def applyWrite (store : KvStore) (write : KvKey × Option GoString) : KvStore :=
  match write.2 with
  | some value => <[write.1 := value]> store
  | none => store.delete write.1

/-- `store` after the writes of the transaction, in their order. -/
def apply (txn : KvTxn) (store : KvStore) : KvStore := txn.writes.foldl applyWrite store

end KvTxn

/-- The transactions that the program has begun and not ended, by their numbers. -/
abbrev KvOpen : Type := GMap w64 KvTxn

/-- `opened`, with the transaction `t` changed by `change`, if `t` is open. -/
def KvOpen.change (opened : KvOpen) (t : w64) (change : KvTxn → KvTxn) : KvOpen :=
  match opened !! t with
  | some txn => <[t := change txn]> opened
  | none => opened

/-- What `Commit` returns. -/
def kvFailed : w64 := W64 0
def kvCommitted : w64 := W64 1
def kvUnknown : w64 := W64 2

@[reducible] def kvExt : GooseExt where
  name := "github.com/iasakura/wandler/kv"
  Val := Empty
  LocalState := KvOpen
  GlobalState := KvStore
  localState_inhabited := ⟨∅⟩
  globalState_inhabited := ⟨∅⟩

section kv
variable [GooseExts] [GoGlobalContext]

/-- The step of the operation `op` with argument `v`, when the transactions `opened` are open and
the database holds `store`. -/
def KvStep (op : String) (v : val) (opened : KvOpen) (store : KvStore) (e' : Expr)
    (opened' : KvOpen) (store' : KvStore) : Prop :=
  match op with
  | "Begin" => v = #() ∧ store' = store ∧
      ((∃ t : w64, opened !! t = none ∧ opened' = <[t := ({} : KvTxn)]> opened ∧ e' = Val #t) ∨
       ((∀ t : w64, opened !! t ≠ none) ∧ opened' = opened ∧
         e' = ExternalOp kvExt.name "Begin" (Val v)))
  | "Get" => ∃ (t : w64) (table key : GoString), v = PairV (PairV #t #table) #key ∧
      store' = store ∧
      ((opened' = opened ∧ e' = ExternalOp kvExt.name "Get" (Val v)) ∨
       ∃ seen : Option (Option GoString), (seen = none ∨ seen = some (store !! (table, key))) ∧
         opened' = opened.change t (·.read (table, key) seen) ∧
         e' = Val (PairV #(seen.join.getD (go!"")) #seen.join.isSome))
  | "Put" => ∃ (t : w64) (table key value : GoString),
      v = PairV (PairV (PairV #t #table) #key) #value ∧ store' = store ∧
      opened' = opened.change t (·.write (table, key) (some value)) ∧ e' = Val #()
  | "Delete" => ∃ (t : w64) (table key : GoString), v = PairV (PairV #t #table) #key ∧
      store' = store ∧ opened' = opened.change t (·.write (table, key) none) ∧ e' = Val #()
  | "Commit" => ∃ t : w64, v = #t ∧
      ((opened' = opened ∧ store' = store ∧ e' = ExternalOp kvExt.name "Commit" (Val v)) ∨
       (opened' = opened.delete t ∧
         ((store' = store ∧ e' = Val #kvFailed) ∨
          ∃ txn : KvTxn, opened !! t = some txn ∧
            ((txn.Current store ∧ store' = txn.apply store ∧ e' = Val #kvCommitted) ∨
             (txn.writes ≠ [] ∧
               (store' = store ∨ (txn.Current store ∧ store' = txn.apply store)) ∧
               e' = Val #kvUnknown)))))
  | "Abort" => ∃ t : w64, v = #t ∧ opened' = opened.delete t ∧ store' = store ∧ e' = Val #()
  | _ => False

end kv

/-- The extension's semantics. It does not touch the heap. A crash of the server ends its
transactions and leaves the database as it is. A run may start with anything in the database. -/
instance kv_semantics : ExtSemantics kvExt where
  step := fun _ op v σ opened store e' σ' opened' store' =>
    σ' = σ ∧ KvStep op v opened store e' opened' store'
  crash _ opened' := opened' = ∅

end Wandler
