/-
A database with snapshot isolation as the server sees it: a GooseLang extension
[Trusted definitions!].

The database is a `Snapshot.State` of `Wandler/App/Snapshot.lean`: what it holds, and what each
transaction has committed since the program started. A program changes it by transactions. A
transaction (`SnapTxn`) has the snapshot that `Begin` took, and what `Put` and `Delete` noted to
write. `Begin` and `Commit` are the steps `begin` and `commit` of `Snapshot.Step`:

* `Begin` returns a number that no open transaction has. Its transaction has what the database
  holds at that step, and how many transactions have committed. Or `Begin` fails: then the
  transaction has no snapshot.
* `Get` returns the value that the key has in the snapshot. It does not look at the database. Or
  it fails: then the transaction loses its snapshot. A `Get` of a transaction without a snapshot
  returns what it does for a key without a value.
* `Commit` writes, if no transaction that committed after the snapshot was taken has written one
  of the keys (`Snapshot.NoConflict`: the first committer wins). Or it fails without writing; it
  does for a transaction without a snapshot, and may without a reason.
* `Commit` may also answer that it does not know (`snapUnknown`): then it has written as a commit
  would, or not at all. A transaction that writes nothing never ends so.

A key is never without a trace once it was written: `Delete` writes that the key has no value
(`none`). So a removal is a write that other transactions conflict with.

What the model assumes of the real database: `Begin` takes the snapshot at one moment between its
call and its return, the snapshot has what every transaction that committed before that moment
wrote and nothing else, a commit takes effect at one moment between the call of `Commit` and its
return, it does so only without a conflict, a `Commit` that failed has written nothing, and
nothing else changes the database. `snapkv/store/client.go` says the same of a `Store`; the only
one so far is in memory. The model has no crash of the server or of the database, and no other
program that writes.

When the program starts, the database may hold anything, and no commit is recorded: the record is
there for the transactions of the program, which all begin later.
-/
module

public import Perennial.Std.GMap
public import Perennial.GooseLang.Lang
public import Wandler.App.Snapshot

@[expose] public section

namespace Wandler
open Perennial

/-- A place in the database: a table, and a key in it. -/
abbrev SnapKey : Type := GoString × GoString

/-- What the keys have: a value, or `none` for a key that was removed. A key that was never
written is not there. -/
abbrev SnapStore : Type := GMap SnapKey (Option GoString)

/-- The database: what it holds, and what each transaction has committed since the program
started, oldest first. -/
abbrev SnapState : Type := Snapshot.State SnapKey (Option GoString)

/-- The value of `key` in `view`, if it has one. -/
def SnapStore.valueOf (view : SnapStore) (key : SnapKey) : Option GoString := (view !! key).join

/-- A transaction that the program is building. -/
structure SnapTxn where
  /-- The snapshot: how many transactions had committed when `Begin` took it, and what the
  database held then. `none` if `Begin` or a `Get` of the transaction failed. -/
  snapshot : Option (Nat × SnapStore) := none
  /-- What it writes when it commits: the value to give each key that a `Put` or a `Delete` named,
  `none` to remove it. -/
  writes : SnapStore := ∅

namespace SnapTxn

/-- After a `Put` (`some value`) or a `Delete` (`none`) of `key`. -/
def write (txn : SnapTxn) (key : SnapKey) (value : Option GoString) : SnapTxn :=
  { txn with writes := <[key := value]> txn.writes }

/-- After a `Get` that failed. -/
def fail (txn : SnapTxn) : SnapTxn := { txn with snapshot := none }

end SnapTxn

/-- The transactions that the program has begun and not ended, by their numbers. -/
abbrev SnapOpen : Type := GMap w64 SnapTxn

/-- `opened`, with the transaction `t` changed by `change`, if `t` is open. -/
def SnapOpen.change (opened : SnapOpen) (t : w64) (change : SnapTxn → SnapTxn) : SnapOpen :=
  match opened !! t with
  | some txn => <[t := change txn]> opened
  | none => opened

/-- What `Commit` returns. -/
def snapFailed : w64 := W64 0
def snapCommitted : w64 := W64 1
def snapUnknown : w64 := W64 2

@[reducible] def snapExt : GooseExt where
  name := "github.com/iasakura/wandler/snapkv"
  Val := Empty
  LocalState := SnapOpen
  GlobalState := SnapState
  localState_inhabited := ⟨∅⟩
  globalState_inhabited := ⟨⟨∅, []⟩⟩

section snapkv
variable [GooseExts] [GoGlobalContext]

/-- The step of the operation `op` with argument `v`, when the transactions `opened` are open and
the database is in `state`. An operation that waits steps to itself. -/
def SnapStep (op : String) (v : val) (opened : SnapOpen) (state : SnapState) (e' : Expr)
    (opened' : SnapOpen) (state' : SnapState) : Prop :=
  match op with
  | "Begin" => v = #() ∧ state' = state ∧
      ((opened' = opened ∧ e' = ExternalOp snapExt.name "Begin" (Val v)) ∨
       ∃ (t : w64) (snapshot : Option (Nat × SnapStore)), opened !! t = none ∧
         (snapshot = none ∨ snapshot = some (state.commits.length, state.store)) ∧
         opened' = <[t := ({ snapshot := snapshot } : SnapTxn)]> opened ∧ e' = Val #t)
  | "Get" => ∃ (t : w64) (table key : GoString), v = PairV (PairV #t #table) #key ∧
      state' = state ∧
      ((opened' = opened ∧ e' = ExternalOp snapExt.name "Get" (Val v)) ∨
       (opened' = opened.change t (·.fail) ∧ e' = Val (PairV #(go!"") #false)) ∨
       ∃ (txn : SnapTxn) (start : Nat) (view : SnapStore),
         opened !! t = some txn ∧ txn.snapshot = some (start, view) ∧ opened' = opened ∧
         e' = Val (PairV #((view.valueOf (table, key)).getD (go!""))
           #(view.valueOf (table, key)).isSome))
  | "Put" => ∃ (t : w64) (table key value : GoString),
      v = PairV (PairV (PairV #t #table) #key) #value ∧ state' = state ∧
      opened' = opened.change t (·.write (table, key) (some value)) ∧ e' = Val #()
  | "Delete" => ∃ (t : w64) (table key : GoString), v = PairV (PairV #t #table) #key ∧
      state' = state ∧ opened' = opened.change t (·.write (table, key) none) ∧ e' = Val #()
  | "Commit" => ∃ t : w64, v = #t ∧
      ((opened' = opened ∧ state' = state ∧ e' = ExternalOp snapExt.name "Commit" (Val v)) ∨
       (opened' = opened.delete t ∧
         ((state' = state ∧ e' = Val #snapFailed) ∨
          ∃ (txn : SnapTxn) (start : Nat) (view : SnapStore),
            opened !! t = some txn ∧ txn.snapshot = some (start, view) ∧
            ((Snapshot.NoConflict state start txn.writes ∧ state' = state.commit txn.writes ∧
                e' = Val #snapCommitted) ∨
             (txn.writes ≠ ∅ ∧
               (state' = state ∨
                 (Snapshot.NoConflict state start txn.writes ∧
                   state' = state.commit txn.writes)) ∧
               e' = Val #snapUnknown)))))
  | "Abort" => ∃ t : w64, v = #t ∧ opened' = opened.delete t ∧ state' = state ∧ e' = Val #()
  | _ => False

end snapkv

/-- The extension's semantics. It does not touch the heap. A crash of the server ends its
transactions and leaves the database as it is. -/
instance snap_semantics : ExtSemantics snapExt where
  step := fun _ op v σ opened state e' σ' opened' state' =>
    σ' = σ ∧ SnapStep op v opened state e' opened' state'
  crash _ opened' := opened' = ∅

end Wandler
