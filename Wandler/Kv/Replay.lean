/-
A program that checks histories of a real database against the model of `Wandler/Kv/Impl.lean`.

A test runs clients on a database and notes each of their calls: when it started, when it returned, and
what it answered. Then somebody, whom we need not trust, says how the model explains that: in which order
the calls took effect, and when the transactions in doubt were committed. `isExplanation` checks it by
carrying out the steps. `isExplanation_explained` in `Wandler/Kv/ReplayFacts.lean` says what it is worth:
the model has an execution in which each call takes effect between its start and its return, with the
answer that it gave.

This file has no proofs and no model, so that the program for the tests (`Tools/Model.lean`) can have it.
-/
module

public import Wandler.Http.Bytes

@[expose] public section

namespace Wandler.Replay

/-- A table, and a key in it. -/
abbrev Key : Type := Bytes × Bytes

/-- What a `List` asks for: the keys of `table` after the key `after`, the first `limit` of them. -/
structure Range where
  table : Bytes
  after : Bytes
  limit : Nat

/-- A transaction as a client noted it. -/
structure Txn where
  /-- What each `Get` saw: the key, and its value or `none` if it had none. -/
  reads : List (Key × Option Bytes)
  /-- What each `List` saw: what it asked for, and the rows, each a key and its value. -/
  lists : List (Range × List (Bytes × Bytes))
  /-- What each `Put` and `Delete` asked for, the first one first: the key, and the value to give it or
  `none` to remove it. -/
  writes : List (Key × Option Bytes)

/-- A call of the database, and what it answered. -/
inductive Call where
  | get (key : Key) (seen : Option Bytes)
  | getFailed (key : Key)
  | list (range : Range) (seen : List (Bytes × Bytes))
  | listFailed (range : Range)
  | committed (txn : Txn)
  | failed (txn : Txn)
  /-- `Commit` answered that it does not know, or the client died before it got an answer. -/
  | unknown (txn : Txn)
  /-- A `BeginView` whose view has ended well, with what was read in it. It has no writes. -/
  | view (seen : Txn)

/-- A call with the times of its start and its return. -/
structure TimedCall where
  start : Nat
  /-- `none` if it did not return. -/
  finish : Option Nat
  call : Call

/-- A step of an explanation. -/
inductive Step where
  /-- The call takes effect. For `unknown`, its transaction is in doubt from now on. -/
  | call (call : TimedCall)
  /-- The database commits a transaction in doubt: the one at `position` in the list of them. -/
  | settle (position : Nat)

/-- The history that the steps explain. -/
def callsOf (steps : List Step) : List TimedCall :=
  steps.filterMap fun
    | .call call => some call
    | .settle _ => none

/-- Where an explanation has got to. -/
structure State where
  /-- No later step is before this time. -/
  time : Nat := 0
  /-- What the database holds: each key that has a value, once. -/
  store : List (Key × Bytes) := []
  inDoubt : List Txn := []

/-- `rows` is what `range` asks for: `KvStore.IsPage`, for a database that holds `store`. -/
def isPage (store : List (Key × Bytes)) (range : Range) (rows : List (Bytes × Bytes)) : Bool :=
  let isFull := rows.length == range.limit
  rows.all (fun (key, value) =>
    store.lookup (range.table, key) == some value && decide (range.after < key)) &&
  decide (rows.Pairwise fun row later => row.1 < later.1) &&
  decide (rows.length ≤ range.limit) &&
  store.all fun ((table, key), value) =>
    table != range.table || !decide (range.after < key) || rows.contains (key, value) ||
      isFull && rows.all fun row => decide (row.1 < key)

/-- Every key and every range that the transaction read has what it saw. -/
def Txn.current (txn : Txn) (store : List (Key × Bytes)) : Bool :=
  txn.reads.all (fun (key, seen) => store.lookup key == seen) &&
    txn.lists.all fun (range, seen) => isPage store range seen

def writeOne (store : List (Key × Bytes)) (write : Key × Option Bytes) : List (Key × Bytes) :=
  let others := store.filter fun binding => binding.1 != write.1
  match write.2 with
  | some value => (write.1, value) :: others
  | none => others

def Txn.apply (txn : Txn) (store : List (Key × Bytes)) : List (Key × Bytes) :=
  txn.writes.foldl writeOne store

/-- The call takes effect, at a time that is right already. -/
def State.take (state : State) : Call → Option State
  | .get key seen => if state.store.lookup key == seen then some state else none
  | .getFailed _ => some state
  | .list range seen =>
    if range.limit < 2 ^ 64 ∧ isPage state.store range seen then some state else none
  | .listFailed range => if range.limit < 2 ^ 64 then some state else none
  | .committed txn =>
    if txn.current state.store then some { state with store := txn.apply state.store } else none
  | .failed _ => some state
  | .unknown txn =>
    if txn.writes.isEmpty then none else some { state with inDoubt := state.inDoubt ++ [txn] }
  | .view seen =>
    if seen.writes = [] ∧ (∀ list ∈ seen.lists, list.1.limit < 2 ^ 64) ∧ seen.current state.store then
      some state
    else none

/-- One step, or `none` if the model does not have it. -/
def State.next (state : State) : Step → Option State
  | .call call =>
    let time := max state.time call.start
    if call.finish.all (time ≤ ·) then { state with time }.take call.call else none
  | .settle position =>
    match state.inDoubt[position]? with
    | none => none
    | some txn =>
      if txn.current state.store then
        some { state with
          store := txn.apply state.store, inDoubt := state.inDoubt.eraseIdx position }
      else none

/-- Carries out the steps. It says which step the model does not have, if there is one. -/
def run (state : State) : List Step → Except Nat State
  | [] => .ok state
  | step :: steps =>
    match state.next step with
    | none => .error steps.length
    | some state => run state steps

/-- The steps explain their history, from a database that holds nothing. -/
def isExplanation (steps : List Step) : Bool :=
  match run {} steps with
  | .ok _ => true
  | .error _ => false

end Wandler.Replay
