/-
A database with snapshot isolation, as the lower layer of a model.

Under snapshot isolation a transaction reads the committed values of the moment at which it
started, its snapshot. Its commit is refused if another transaction has committed a write to one of
the keys it writes since then. So a transaction is two actions with others between them, and two
transactions that read the same keys and write different ones can both commit, although neither
would have decided so after the other (`Wandler/Examples/WriteSkew.lean`).

What is here does not depend on the application:

* `Snapshot.app`: the database as a model. Its actions are `begin` and `commit`, and its state has
  what every committed transaction wrote.
* `Snapshot.transact`: a transaction that is tried again when the database refuses, a limited
  number of times.
* `Atomic.app`: the same procedures over a database in which a transaction is one action.
* `Snapshot.produces_atomic`: every HTTP history of the first is one of the second, if every
  transaction that writes has read only keys that it writes (`Transaction.WritesWhatItReads`). A
  transaction that writes nothing may read anything: it happens when it starts. One that writes
  happens when it commits.

An application then shows that its transactions, each as one action, are the actions of its own
model (`Wandler/App/Layers.lean`, `Wandler/Examples/DocsSnapshot.lean`). No proof about the
application looks at two transactions at once.

Not in the model: a key cannot be removed, a commit that fails has not happened, and a transaction
sees its whole snapshot at once. That a database behaves as `Snapshot.Step` says is not proved here
for any database.
-/
module

public import Perennial.Std.GMap
public import Wandler.App.Layers

@[expose] public section

noncomputable section

namespace Wandler

open Perennial

variable {Key Value Outcome Choice : Type} [DecidableEq Key]

/-! ## Transactions -/

/-- What a transaction decides when it has read its snapshot. -/
inductive Decision (Key Value Outcome : Type) where
  /-- It writes nothing. It ends without a commit and returns `outcome`. -/
  | done (outcome : Outcome)
  /-- It asks the database to commit `writes`, and returns `outcome` if the database does. -/
  | write (writes : GMap Key Value) (outcome : Outcome)

/-- A transaction: what it decides, as a function of the snapshot that it reads. The code of a
transaction reads and writes key by key; this is what it computes in the end. -/
abbrev Transaction (Key Value Outcome : Type) : Type :=
  (snapshot : GMap Key Value) → Decision Key Value Outcome

/-- A transaction that decides to write has read only keys that it writes: its decision is the same
for every store with the same values of these keys. A transaction that writes nothing may read
anything.

Without this, snapshot isolation is not enough for a transaction to be one action
(`Wandler/Examples/WriteSkew.lean`). A transaction that reads a key and does not change it can
write the value back, which the database has to treat as a write. -/
def Transaction.WritesWhatItReads (body : Transaction Key Value Outcome) : Prop :=
  ∀ (snapshot current : GMap Key Value) (writes : GMap Key Value) (outcome : Outcome),
    body snapshot = .write writes outcome →
    (∀ key : Key, key ∈ writes → current !! key = snapshot !! key) →
    body current = .write writes outcome

/-- A way to show it: the transaction reads only `keys`, and writes all of them when it writes. -/
theorem Transaction.writesWhatItReads_of_keys {body : Transaction Key Value Outcome}
    (keys : List Key)
    (reads : ∀ snapshot current : GMap Key Value,
      (∀ key ∈ keys, current !! key = snapshot !! key) → body current = body snapshot)
    (writesAll : ∀ (snapshot writes : GMap Key Value) (outcome : Outcome),
      body snapshot = .write writes outcome → ∀ key ∈ keys, key ∈ writes) :
    body.WritesWhatItReads :=
  fun snapshot current writes outcome decided same =>
    (reads snapshot current fun key isRead =>
      same key (writesAll snapshot writes outcome decided key isRead)).trans decided

/-! ## The database -/

namespace Snapshot

/-- The state of the database. -/
structure State (Key Value : Type) where
  /-- The committed value of each key that has one. -/
  store : GMap Key Value
  /-- What each committed transaction wrote, oldest first. -/
  commits : List (GMap Key Value)

/-- What a procedure does: the two operations of the database on a transaction, and one that is
not of the database. -/
inductive Action (Key Value : Type) where
  /-- Start a transaction. -/
  | begin
  /-- Commit `writes`, for a transaction that started when `start` transactions had committed. -/
  | commit (start : Nat) (writes : GMap Key Value)
  /-- The server chooses a value by itself, for example at random. -/
  | choose

inductive Result (Key Value Choice : Type) where
  /-- The transaction starts: how many transactions have committed, and the snapshot. -/
  | snapshot (start : Nat) (store : GMap Key Value)
  | committed
  /-- The database refused, and nothing has changed. -/
  | failed
  | chosen (choice : Choice)

/-- Of the committed transactions, none after the first `start` wrote a key that `writes` writes.
For a transaction that got `start` from `begin`, these are the ones that committed since. -/
def NoConflict (state : State Key Value) (start : Nat) (writes : GMap Key Value) : Prop :=
  ∀ other ∈ state.commits.drop start, ∀ key : Key, key ∈ writes → key ∉ other

/-- What the operations do. A commit succeeds only without a conflict (the first committer wins).
The database may refuse to start a transaction and may refuse any commit, for whatever reason.

A commit names its transaction by `start`. That a procedure passes on what `begin` returned is for
the procedure to do, as `attempt` does. -/
inductive Step : (stateBefore : State Key Value) → (action : Action Key Value) →
    (result : Result Key Value Choice) → (stateAfter : State Key Value) → Prop
  | begin {state : State Key Value} :
      Step state .begin (.snapshot state.commits.length state.store) state
  | commit {state : State Key Value} {start : Nat} {writes : GMap Key Value} :
      NoConflict state start writes →
      Step state (.commit start writes) .committed
        { store := writes ∪ state.store, commits := state.commits ++ [writes] }
  | beginFails {state : State Key Value} : Step state .begin .failed state
  | commitFails {state : State Key Value} {start : Nat} {writes : GMap Key Value} :
      Step state (.commit start writes) .failed state
  | choose {state : State Key Value} (choice : Choice) : Step state .choose (.chosen choice) state

/-- A server whose state is a database with snapshot isolation that holds `initial` at the start. -/
abbrev app (initial : GMap Key Value)
    (procedure : Request → Procedure (Action Key Value) (Result Key Value Choice)) : App where
  State := State Key Value
  Action := Action Key Value
  Result := Result Key Value Choice
  initial := { store := initial, commits := [] }
  step := Step
  procedure := procedure

/-! ## Transactions with retries -/

/-- One try of a transaction: start, decide from the snapshot, and commit if there is something to
write. It goes on with `next (some outcome)` if the transaction ends, and with `otherwise` if the
database refuses. -/
def attempt (body : Transaction Key Value Outcome)
    (next : Option Outcome → Procedure (Action Key Value) (Result Key Value Choice))
    (otherwise : Procedure (Action Key Value) (Result Key Value Choice)) :
    Procedure (Action Key Value) (Result Key Value Choice) :=
  .perform .begin fun
    | .snapshot start snapshot =>
      match body snapshot with
      | .done outcome => next (some outcome)
      | .write writes outcome =>
        .perform (.commit start writes) fun
          | .committed => next (some outcome)
          | _ => otherwise
    | _ => otherwise

/-- A transaction, tried again while the database refuses, at most `retries` more times after the
first. Then it gives up and goes on with `next none`. Every try has a new snapshot. -/
def transact (body : Transaction Key Value Outcome)
    (next : Option Outcome → Procedure (Action Key Value) (Result Key Value Choice)) :
    (retries : Nat) → Procedure (Action Key Value) (Result Key Value Choice)
  | 0 => attempt body next (next none)
  | retries + 1 => attempt body next (transact body next retries)

end Snapshot

/-! ## The same, with a transaction as one action -/

namespace Atomic

inductive Action (Key Value Outcome : Type) where
  /-- Run a transaction. -/
  | transaction (body : Transaction Key Value Outcome)
  /-- The server chooses a value by itself, for example at random. -/
  | choose

inductive Result (Outcome Choice : Type) where
  | returned (outcome : Outcome)
  /-- The transaction did not happen. -/
  | failed
  | chosen (choice : Choice)

/-- A transaction decides from the store of the moment, and its writes are there at once. It may
fail, and then changes nothing. -/
inductive Step : (storeBefore : GMap Key Value) → (action : Action Key Value Outcome) →
    (result : Result Outcome Choice) → (storeAfter : GMap Key Value) → Prop
  | done {store : GMap Key Value} {body : Transaction Key Value Outcome} {outcome : Outcome} :
      body store = .done outcome →
      Step store (.transaction body) (.returned outcome) store
  | write {store writes : GMap Key Value} {body : Transaction Key Value Outcome}
      {outcome : Outcome} :
      body store = .write writes outcome →
      Step store (.transaction body) (.returned outcome) (writes ∪ store)
  | fails {store : GMap Key Value} {body : Transaction Key Value Outcome} :
      Step store (.transaction body) .failed store
  | choose {store : GMap Key Value} (choice : Choice) : Step store .choose (.chosen choice) store

/-- A server whose state is a database in which a transaction is one action. -/
abbrev app (initial : GMap Key Value)
    (procedure : Request → Procedure (Action Key Value Outcome) (Result Outcome Choice)) : App where
  State := GMap Key Value
  Action := Action Key Value Outcome
  Result := Result Outcome Choice
  initial := initial
  step := Step
  procedure := procedure

/-- The condition of `Snapshot.produces_atomic` on an action. -/
def Action.WritesWhatItReads : Action Key Value Outcome → Prop
  | .transaction body => body.WritesWhatItReads
  | .choose => True

end Atomic

/-! ## Transactions that are the actions of a model -/

/-- Run `body`, and go on with what it returns, or with `failed` if it did not happen. -/
def Atomic.run (body : Transaction Key Value Outcome) (failed : Outcome)
    (next : Outcome → Procedure (Atomic.Action Key Value Outcome) (Atomic.Result Outcome Choice)) :
    Procedure (Atomic.Action Key Value Outcome) (Atomic.Result Outcome Choice) :=
  .perform (.transaction body) fun
    | .returned outcome => next outcome
    | _ => next failed

/-- As one action, `body` is `action` of the model `upper`, whose state is `stateOf` of the store. -/
structure Transaction.Does (upper : App) (stateOf : GMap Key Value → upper.State)
    (body : Transaction Key Value upper.Result) (action : upper.Action) : Prop where
  done : ∀ (store : GMap Key Value) (outcome : upper.Result), body store = .done outcome →
    upper.step (stateOf store) action outcome (stateOf store)
  write : ∀ (store writes : GMap Key Value) (outcome : upper.Result),
    body store = .write writes outcome →
    upper.step (stateOf store) action outcome (stateOf (writes ∪ store))

section implements
variable {upper : App} {initial : GMap Key Value}
  {procedure : Request →
    Procedure (Atomic.Action Key Value upper.Result) (Atomic.Result upper.Result Choice)}
  {stateOf : GMap Key Value → upper.State}

/-- A transaction that is an action of the upper model implements it, if the upper model lets the
action have the result `failed` without a change. -/
theorem Atomic.run_implements {body : Transaction Key Value upper.Result} {action : upper.Action}
    {failed : upper.Result} (does : body.Does upper stateOf action)
    (mayFail : ∀ state : upper.State, upper.step state action failed state)
    {next : upper.Result →
      Procedure (Atomic.Action Key Value upper.Result) (Atomic.Result upper.Result Choice)}
    {upperNext : upper.Result → Procedure upper.Action upper.Result}
    (rest : ∀ result : upper.Result,
      Implements (Atomic.app initial procedure) upper stateOf (next result) (upperNext result)) :
    Implements (Atomic.app initial procedure) upper stateOf (Atomic.run body failed next)
      (.perform action upperNext) := by
  intro before result after step
  cases step with
  | done decided => exact .inr ⟨_, _, _, rfl, does.done _ _ decided, rest _⟩
  | write decided => exact .inr ⟨_, _, _, rfl, does.write _ _ _ decided, rest _⟩
  | fails => exact .inr ⟨_, _, failed, rfl, mayFail _, rest _⟩

/-- A choice of the server is no action of the upper model. -/
theorem Atomic.choose_implements
    {next : Atomic.Result upper.Result Choice →
      Procedure (Atomic.Action Key Value upper.Result) (Atomic.Result upper.Result Choice)}
    {upperProcedure : Procedure upper.Action upper.Result}
    (rest : ∀ choice : Choice,
      Implements (Atomic.app initial procedure) upper stateOf (next (.chosen choice))
        upperProcedure) :
    Implements (Atomic.app initial procedure) upper stateOf (.perform .choose next)
      upperProcedure := by
  intro before result after step
  cases step with
  | choose choice => exact .inl ⟨rfl, rest choice⟩

end implements

theorem Atomic.run_allActions {body : Transaction Key Value Outcome} {failed : Outcome}
    {next : Outcome → Procedure (Atomic.Action Key Value Outcome) (Atomic.Result Outcome Choice)}
    {allowed : Atomic.Action Key Value Outcome → Prop} (isAllowed : allowed (.transaction body))
    (rest : ∀ outcome : Outcome, (next outcome).AllActions allowed) :
    (Atomic.run body failed next).AllActions allowed :=
  ⟨isAllowed, fun result => by cases result <;> exact rest _⟩

/-- What a procedure with transactions does with a database with snapshot isolation: each
transaction is tried up to `retries + 1` times, and has failed if the database refused every time.
The cases after `choose` that are not `chosen` do not happen (`Snapshot.Step`). -/
def Snapshot.lower (retries : Nat) :
    Procedure (Atomic.Action Key Value Outcome) (Atomic.Result Outcome Choice) →
    Procedure (Snapshot.Action Key Value) (Snapshot.Result Key Value Choice)
  | .respond response => .respond response
  | .perform (.transaction body) next =>
    Snapshot.transact body
      (fun
        | some outcome => Snapshot.lower retries (next (.returned outcome))
        | none => Snapshot.lower retries (next .failed))
      retries
  | .perform .choose next =>
    .perform .choose fun
      | .chosen choice => Snapshot.lower retries (next (.chosen choice))
      | _ => Snapshot.lower retries (next .failed)

/-! ## Snapshot isolation is enough for transactions that write what they read -/

namespace Snapshot

/-- A snapshot taken when `start` transactions had committed still has the committed value of every
key that no transaction has written since. -/
def Agrees (state : State Key Value) (start : Nat) (snapshot : GMap Key Value) : Prop :=
  start ≤ state.commits.length ∧
  ∀ key : Key, (∀ other ∈ state.commits.drop start, key ∉ other) →
    state.store !! key = snapshot !! key

theorem agrees_begin (state : State Key Value) :
    Agrees state state.commits.length state.store :=
  ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem Agrees.step {before after : State Key Value} {start : Nat} {snapshot : GMap Key Value}
    {action : Action Key Value} {result : Result Key Value Choice}
    (agrees : Agrees before start snapshot) (step : Step before action result after) :
    Agrees after start snapshot := by
  cases step with
  | @commit _ writes _ =>
    refine ⟨by simp only [List.length_append]; exact Nat.le_add_right_of_le agrees.1,
      fun key untouched => ?_⟩
    simp only [List.drop_append_of_le_length agrees.1, List.mem_append, List.mem_singleton]
      at untouched
    have notWritten : writes !! key = none := by
      have := untouched writes (.inr rfl)
      cases looked : writes !! key with
      | none => rfl
      | some _ => exact absurd (show (writes !! key).isSome = true by rw [looked]; rfl) this
    rw [GMap.lookup_union, notWritten, Option.none_or]
    exact agrees.2 key fun other isLater => untouched other (.inl isLater)
  | _ => exact agrees

/-- The keys that a commit without a conflict writes have their values of the snapshot. -/
theorem Agrees.written {state : State Key Value} {start : Nat} {snapshot writes : GMap Key Value}
    (agrees : Agrees state start snapshot) (noConflict : NoConflict state start writes) (key : Key)
    (isWritten : key ∈ writes) : state.store !! key = snapshot !! key :=
  agrees.2 key fun other isLater => noConflict other isLater key isWritten

section related
variable (retries : Nat) (body : Transaction Key Value Outcome)
  (next : Atomic.Result Outcome Choice →
    Procedure (Atomic.Action Key Value Outcome) (Atomic.Result Outcome Choice))

/-- How the tries of a transaction go on, in `lower`. -/
def after : Option Outcome → Procedure (Action Key Value) (Result Key Value Choice)
  | some outcome => lower retries (next (.returned outcome))
  | none => lower retries (next .failed)

/-- What a refused try leaves to do: nothing of the transaction, or more tries. -/
def Refused (rest : Procedure (Action Key Value) (Result Key Value Choice)) : Prop :=
  rest = lower retries (next .failed) ∨
    ∃ remaining : Nat, rest = transact body (after retries next) remaining

omit body next in
theorem lower_respond (response : Response) :
    lower (Key := Key) (Value := Value) (Outcome := Outcome) (Choice := Choice) retries
      (.respond response) = .respond response := by
  rw [lower]

theorem lower_transaction :
    lower (Choice := Choice) retries (.perform (.transaction body) next) =
      transact body (after retries next) retries := by
  rw [lower]
  rfl

omit body next in
/-- What `Atomic.run` does with the database. -/
theorem lower_run (body : Transaction Key Value Outcome) (failed : Outcome)
    (next : Outcome →
      Procedure (Atomic.Action Key Value Outcome) (Atomic.Result Outcome Choice)) :
    lower retries (Atomic.run body failed next) =
      transact body
        (fun
          | some outcome => lower retries (next outcome)
          | none => lower retries (next failed))
        retries := by
  rw [Atomic.run, lower_transaction]
  rfl

theorem transact_attempt (remaining : Nat) :
    ∃ otherwise, Refused retries body next otherwise ∧
      transact body (after retries next) remaining =
        attempt body (after retries next) otherwise := by
  cases remaining with
  | zero => exact ⟨_, .inl rfl, rfl⟩
  | succ remaining => exact ⟨_, .inr ⟨remaining, rfl⟩, rfl⟩

/-- How what is left to do in the two models is related, while a transaction is tried. -/
inductive Shape (state : State Key Value)
    (rest : Procedure (Action Key Value) (Result Key Value Choice)) :
    Procedure (Atomic.Action Key Value Outcome) (Atomic.Result Outcome Choice) → Prop
  /-- No try is going on. -/
  | same {atomic : Procedure (Atomic.Action Key Value Outcome) (Atomic.Result Outcome Choice)} :
      rest = lower retries atomic → Shape state rest atomic
  /-- Some tries were refused. -/
  | trying {body : Transaction Key Value Outcome}
      {next : Atomic.Result Outcome Choice →
        Procedure (Atomic.Action Key Value Outcome) (Atomic.Result Outcome Choice)}
      (remaining : Nat) :
      rest = transact body (after retries next) remaining →
      Shape state rest (.perform (.transaction body) next)
  /-- A try has its snapshot and has decided to write. -/
  | committing {body : Transaction Key Value Outcome}
      {next : Atomic.Result Outcome Choice →
        Procedure (Atomic.Action Key Value Outcome) (Atomic.Result Outcome Choice)}
      {start : Nat} {snapshot writes : GMap Key Value} {outcome : Outcome}
      {afterCommit : Result Key Value Choice →
        Procedure (Action Key Value) (Result Key Value Choice)} :
      rest = .perform (.commit start writes) afterCommit →
      body snapshot = .write writes outcome →
      Agrees state start snapshot →
      afterCommit .committed = lower retries (next (.returned outcome)) →
      Refused retries body next (afterCommit .failed) →
      Shape state rest (.perform (.transaction body) next)

end related

/-- The simulation behind `produces_atomic`. A transaction that writes nothing is the action of the
upper model when it starts, and one that writes when it commits. -/
def simulation (initial : GMap Key Value) (retries : Nat)
    (procedure : Request →
      Procedure (Atomic.Action Key Value Outcome) (Atomic.Result Outcome Choice))
    (kinds : ∀ request : Request,
      (procedure request).AllActions Atomic.Action.WritesWhatItReads) :
    Simulation (app (Choice := Choice) initial fun request => lower retries (procedure request))
      (Atomic.app initial procedure) where
  stateOf state := state.store
  related state rest atomic :=
    atomic.AllActions Atomic.Action.WritesWhatItReads ∧ Shape retries state rest atomic
  initial := rfl
  arrives _ request := ⟨kinds request, .same rfl⟩
  responds _ response atomic related := by
    obtain ⟨-, shape⟩ := related
    cases shape with
    | same eq =>
      cases atomic with
      | respond _ => rw [lower] at eq; cases eq; rfl
      | perform action next =>
        cases action with
        | choose => rw [lower] at eq; cases eq
        | transaction body =>
          obtain ⟨_, -, tried⟩ := transact_attempt retries body next retries
          rw [lower_transaction, tried] at eq
          cases eq
    | @trying body next remaining eq =>
      obtain ⟨_, -, tried⟩ := transact_attempt retries body next remaining
      rw [tried] at eq
      cases eq
    | committing eq => cases eq
  stable before _ _ after _ _ step related := by
    obtain ⟨kinds, shape⟩ := related
    refine ⟨kinds, ?_⟩
    cases shape with
    | same eq => exact .same eq
    | trying remaining eq => exact .trying remaining eq
    | committing eq decided agrees committed refused =>
      exact .committing eq decided (agrees.step step) committed refused
  acts before action lowerNext atomic result after related step := by
    obtain ⟨kinds, shape⟩ := related
    -- what a refused try leaves is related to the transaction, or the transaction has failed
    have refuse {body : Transaction Key Value Outcome}
        {next : Atomic.Result Outcome Choice →
          Procedure (Atomic.Action Key Value Outcome) (Atomic.Result Outcome Choice)}
        {rest : Procedure (Action Key Value) (Result Key Value Choice)}
        (kinds : (Procedure.perform (.transaction body) next).AllActions
          Atomic.Action.WritesWhatItReads)
        (refused : Refused retries body next rest) (state : State Key Value) :
        (state.store = state.store ∧
          ((Procedure.perform (.transaction body) next).AllActions
            Atomic.Action.WritesWhatItReads ∧
            Shape retries state rest (.perform (.transaction body) next))) ∨
        ∃ (upperAction : Atomic.Action Key Value Outcome)
          (upperNext : Atomic.Result Outcome Choice →
            Procedure (Atomic.Action Key Value Outcome) (Atomic.Result Outcome Choice))
          (upperResult : Atomic.Result Outcome Choice),
          Procedure.perform (.transaction body) next = .perform upperAction upperNext ∧
          Atomic.Step state.store upperAction upperResult state.store ∧
          ((upperNext upperResult).AllActions Atomic.Action.WritesWhatItReads ∧
            Shape retries state rest (upperNext upperResult)) := by
      rcases refused with gaveUp | ⟨remaining, again⟩
      · exact .inr ⟨_, _, .failed, rfl, .fails, kinds.2 _, .same gaveUp⟩
      · exact .inl ⟨rfl, kinds, .trying remaining again⟩
    -- a try, from its first action
    have tryIt {body : Transaction Key Value Outcome}
        {next : Atomic.Result Outcome Choice →
          Procedure (Atomic.Action Key Value Outcome) (Atomic.Result Outcome Choice)}
        (kinds : (Procedure.perform (.transaction body) next).AllActions
          Atomic.Action.WritesWhatItReads)
        (remaining : Nat)
        (eq : Procedure.perform action lowerNext =
          transact body (Snapshot.after retries next) remaining) :
        (after.store = before.store ∧
          ((Procedure.perform (.transaction body) next).AllActions
            Atomic.Action.WritesWhatItReads ∧
            Shape retries after (lowerNext result) (.perform (.transaction body) next))) ∨
        ∃ (upperAction : Atomic.Action Key Value Outcome)
          (upperNext : Atomic.Result Outcome Choice →
            Procedure (Atomic.Action Key Value Outcome) (Atomic.Result Outcome Choice))
          (upperResult : Atomic.Result Outcome Choice),
          Procedure.perform (.transaction body) next = .perform upperAction upperNext ∧
          Atomic.Step before.store upperAction upperResult after.store ∧
          ((upperNext upperResult).AllActions Atomic.Action.WritesWhatItReads ∧
            Shape retries after (lowerNext result) (upperNext upperResult)) := by
      obtain ⟨otherwise, refused, tried⟩ := transact_attempt retries body next remaining
      rw [tried] at eq
      cases eq
      cases step with
      | beginFails => exact refuse kinds refused _
      | begin =>
        cases decided : body before.store with
        | done outcome =>
          refine .inr ⟨_, _, .returned outcome, rfl, .done decided, kinds.2 _, .same ?_⟩
          simp only [decided]
          rfl
        | write writes outcome =>
          refine .inl ⟨rfl, kinds, ?_⟩
          simp only [decided]
          exact .committing rfl decided (agrees_begin before) rfl refused
    cases shape with
    | same eq =>
      cases atomic with
      | respond _ => rw [lower] at eq; cases eq
      | perform atomicAction next =>
        cases atomicAction with
        | choose =>
          rw [lower] at eq
          cases eq
          cases step with
          | choose choice =>
            exact .inr ⟨_, _, .chosen choice, rfl, .choose choice, kinds.2 _, .same rfl⟩
        | transaction body => exact tryIt kinds retries (eq.trans (lower_transaction ..))
    | trying remaining eq => exact tryIt kinds remaining eq
    | @committing body next start snapshot writes outcome afterCommit eq decided agrees
        committed refused =>
      cases eq
      cases step with
      | commitFails => exact refuse kinds refused _
      | commit noConflict =>
        refine .inr ⟨_, _, .returned outcome, rfl, .write ?_, kinds.2 _, .same committed⟩
        exact kinds.1 snapshot before.store writes outcome decided
          (agrees.written noConflict)

/-- Under snapshot isolation, transactions that write what they read are as good as single actions:
every HTTP history of a server that tries each transaction up to `retries + 1` times is a history
of the same server over a database in which a transaction is one action, which may fail. -/
theorem produces_atomic (initial : GMap Key Value) (retries : Nat)
    (procedure : Request →
      Procedure (Atomic.Action Key Value Outcome) (Atomic.Result Outcome Choice))
    (kinds : ∀ request : Request,
      (procedure request).AllActions Atomic.Action.WritesWhatItReads)
    {history : List Event}
    (produced : (app (Choice := Choice) initial fun request =>
      lower retries (procedure request)).Produces history) :
    (Atomic.app initial procedure).Produces history :=
  (simulation initial retries procedure kinds).produces produced

end Snapshot

end Wandler
