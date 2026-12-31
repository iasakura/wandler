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

Two things can go wrong besides a refusal, and both are in the model.

* A commit may end without the database saying whether it committed (`unknown`): then it has
  committed, or nothing has changed. The procedure cannot know which, so it stops working on the
  request (`stop`).
* A read may fail after the transaction has started. The code learns of it when it commits, so
  every try ends with a commit, also one that writes nothing. A try that writes nothing still
  happens when it starts, but only if its commit is going to succeed; the proof looks ahead for
  that (`coming` in `Simulation`).

Not in the model: a key cannot be removed (a value can say that there is none), and a transaction
sees its whole snapshot at once. `Wandler/SnapKv/Impl.lean` is the model of a package whose `Begin`
and `Commit` are the steps of `Snapshot.Step`.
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
  /-- It writes nothing, and returns `outcome` if the database has answered all its reads. -/
  | done (outcome : Outcome)
  /-- It asks the database to commit `writes`, and returns `outcome` if the database does. -/
  | write (writes : GMap Key Value) (outcome : Outcome)

/-- What the decision returns, if the database commits it. -/
def Decision.outcome : Decision Key Value Outcome → Outcome
  | .done outcome => outcome
  | .write _ outcome => outcome

/-- What the decision asks the database to write. -/
def Decision.writes : Decision Key Value Outcome → GMap Key Value
  | .done _ => ∅
  | .write writes _ => writes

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

/-- The state after a commit of `writes`. -/
def State.commit (state : State Key Value) (writes : GMap Key Value) : State Key Value :=
  { store := writes ∪ state.store, commits := state.commits ++ [writes] }

/-- What a procedure does: the two operations of the database on a transaction, and two that are
not of the database. -/
inductive Action (Key Value : Type) where
  /-- Start a transaction. -/
  | begin
  /-- Commit `writes`, for a transaction that started when `start` transactions had committed. -/
  | commit (start : Nat) (writes : GMap Key Value)
  /-- The server chooses a value by itself, for example at random. -/
  | choose
  /-- Stop working on the request. No step is this action, so a procedure that gets here goes no
  further and its request gets no response. -/
  | stop

inductive Result (Key Value Choice : Type) where
  /-- The transaction starts: how many transactions have committed, and the snapshot. -/
  | snapshot (start : Nat) (store : GMap Key Value)
  | committed
  /-- The database refused, and nothing has changed. -/
  | failed
  /-- The database did not say whether it committed. -/
  | unknown
  | chosen (choice : Choice)

/-- Of the committed transactions, none after the first `start` wrote a key that `writes` writes.
For a transaction that got `start` from `begin`, these are the ones that committed since. -/
def NoConflict (state : State Key Value) (start : Nat) (writes : GMap Key Value) : Prop :=
  ∀ other ∈ state.commits.drop start, ∀ key : Key, key ∈ writes → key ∉ other

/-- What the operations do. A commit succeeds only without a conflict (the first committer wins).
The database may refuse to start a transaction and may refuse any commit, for whatever reason. It
may also end a commit without saying whether it committed: then it has committed, without a
conflict, or nothing has changed.

A commit names its transaction by `start`. That a procedure passes on what `begin` returned is for
the procedure to do, as `attempt` does. -/
inductive Step : (stateBefore : State Key Value) → (action : Action Key Value) →
    (result : Result Key Value Choice) → (stateAfter : State Key Value) → Prop
  | begin {state : State Key Value} :
      Step state .begin (.snapshot state.commits.length state.store) state
  | commit {state : State Key Value} {start : Nat} {writes : GMap Key Value} :
      NoConflict state start writes →
      Step state (.commit start writes) .committed (state.commit writes)
  | beginFails {state : State Key Value} : Step state .begin .failed state
  | commitFails {state : State Key Value} {start : Nat} {writes : GMap Key Value} :
      Step state (.commit start writes) .failed state
  | unknownCommitted {state : State Key Value} {start : Nat} {writes : GMap Key Value} :
      NoConflict state start writes →
      Step state (.commit start writes) .unknown (state.commit writes)
  | unknownFailed {state : State Key Value} {start : Nat} {writes : GMap Key Value} :
      Step state (.commit start writes) .unknown state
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

/-- What a try does when `begin` has returned `result`: it decides from the snapshot and commits
what there is to write, which may be nothing. It goes on with `next (some outcome)` if the commit
succeeds, with `otherwise` if the database refuses, also to begin, and with `unknown` if the
database does not say whether it committed something. When nothing was to be written that is as
good as a refusal. -/
def attemptAfter (body : Transaction Key Value Outcome)
    (next : Option Outcome → Procedure (Action Key Value) (Result Key Value Choice))
    (unknown otherwise : Procedure (Action Key Value) (Result Key Value Choice)) :
    Result Key Value Choice → Procedure (Action Key Value) (Result Key Value Choice)
  | .snapshot start snapshot =>
    match body snapshot with
    | .done outcome =>
      .perform (.commit start ∅) fun
        | .committed => next (some outcome)
        | _ => otherwise
    | .write writes outcome =>
      .perform (.commit start writes) fun
        | .committed => next (some outcome)
        | .unknown => unknown
        | _ => otherwise
  | _ => otherwise

/-- One try of a transaction: start, and go on as `attemptAfter` says. -/
def attempt (body : Transaction Key Value Outcome)
    (next : Option Outcome → Procedure (Action Key Value) (Result Key Value Choice))
    (unknown otherwise : Procedure (Action Key Value) (Result Key Value Choice)) :
    Procedure (Action Key Value) (Result Key Value Choice) :=
  .perform .begin (attemptAfter body next unknown otherwise)

/-- A transaction, tried again while the database refuses, at most `retries` more times after the
first. Then it gives up and goes on with `next none`. Every try has a new snapshot. -/
def transact (body : Transaction Key Value Outcome)
    (next : Option Outcome → Procedure (Action Key Value) (Result Key Value Choice))
    (unknown : Procedure (Action Key Value) (Result Key Value Choice)) :
    (retries : Nat) → Procedure (Action Key Value) (Result Key Value Choice)
  | 0 => attempt body next unknown (next none)
  | retries + 1 => attempt body next unknown (transact body next unknown retries)

/-- What follows a try that the database refused, when `left` more tries are allowed: the other
tries, or giving up. -/
def retry (body : Transaction Key Value Outcome)
    (next : Option Outcome → Procedure (Action Key Value) (Result Key Value Choice))
    (unknown : Procedure (Action Key Value) (Result Key Value Choice)) :
    (left : Nat) → Procedure (Action Key Value) (Result Key Value Choice)
  | 0 => next none
  | left + 1 => transact body next unknown left

theorem transact_eq (body : Transaction Key Value Outcome)
    (next : Option Outcome → Procedure (Action Key Value) (Result Key Value Choice))
    (unknown : Procedure (Action Key Value) (Result Key Value Choice)) (left : Nat) :
    transact body next unknown left =
      .perform .begin (attemptAfter body next unknown (retry body next unknown left)) := by
  cases left <;> rfl

end Snapshot

/-! ## The same, with a transaction as one action -/

namespace Atomic

inductive Action (Key Value Outcome : Type) where
  /-- Run a transaction. -/
  | transaction (body : Transaction Key Value Outcome)
  /-- The server chooses a value by itself, for example at random. -/
  | choose
  /-- Stop working on the request. No step is this action. -/
  | stop

inductive Result (Outcome Choice : Type) where
  | returned (outcome : Outcome)
  /-- The transaction did not happen. -/
  | failed
  /-- The database did not say whether the transaction happened. -/
  | unknown
  | chosen (choice : Choice)

/-- A transaction decides from the store of the moment, and its writes are there at once. It may
fail, and then changes nothing. The database may also not say whether the transaction happened:
then it has happened and has written, or nothing has changed. -/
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
  | unknownWritten {store writes : GMap Key Value} {body : Transaction Key Value Outcome}
      {outcome : Outcome} :
      body store = .write writes outcome →
      Step store (.transaction body) .unknown (writes ∪ store)
  | unknownFailed {store : GMap Key Value} {body : Transaction Key Value Outcome} :
      Step store (.transaction body) .unknown store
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
  | .stop => True

end Atomic

/-! ## Transactions that are the actions of a model -/

/-- Run `body`, and go on with what it returns, or with `failed` if it did not happen. If the
database does not say whether it happened, stop: the procedure does not know what to go on with.
What follows `stop` is never done. -/
def Atomic.run (body : Transaction Key Value Outcome) (failed : Outcome)
    (next : Outcome → Procedure (Atomic.Action Key Value Outcome) (Atomic.Result Outcome Choice)) :
    Procedure (Atomic.Action Key Value Outcome) (Atomic.Result Outcome Choice) :=
  .perform (.transaction body) fun
    | .returned outcome => next outcome
    | .unknown => .perform .stop fun _ => next failed
    | _ => next failed

/-- As one action, `body` is `action` of the model `upper`, when `states store state` says that
the database with `store` stands for the upper model in `state`. -/
structure Transaction.Does (upper : App) (states : GMap Key Value → upper.State → Prop)
    (body : Transaction Key Value upper.Result) (action : upper.Action) : Prop where
  done : ∀ (store : GMap Key Value) (state : upper.State) (outcome : upper.Result),
    states store state → body store = .done outcome → upper.step state action outcome state
  write : ∀ (store writes : GMap Key Value) (state : upper.State) (outcome : upper.Result),
    states store state → body store = .write writes outcome →
    ∃ stateAfter : upper.State,
      upper.step state action outcome stateAfter ∧ states (writes ∪ store) stateAfter

/-- The same, when the state of the upper model is a function of the store. -/
theorem Transaction.does_of_stateOf {upper : App} {stateOf : GMap Key Value → upper.State}
    {body : Transaction Key Value upper.Result} {action : upper.Action}
    (done : ∀ (store : GMap Key Value) (outcome : upper.Result), body store = .done outcome →
      upper.step (stateOf store) action outcome (stateOf store))
    (write : ∀ (store writes : GMap Key Value) (outcome : upper.Result),
      body store = .write writes outcome →
      upper.step (stateOf store) action outcome (stateOf (writes ∪ store))) :
    body.Does upper (fun store state => state = stateOf store) action where
  done store _ outcome stands decided := stands ▸ done store outcome decided
  write store writes _ outcome stands decided :=
    ⟨_, stands ▸ write store writes outcome decided, rfl⟩

section implements
variable {upper : App} {initial : GMap Key Value}
  {procedure : Request →
    Procedure (Atomic.Action Key Value upper.Result) (Atomic.Result upper.Result Choice)}
  {states : GMap Key Value → upper.State → Prop}

/-- A procedure that has stopped implements anything. -/
theorem Atomic.stop_implements
    {next : Atomic.Result upper.Result Choice →
      Procedure (Atomic.Action Key Value upper.Result) (Atomic.Result upper.Result Choice)}
    {upperProcedure : Procedure upper.Action upper.Result} :
    Implements (Atomic.app initial procedure) upper states (.perform .stop next)
      upperProcedure := by
  intro before result after upperBefore step
  cases step

/-- A transaction that is an action of the upper model implements it, if the upper model lets the
action have the result `failed` without a change. When the database does not say whether the
transaction happened, the procedure stops, and the upper model has taken the action or not. -/
theorem Atomic.run_implements {body : Transaction Key Value upper.Result} {action : upper.Action}
    {failed : upper.Result} (does : body.Does upper states action)
    (mayFail : ∀ state : upper.State, upper.step state action failed state)
    {next : upper.Result →
      Procedure (Atomic.Action Key Value upper.Result) (Atomic.Result upper.Result Choice)}
    {upperNext : upper.Result → Procedure upper.Action upper.Result}
    (rest : ∀ result : upper.Result,
      Implements (Atomic.app initial procedure) upper states (next result) (upperNext result)) :
    Implements (Atomic.app initial procedure) upper states (Atomic.run body failed next)
      (.perform action upperNext) := by
  intro before result after upperBefore step stands
  cases step with
  | done decided => exact .inr ⟨_, _, _, _, rfl, does.done _ _ _ stands decided, stands, rest _⟩
  | write decided =>
    obtain ⟨upperAfter, upperStep, standsAfter⟩ := does.write _ _ _ _ stands decided
    exact .inr ⟨_, _, _, _, rfl, upperStep, standsAfter, rest _⟩
  | fails => exact .inr ⟨_, _, failed, _, rfl, mayFail _, stands, rest _⟩
  | unknownWritten decided =>
    obtain ⟨upperAfter, upperStep, standsAfter⟩ := does.write _ _ _ _ stands decided
    exact .inr ⟨_, _, _, _, rfl, upperStep, standsAfter, Atomic.stop_implements⟩
  | unknownFailed => exact .inl ⟨stands, Atomic.stop_implements⟩

/-- A choice of the server is no action of the upper model. -/
theorem Atomic.choose_implements
    {next : Atomic.Result upper.Result Choice →
      Procedure (Atomic.Action Key Value upper.Result) (Atomic.Result upper.Result Choice)}
    {upperProcedure : Procedure upper.Action upper.Result}
    (rest : ∀ choice : Choice,
      Implements (Atomic.app initial procedure) upper states (next (.chosen choice))
        upperProcedure) :
    Implements (Atomic.app initial procedure) upper states (.perform .choose next)
      upperProcedure := by
  intro before result after upperBefore step stands
  cases step with
  | choose choice => exact .inl ⟨stands, rest choice⟩

end implements

theorem Atomic.run_allActions {body : Transaction Key Value Outcome} {failed : Outcome}
    {next : Outcome → Procedure (Atomic.Action Key Value Outcome) (Atomic.Result Outcome Choice)}
    {allowed : Atomic.Action Key Value Outcome → Prop} (isAllowed : allowed (.transaction body))
    (mayStop : allowed .stop)
    (rest : ∀ outcome : Outcome, (next outcome).AllActions allowed) :
    (Atomic.run body failed next).AllActions allowed :=
  ⟨isAllowed, fun result => by
    cases result with
    | unknown => exact ⟨mayStop, fun _ => rest _⟩
    | _ => exact rest _⟩

/-- What a procedure with transactions does with a database with snapshot isolation: each
transaction is tried up to `retries + 1` times, and has failed if the database refused every time.
The cases after `choose` that are not `chosen` do not happen (`Snapshot.Step`), and neither does
what follows `stop`. -/
def Snapshot.lower (retries : Nat) :
    Procedure (Atomic.Action Key Value Outcome) (Atomic.Result Outcome Choice) →
    Procedure (Snapshot.Action Key Value) (Snapshot.Result Key Value Choice)
  | .respond response => .respond response
  | .perform (.transaction body) next =>
    Snapshot.transact body
      (fun
        | some outcome => Snapshot.lower retries (next (.returned outcome))
        | none => Snapshot.lower retries (next .failed))
      (Snapshot.lower retries (next .unknown))
      retries
  | .perform .choose next =>
    .perform .choose fun
      | .chosen choice => Snapshot.lower retries (next (.chosen choice))
      | _ => Snapshot.lower retries (next .failed)
  | .perform .stop next => .perform .stop fun _ => Snapshot.lower retries (next .failed)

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

theorem Agrees.commit {state : State Key Value} {start : Nat} {snapshot : GMap Key Value}
    (agrees : Agrees state start snapshot) (writes : GMap Key Value) :
    Agrees (state.commit writes) start snapshot := by
  refine ⟨by simp only [State.commit, List.length_append]; exact Nat.le_add_right_of_le agrees.1,
    fun key untouched => ?_⟩
  simp only [State.commit, List.drop_append_of_le_length agrees.1, List.mem_append,
    List.mem_singleton] at untouched
  have notWritten : writes !! key = none := by
    have := untouched writes (.inr rfl)
    cases looked : writes !! key with
    | none => rfl
    | some _ => exact absurd (show (writes !! key).isSome = true by rw [looked]; rfl) this
  simp only [State.commit]
  rw [GMap.lookup_union, notWritten, Option.none_or]
  exact agrees.2 key fun other isLater => untouched other (.inl isLater)

theorem Agrees.step {before after : State Key Value} {start : Nat} {snapshot : GMap Key Value}
    {action : Action Key Value} {result : Result Key Value Choice}
    (agrees : Agrees before start snapshot) (step : Step before action result after) :
    Agrees after start snapshot := by
  cases step with
  | commit => exact agrees.commit _
  | unknownCommitted => exact agrees.commit _
  | _ => exact agrees

/-- The keys that a commit without a conflict writes have their values of the snapshot. -/
theorem Agrees.written {state : State Key Value} {start : Nat} {snapshot writes : GMap Key Value}
    (agrees : Agrees state start snapshot) (noConflict : NoConflict state start writes) (key : Key)
    (isWritten : key ∈ writes) : state.store !! key = snapshot !! key :=
  agrees.2 key fun other isLater => noConflict other isLater key isWritten

/-- A commit of nothing leaves the store as it is. -/
theorem State.commit_empty (state : State Key Value) : (state.commit ∅).store = state.store :=
  GMap.mapEmpty_union _

section related
variable (retries : Nat) (body : Transaction Key Value Outcome)
  (next : Atomic.Result Outcome Choice →
    Procedure (Atomic.Action Key Value Outcome) (Atomic.Result Outcome Choice))

/-- How the tries of a transaction go on, in `lower`. -/
def after : Option Outcome → Procedure (Action Key Value) (Result Key Value Choice)
  | some outcome => lower retries (next (.returned outcome))
  | none => lower retries (next .failed)

/-- The tries of a transaction that are left, in `lower`. -/
def tries (remaining : Nat) : Procedure (Action Key Value) (Result Key Value Choice) :=
  transact body (after retries next) (lower retries (next .unknown)) remaining

/-- What a refused try leaves to do: nothing of the transaction, or more tries. -/
def Refused (rest : Procedure (Action Key Value) (Result Key Value Choice)) : Prop :=
  rest = lower retries (next .failed) ∨ ∃ remaining : Nat, rest = tries retries body next remaining

omit body next in
theorem lower_respond (response : Response) :
    lower (Key := Key) (Value := Value) (Outcome := Outcome) (Choice := Choice) retries
      (.respond response) = .respond response := by
  rw [lower]

omit body next in
theorem lower_stop (next : Atomic.Result Outcome Choice →
    Procedure (Atomic.Action Key Value Outcome) (Atomic.Result Outcome Choice)) :
    lower retries (.perform .stop next) = .perform .stop fun _ => lower retries (next .failed) := by
  rw [lower]

theorem lower_transaction :
    lower (Choice := Choice) retries (.perform (.transaction body) next) =
      tries retries body next retries := by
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
        (.perform .stop fun _ => lower retries (next failed))
        retries := by
  rw [Atomic.run, lower_transaction, tries, lower_stop]
  rfl

theorem tries_attempt (remaining : Nat) :
    ∃ otherwise, Refused retries body next otherwise ∧
      tries retries body next remaining =
        attempt body (after retries next) (lower retries (next .unknown)) otherwise := by
  cases remaining with
  | zero => exact ⟨_, .inl rfl, rfl⟩
  | succ remaining => exact ⟨_, .inr ⟨remaining, rfl⟩, rfl⟩

/-- How what is left to do in the two models is related, while a transaction is tried. `coming` is
the result of the next action of the request (`Simulation`). -/
inductive Shape (coming : Option (Result Key Value Choice)) (state : State Key Value)
    (rest : Procedure (Action Key Value) (Result Key Value Choice)) :
    Procedure (Atomic.Action Key Value Outcome) (Atomic.Result Outcome Choice) → Prop
  /-- No try is going on. -/
  | same {atomic : Procedure (Atomic.Action Key Value Outcome) (Atomic.Result Outcome Choice)} :
      rest = lower retries atomic → Shape coming state rest atomic
  /-- Some tries were refused. -/
  | trying {body : Transaction Key Value Outcome}
      {next : Atomic.Result Outcome Choice →
        Procedure (Atomic.Action Key Value Outcome) (Atomic.Result Outcome Choice)}
      (remaining : Nat) :
      rest = tries retries body next remaining →
      Shape coming state rest (.perform (.transaction body) next)
  /-- A try has its snapshot and has decided to write. The transaction has not happened yet. -/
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
      afterCommit .unknown = lower retries (next .unknown) →
      Refused retries body next (afterCommit .failed) →
      Shape coming state rest (.perform (.transaction body) next)
  /-- A try has its snapshot and has decided to write nothing, and its commit is going to succeed.
  The transaction has happened, when the try started. -/
  | ending {atomic : Procedure (Atomic.Action Key Value Outcome) (Atomic.Result Outcome Choice)}
      {start : Nat}
      {afterCommit : Result Key Value Choice →
        Procedure (Action Key Value) (Result Key Value Choice)} :
      coming = some .committed →
      rest = .perform (.commit start ∅) afterCommit →
      afterCommit .committed = lower retries atomic →
      Shape coming state rest atomic
  /-- A try has its snapshot and has decided to write nothing, and its commit is not going to
  succeed. The transaction has not happened. -/
  | failing {body : Transaction Key Value Outcome}
      {next : Atomic.Result Outcome Choice →
        Procedure (Atomic.Action Key Value Outcome) (Atomic.Result Outcome Choice)}
      {start : Nat}
      {afterCommit : Result Key Value Choice →
        Procedure (Action Key Value) (Result Key Value Choice)} :
      coming ≠ some .committed →
      rest = .perform (.commit start ∅) afterCommit →
      (∀ result : Result Key Value Choice, result ≠ .committed →
        Refused retries body next (afterCommit result)) →
      Shape coming state rest (.perform (.transaction body) next)

end related

/-- The simulation behind `produces_atomic`. A transaction that writes is the action of the upper
model when it commits. One that writes nothing is the action of the upper model when it starts, if
its commit is going to succeed. -/
def simulation (initial : GMap Key Value) (retries : Nat)
    (procedure : Request →
      Procedure (Atomic.Action Key Value Outcome) (Atomic.Result Outcome Choice))
    (kinds : ∀ request : Request,
      (procedure request).AllActions Atomic.Action.WritesWhatItReads) :
    Simulation (app (Choice := Choice) initial fun request => lower retries (procedure request))
      (Atomic.app initial procedure) where
  states state store := store = state.store
  related coming state rest atomic :=
    atomic.AllActions Atomic.Action.WritesWhatItReads ∧ Shape retries coming state rest atomic
  initial := rfl
  arrives _ _ request := ⟨kinds request, .same rfl⟩
  responds _ _ response atomic related := by
    obtain ⟨-, shape⟩ := related
    cases shape with
    | same eq =>
      cases atomic with
      | respond _ => rw [lower] at eq; cases eq; rfl
      | perform action next =>
        cases action with
        | choose => rw [lower] at eq; cases eq
        | stop => rw [lower] at eq; cases eq
        | transaction body =>
          obtain ⟨_, -, tried⟩ := tries_attempt retries body next retries
          rw [lower_transaction, tried] at eq
          cases eq
    | @trying body next remaining eq =>
      obtain ⟨_, -, tried⟩ := tries_attempt retries body next remaining
      rw [tried] at eq
      cases eq
    | committing eq => cases eq
    | ending _ eq => cases eq
    | failing _ eq => cases eq
  stable _ before _ _ after _ _ step related := by
    obtain ⟨kinds, shape⟩ := related
    refine ⟨kinds, ?_⟩
    cases shape with
    | same eq => exact .same eq
    | trying remaining eq => exact .trying remaining eq
    | committing eq decided agrees committed unknown refused =>
      exact .committing eq decided (agrees.step step) committed unknown refused
    | ending going eq committed => exact .ending going eq committed
    | failing going eq refused => exact .failing going eq refused
  acts before action lowerNext atomic result after coming upperBefore related step stands := by
    obtain ⟨kinds, shape⟩ := related
    subst stands
    -- below, the store of the upper model is written as that of the lower one
    suffices goal : (after.store = before.store ∧
          (atomic.AllActions Atomic.Action.WritesWhatItReads ∧
            Shape retries coming after (lowerNext result) atomic)) ∨
        ∃ (upperAction : Atomic.Action Key Value Outcome)
          (upperNext : Atomic.Result Outcome Choice →
            Procedure (Atomic.Action Key Value Outcome) (Atomic.Result Outcome Choice))
          (upperResult : Atomic.Result Outcome Choice),
          atomic = .perform upperAction upperNext ∧
          Atomic.Step before.store upperAction upperResult after.store ∧
          ((upperNext upperResult).AllActions Atomic.Action.WritesWhatItReads ∧
            Shape retries coming after (lowerNext result) (upperNext upperResult)) by
      rcases goal with ⟨same, related⟩ | ⟨upperAction, upperNext, upperResult, eq, moves, related⟩
      · exact .inl ⟨same.symm, related⟩
      · exact .inr ⟨upperAction, upperNext, upperResult, _, eq, moves, rfl, related⟩
    -- what a refused try leaves is related to the transaction, or the transaction has failed
    have refuse {body : Transaction Key Value Outcome}
        {next : Atomic.Result Outcome Choice →
          Procedure (Atomic.Action Key Value Outcome) (Atomic.Result Outcome Choice)}
        {rest : Procedure (Action Key Value) (Result Key Value Choice)}
        (kinds : (Procedure.perform (.transaction body) next).AllActions
          Atomic.Action.WritesWhatItReads)
        (refused : Refused retries body next rest) (unchanged : after.store = before.store) :
        (after.store = before.store ∧
          ((Procedure.perform (.transaction body) next).AllActions
            Atomic.Action.WritesWhatItReads ∧
            Shape retries coming after rest (.perform (.transaction body) next))) ∨
        ∃ (upperAction : Atomic.Action Key Value Outcome)
          (upperNext : Atomic.Result Outcome Choice →
            Procedure (Atomic.Action Key Value Outcome) (Atomic.Result Outcome Choice))
          (upperResult : Atomic.Result Outcome Choice),
          Procedure.perform (.transaction body) next = .perform upperAction upperNext ∧
          Atomic.Step before.store upperAction upperResult after.store ∧
          ((upperNext upperResult).AllActions Atomic.Action.WritesWhatItReads ∧
            Shape retries coming after rest (upperNext upperResult)) := by
      rcases refused with gaveUp | ⟨remaining, again⟩
      · exact .inr ⟨_, _, .failed, rfl, unchanged ▸ .fails, kinds.2 _, .same gaveUp⟩
      · exact .inl ⟨unchanged, kinds, .trying remaining again⟩
    -- a try, from its first action
    have tryIt {body : Transaction Key Value Outcome}
        {next : Atomic.Result Outcome Choice →
          Procedure (Atomic.Action Key Value Outcome) (Atomic.Result Outcome Choice)}
        (kinds : (Procedure.perform (.transaction body) next).AllActions
          Atomic.Action.WritesWhatItReads)
        (remaining : Nat)
        (eq : Procedure.perform action lowerNext = tries retries body next remaining) :
        (after.store = before.store ∧
          ((Procedure.perform (.transaction body) next).AllActions
            Atomic.Action.WritesWhatItReads ∧
            Shape retries coming after (lowerNext result) (.perform (.transaction body) next))) ∨
        ∃ (upperAction : Atomic.Action Key Value Outcome)
          (upperNext : Atomic.Result Outcome Choice →
            Procedure (Atomic.Action Key Value Outcome) (Atomic.Result Outcome Choice))
          (upperResult : Atomic.Result Outcome Choice),
          Procedure.perform (.transaction body) next = .perform upperAction upperNext ∧
          Atomic.Step before.store upperAction upperResult after.store ∧
          ((upperNext upperResult).AllActions Atomic.Action.WritesWhatItReads ∧
            Shape retries coming after (lowerNext result) (upperNext upperResult)) := by
      obtain ⟨otherwise, refused, tried⟩ := tries_attempt retries body next remaining
      rw [tried] at eq
      cases eq
      cases step with
      | beginFails => exact refuse kinds refused rfl
      | begin =>
        cases decided : body before.store with
        | done outcome =>
          by_cases going : coming = some .committed
          · -- the commit is going to succeed: the transaction happens now
            refine .inr ⟨_, _, .returned outcome, rfl, .done decided, kinds.2 _, ?_⟩
            simp only [attemptAfter, decided]
            exact .ending going rfl rfl
          · refine .inl ⟨rfl, kinds, ?_⟩
            simp only [attemptAfter, decided]
            refine .failing going rfl fun result notCommitted => ?_
            cases result with
            | committed => exact absurd rfl notCommitted
            | _ => exact refused
        | write writes outcome =>
          refine .inl ⟨rfl, kinds, ?_⟩
          simp only [attemptAfter, decided]
          exact .committing rfl decided (agrees_begin before) rfl rfl refused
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
        | stop =>
          rw [lower] at eq
          cases eq
          cases step
        | transaction body => exact tryIt kinds retries (eq.trans (lower_transaction ..))
    | trying remaining eq => exact tryIt kinds remaining eq
    | @committing body next start snapshot writes outcome afterCommit eq decided agrees
        committed unknown refused =>
      cases eq
      cases step with
      | commitFails => exact refuse kinds refused rfl
      | commit noConflict =>
        refine .inr ⟨_, _, .returned outcome, rfl, .write ?_, kinds.2 _, .same committed⟩
        exact kinds.1 snapshot before.store writes outcome decided
          (agrees.written noConflict)
      | unknownCommitted noConflict =>
        refine .inr ⟨_, _, .unknown, rfl, .unknownWritten (outcome := outcome) ?_, kinds.2 _,
          .same unknown⟩
        exact kinds.1 snapshot before.store writes outcome decided
          (agrees.written noConflict)
      | unknownFailed => exact .inr ⟨_, _, .unknown, rfl, .unknownFailed, kinds.2 _, .same unknown⟩
    | ending going eq committed =>
      -- the transaction has happened: the commit of nothing is no action of the upper model
      cases eq
      cases going
      cases step with
      | commit => exact .inl ⟨before.commit_empty, kinds, .same committed⟩
    | failing going eq refused =>
      cases eq
      cases step with
      | commit => exact absurd rfl going
      | commitFails => exact refuse kinds (refused _ (by simp)) rfl
      | unknownCommitted => exact refuse kinds (refused _ (by simp)) before.commit_empty
      | unknownFailed => exact refuse kinds (refused _ (by simp)) rfl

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
