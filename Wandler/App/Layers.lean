/-
Models in two layers.

The model that a reader wants has the actions of the application: `read`, `share`, `logout`, with
their permissions. The model that the code follows may have smaller actions, those of what the code
calls, such as a database. This file says when the first describes the second:

    every HTTP history of the lower model is one of the upper model.

Theorems about the histories of the upper model then hold for the lower one, and so for a server
whose handlers follow the lower one (`ofApp_good`).

* `Implements lower upper states lowerProcedure upperProcedure`: the lower procedure does what the
  upper one does. `states` says which state of the upper model a state of the lower one stands
  for. Each action of the lower procedure is, seen through `states`, no action of the upper model
  or its next action.
* `produces_of_implements`: if the procedure of every request does, the histories are included.
* `Procedure.carryOut`: the lower procedure that one gets from an upper one, given how each action
  is carried out. `carryOut_implements` asks for a proof for each action, not for each request.
* `Simulation`: the same idea with a relation that may depend on the state and on the result of
  the request's next action, for layers where a lower action is matched with an upper one later
  or earlier (`Wandler/App/Snapshot.lean`).
-/
module

public import Wandler.App.Facts

@[expose] public section

namespace Wandler

/-! ## Procedures that do what others do -/

/-- `lowerProcedure` does what `upperProcedure` does, when `states lowerState upperState` says that
the lower model in `lowerState` stands for the upper model in `upperState`.

A response of the lower procedure is the response of the upper one. An action of the lower
procedure, whatever its result, either leaves the upper model where it was, or is the next action
of the upper procedure, with some result that the upper model allows. -/
def Implements (lower upper : App) (states : lower.State → upper.State → Prop) :
    Procedure lower.Action lower.Result → Procedure upper.Action upper.Result → Prop
  | .respond response, upperProcedure => upperProcedure = .respond response
  | .perform action next, upperProcedure =>
    ∀ (before : lower.State) (result : lower.Result) (after : lower.State)
      (upperBefore : upper.State),
      lower.step before action result after → states before upperBefore →
      (states after upperBefore ∧
        Implements lower upper states (next result) upperProcedure) ∨
      ∃ (upperAction : upper.Action) (upperNext : upper.Result → Procedure upper.Action upper.Result)
        (upperResult : upper.Result) (upperAfter : upper.State),
        upperProcedure = .perform upperAction upperNext ∧
        upper.step upperBefore upperAction upperResult upperAfter ∧
        states after upperAfter ∧
        Implements lower upper states (next result) (upperNext upperResult)

/-- The lower procedure that does `procedure`: each action is replaced by `how action next`, which
carries the action out and goes on with `next result`. -/
def Procedure.carryOut {Action Result LowerAction LowerResult : Type}
    (how : Action → (Result → Procedure LowerAction LowerResult) →
      Procedure LowerAction LowerResult) :
    Procedure Action Result → Procedure LowerAction LowerResult
  | .respond response => .respond response
  | .perform action next => how action fun result => (next result).carryOut how

/-- If `how` carries out every action, `carryOut how` does every procedure. -/
theorem carryOut_implements {lower upper : App} {states : lower.State → upper.State → Prop}
    {how : upper.Action → (upper.Result → Procedure lower.Action lower.Result) →
      Procedure lower.Action lower.Result}
    (carriesOut : ∀ (action : upper.Action)
      (next : upper.Result → Procedure lower.Action lower.Result)
      (upperNext : upper.Result → Procedure upper.Action upper.Result),
      (∀ result : upper.Result, Implements lower upper states (next result) (upperNext result)) →
      Implements lower upper states (how action next) (.perform action upperNext))
    (procedure : Procedure upper.Action upper.Result) :
    Implements lower upper states (procedure.carryOut how) procedure := by
  induction procedure with
  | respond response => rfl
  | perform action next ih => exact carriesOut action _ next ih

/-- What holds for every action that `how` takes holds for every action of `carryOut how`. -/
theorem carryOut_allActions {Action Result LowerAction LowerResult : Type}
    {how : Action → (Result → Procedure LowerAction LowerResult) →
      Procedure LowerAction LowerResult}
    {allowed : LowerAction → Prop}
    (each : ∀ (action : Action) (next : Result → Procedure LowerAction LowerResult),
      (∀ result : Result, (next result).AllActions allowed) →
      (how action next).AllActions allowed)
    (procedure : Procedure Action Result) : (procedure.carryOut how).AllActions allowed := by
  induction procedure with
  | respond response => trivial
  | perform action next ih => exact each action _ ih

/-! ## Simulations -/

/-- A way to read every run of `lower` as a run of `upper`.

`states lowerState upperState` says that the lower model in `lowerState` stands for the upper model
in `upperState`. `related coming state lowerProcedure upperProcedure` says that, when the lower
model is in `state`, a request that has `lowerProcedure` left to do in the lower model has
`upperProcedure` left to do in the upper one.

`coming` is the result that the next action of the request has in the run that is read, if the
request acts again in it. So the reading may look ahead by one action: the upper model can take its
action when the lower one starts something, and not take it if the lower one is going to fail.
`acts` is asked only for the result that was announced. For a request that does not act again,
`coming` can be anything: `Simulation.run` holds for every choice. -/
structure Simulation (lower upper : App) where
  states : lower.State → upper.State → Prop
  related : (coming : Option lower.Result) → lower.State → Procedure lower.Action lower.Result →
    Procedure upper.Action upper.Result → Prop
  initial : states lower.initial upper.initial
  /-- A request starts related. -/
  arrives : ∀ (coming : Option lower.Result) (state : lower.State) (request : Request),
    related coming state (lower.procedure request) (upper.procedure request)
  /-- Related procedures give the same response. -/
  responds : ∀ (coming : Option lower.Result) (state : lower.State) (response : Response)
    (upperProcedure : Procedure upper.Action upper.Result),
    related coming state (.respond response) upperProcedure → upperProcedure = .respond response
  /-- An action of the lower model, with the result that was announced, is no action of the upper
  one, or its next action. What is left is related, whatever is announced next. -/
  acts : ∀ (before : lower.State) (action : lower.Action)
    (next : lower.Result → Procedure lower.Action lower.Result)
    (upperProcedure : Procedure upper.Action upper.Result) (result : lower.Result)
    (after : lower.State) (coming : Option lower.Result) (upperBefore : upper.State),
    related (some result) before (.perform action next) upperProcedure →
    lower.step before action result after → states before upperBefore →
    (states after upperBefore ∧ related coming after (next result) upperProcedure) ∨
    ∃ (upperAction : upper.Action) (upperNext : upper.Result → Procedure upper.Action upper.Result)
      (upperResult : upper.Result) (upperAfter : upper.State),
      upperProcedure = .perform upperAction upperNext ∧
      upper.step upperBefore upperAction upperResult upperAfter ∧
      states after upperAfter ∧
      related coming after (next result) (upperNext upperResult)
  /-- The actions of other requests keep procedures related. -/
  stable : ∀ (coming : Option lower.Result) (before : lower.State) (action : lower.Action)
    (result : lower.Result) (after : lower.State)
    (lowerProcedure : Procedure lower.Action lower.Result)
    (upperProcedure : Procedure upper.Action upper.Result),
    lower.step before action result after →
    related coming before lowerProcedure upperProcedure →
    related coming after lowerProcedure upperProcedure
  /-- A change without a request in the lower model is no change in the upper one, or one that the
  upper model allows too, and it keeps procedures related. A lower model that allows no such change
  need not say so. -/
  environment : ∀ before after : lower.State, lower.environment before after →
    (∀ upperBefore : upper.State, states before upperBefore → states after upperBefore ∨
      ∃ upperAfter : upper.State, upper.environment upperBefore upperAfter ∧
        states after upperAfter) ∧
    ∀ (coming : Option lower.Result) (lowerProcedure : Procedure lower.Action lower.Result)
      (upperProcedure : Procedure upper.Action upper.Result),
      related coming before lowerProcedure upperProcedure →
      related coming after lowerProcedure upperProcedure :=
    by exact fun _ _ change => change.elim

/-- What is left to do for one request in the two models is related. -/
def Simulation.Entries {lower upper : App} (simulation : Simulation lower upper)
    (coming : Option lower.Result) (state : lower.State) :
    Option (Procedure lower.Action lower.Result) →
    Option (Procedure upper.Action upper.Result) → Prop
  | none, none => True
  | some lowerProcedure, some upperProcedure =>
    simulation.related coming state lowerProcedure upperProcedure
  | _, _ => False

/-- What is left to do in the two models is related, for every request. `coming` announces the
result of the next action of each request. -/
def Simulation.Pending {lower upper : App} (simulation : Simulation lower upper)
    (coming : ReqId → Option lower.Result) (state : lower.State) (lowerPending : lower.Pending)
    (upperPending : upper.Pending) : Prop :=
  ∀ requestId : ReqId,
    simulation.Entries (coming requestId) state (lowerPending requestId) (upperPending requestId)

section simulation
variable {lower upper : App} (simulation : Simulation lower upper)

theorem Simulation.Entries.some {coming : Option lower.Result} {state : lower.State}
    {lowerProcedure : Procedure lower.Action lower.Result}
    {upperEntry : Option (Procedure upper.Action upper.Result)}
    (entries : simulation.Entries coming state (some lowerProcedure) upperEntry) :
    ∃ upperProcedure, upperEntry = some upperProcedure ∧
      simulation.related coming state lowerProcedure upperProcedure := by
  cases upperEntry with
  | none => exact entries.elim
  | some upperProcedure => exact ⟨upperProcedure, rfl, entries⟩

/-- One request gets something else to do, and another announcement. -/
theorem Simulation.Pending.set {announced coming : ReqId → Option lower.Result}
    {state : lower.State} {lowerPending : lower.Pending} {upperPending : upper.Pending}
    (pending : simulation.Pending announced state lowerPending upperPending)
    (requestId : ReqId) (others : ∀ otherId : ReqId, otherId ≠ requestId →
      announced otherId = coming otherId)
    {lowerEntry : Option (Procedure lower.Action lower.Result)}
    {upperEntry : Option (Procedure upper.Action upper.Result)}
    (entries : simulation.Entries (coming requestId) state lowerEntry upperEntry) :
    simulation.Pending coming state (lowerPending.set requestId lowerEntry)
      (upperPending.set requestId upperEntry) := by
  intro otherId
  unfold App.Pending.set
  by_cases same : otherId = requestId
  · rw [ite_eq_left same, ite_eq_left same, same]; exact entries
  · rw [ite_eq_right same, ite_eq_right same, ← others otherId same]; exact pending otherId

theorem Simulation.Pending.mono {coming : ReqId → Option lower.Result}
    {before after : lower.State} {lowerPending : lower.Pending}
    {upperPending : upper.Pending}
    (pending : simulation.Pending coming before lowerPending upperPending)
    (keep : ∀ (coming : Option lower.Result) (lowerProcedure : Procedure lower.Action lower.Result)
      (upperProcedure : Procedure upper.Action upper.Result),
      simulation.related coming before lowerProcedure upperProcedure →
      simulation.related coming after lowerProcedure upperProcedure) :
    simulation.Pending coming after lowerPending upperPending := by
  intro requestId
  have entries := pending requestId
  cases lowerLeft : lowerPending requestId with
  | none =>
    rw [lowerLeft] at entries
    cases upperLeft : upperPending requestId with
    | none => trivial
    | some _ => rw [upperLeft] at entries; exact entries.elim
  | some lowerProcedure =>
    rw [lowerLeft] at entries
    obtain ⟨upperProcedure, upperLeft, related⟩ := entries.some
    rw [upperLeft]
    exact keep _ _ _ related

theorem Simulation.Pending.step {coming : ReqId → Option lower.Result}
    {before after : lower.State} {lowerPending : lower.Pending}
    {upperPending : upper.Pending}
    (pending : simulation.Pending coming before lowerPending upperPending)
    {action : lower.Action} {result : lower.Result} (step : lower.step before action result after) :
    simulation.Pending coming after lowerPending upperPending :=
  pending.mono simulation fun _ _ _ => simulation.stable _ _ _ _ _ _ _ step

/-- A run of the lower model, read as a run of the upper model with the same HTTP events. The two
are related whatever is announced for the actions that come after the run. -/
theorem Simulation.run {trace : List (TraceItem lower)} {state : lower.State}
    {pending : lower.Pending} (run : lower.Run trace state pending)
    (coming : ReqId → Option lower.Result) :
    ∃ (upperTrace : List (TraceItem upper)) (upperState : upper.State)
      (upperPending : upper.Pending),
      upper.Run upperTrace upperState upperPending ∧
      simulation.states state upperState ∧
      httpEvents upperTrace = httpEvents trace ∧
      simulation.Pending coming state pending upperPending := by
  induction run generalizing coming with
  | start => exact ⟨[], _, fun _ => none, .start, simulation.initial, rfl, fun _ => trivial⟩
  | requestArrives requestId request _ ih =>
    obtain ⟨upperTrace, upperState, upperPending, upperRun, states, events, pending⟩ := ih coming
    refine ⟨_, _, _, upperRun.requestArrives requestId request, states, ?_,
      pending.set simulation requestId (fun _ _ => rfl) (simulation.arrives _ _ request)⟩
    rw [httpEvents_append, httpEvents_append, events]
    rfl
  | @actionHappens _ before after lowerPending requestId action next result _ left step ih =>
    -- read the run so far with the result of this action announced
    obtain ⟨upperTrace, upperState, upperPending, upperRun, states, events, pending⟩ :=
      ih fun otherId => if otherId = requestId then some result else coming otherId
    have others : ∀ otherId : ReqId, otherId ≠ requestId →
        (if otherId = requestId then some result else coming otherId) = coming otherId :=
      fun otherId other => ite_eq_right other
    have announced := pending requestId
    dsimp only at announced
    rw [ite_eq_left rfl, left] at announced
    obtain ⟨upperProcedure, upperLeft, related⟩ := announced.some
    have rest := pending.step simulation step
    rcases simulation.acts _ _ _ _ _ _ (coming requestId) _ related step states with
      ⟨same, related⟩ |
      ⟨upperAction, upperNext, upperResult, upperAfter, rfl, upperStep, statesAfter, related⟩
    · refine ⟨upperTrace, upperState, upperPending, upperRun, same, ?_, ?_⟩
      · rw [httpEvents_append, httpEvents_action, List.append_nil, events]
      · have := rest.set simulation requestId others (lowerEntry := some (next result))
          (upperEntry := some upperProcedure) related
        rwa [show upperPending.set requestId (some upperProcedure) = upperPending from
          funext fun otherId => by
            unfold App.Pending.set
            split
            · next same => rw [same, upperLeft]
            · rfl] at this
    · refine ⟨_, _, _, upperRun.actionHappens upperLeft upperStep, statesAfter, ?_,
        rest.set simulation requestId others (lowerEntry := some (next result))
          (upperEntry := some (upperNext upperResult)) related⟩
      rw [httpEvents_append, httpEvents_append, httpEvents_action, httpEvents_action, events]
  | @responseLeaves _ state lowerPending requestId response _ left ih =>
    obtain ⟨upperTrace, upperState, upperPending, upperRun, states, events, pending⟩ := ih coming
    obtain ⟨upperProcedure, upperLeft, related⟩ := (left ▸ pending requestId).some
    rw [simulation.responds _ _ _ _ related] at upperLeft
    refine ⟨_, _, _, upperRun.responseLeaves upperLeft, states, ?_,
      pending.set simulation requestId (fun _ _ => rfl) (lowerEntry := none) (upperEntry := none)
        trivial⟩
    rw [httpEvents_append, httpEvents_append, events]
    rfl
  | malformedArrives requestId _ ih =>
    obtain ⟨upperTrace, upperState, upperPending, upperRun, states, events, pending⟩ := ih coming
    refine ⟨_, _, _, upperRun.malformedArrives requestId, states, ?_, pending⟩
    rw [httpEvents_append, httpEvents_append, events]
    rfl
  | malformedRefused _ arrived ih =>
    obtain ⟨upperTrace, upperState, upperPending, upperRun, states, events, pending⟩ := ih coming
    refine ⟨_, _, _, upperRun.malformedRefused (events ▸ arrived), states, ?_, pending⟩
    rw [httpEvents_append, httpEvents_append, events]
    rfl
  | environmentActs _ change ih =>
    obtain ⟨upperTrace, upperState, upperPending, upperRun, states, events, pending⟩ := ih coming
    obtain ⟨seen, keep⟩ := simulation.environment _ _ change
    have pending := pending.mono simulation keep
    rcases seen upperState states with same | ⟨upperAfter, upperChange, statesAfter⟩
    · refine ⟨upperTrace, upperState, upperPending, upperRun, same, ?_, pending⟩
      rw [httpEvents_append, httpEvents_environment, List.append_nil, events]
    · refine ⟨_, _, _, upperRun.environmentActs upperChange, statesAfter, ?_, pending⟩
      rw [httpEvents_append, httpEvents_append, httpEvents_environment, httpEvents_environment,
        events]

end simulation

/-- With a simulation, every HTTP history of the lower model is one of the upper model. -/
theorem Simulation.produces {lower upper : App} (simulation : Simulation lower upper)
    {history : List Event} (produced : lower.Produces history) : upper.Produces history := by
  obtain ⟨trace, state, pending, run, events⟩ := produced
  obtain ⟨upperTrace, upperState, upperPending, upperRun, -, upperEvents, -⟩ :=
    simulation.run run fun _ => none
  exact ⟨upperTrace, upperState, upperPending, upperRun, upperEvents.trans events⟩

/-- If the procedure of every request in the lower model does what its procedure in the upper model
does, every HTTP history of the lower model is one of the upper model. The changes without a request
in the lower model must be changes that the upper one allows, or none that it sees; a lower model
that allows none need not say so. -/
theorem produces_of_implements {lower upper : App} (states : lower.State → upper.State → Prop)
    (initial : states lower.initial upper.initial)
    (procedures : ∀ request : Request,
      Implements lower upper states (lower.procedure request) (upper.procedure request))
    {history : List Event} (produced : lower.Produces history)
    (environment : ∀ before after : lower.State, lower.environment before after →
      ∀ upperBefore : upper.State, states before upperBefore → states after upperBefore ∨
        ∃ upperAfter : upper.State, upper.environment upperBefore upperAfter ∧
          states after upperAfter := by
      exact fun _ _ change => change.elim) : upper.Produces history :=
  Simulation.produces (lower := lower) (upper := upper)
    { states := states
      related := fun _ _ => Implements lower upper states
      initial := initial
      arrives := fun _ _ => procedures
      responds := fun _ _ _ _ related => related
      acts := fun before _ _ _ result after _ upperBefore related step states =>
        related before result after upperBefore step states
      stable := fun _ _ _ _ _ _ _ _ related => related
      environment := fun _ _ change => ⟨environment _ _ change, fun _ _ _ related => related⟩ }
    produced

end Wandler
