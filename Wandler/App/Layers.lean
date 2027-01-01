/-
Models in two layers.

The model that a reader wants has the actions of the application: `read`, `share`, `logout`, with
their permissions. The model that the code follows may have smaller actions, those of what the code
calls, such as a database. This file says when the first describes the second:

    every HTTP history of the lower model is one of the upper model.

Theorems about the histories of the upper model then hold for the lower one, and so for a server
whose handlers follow the lower one (`ofApp_good`).

* `Implements lower upper stateOf lowerProcedure upperProcedure`: the lower procedure does what the
  upper one does. Each of its actions is, seen through `stateOf`, no action of the upper model or its
  next action.
* `produces_of_implements`: if the procedure of every request does, the histories are included.
* `Procedure.carryOut`: the lower procedure that one gets from an upper one, given how each action
  is carried out. `carryOut_implements` asks for a proof for each action, not for each request.
* `Simulation`: the same idea with a relation that may depend on the state, for layers where a
  lower action is matched with an upper one only later (`Wandler/App/Snapshot.lean`).
-/
module

public import Wandler.App.Facts

@[expose] public section

namespace Wandler

/-! ## Procedures that do what others do -/

/-- `lowerProcedure` does what `upperProcedure` does, if the state of the upper model is `stateOf`
of the state of the lower one.

A response of the lower procedure is the response of the upper one. An action of the lower
procedure, whatever its result, either leaves the state of the upper model as it was, or is the
next action of the upper procedure, with some result that the upper model allows. -/
def Implements (lower upper : App) (stateOf : lower.State → upper.State) :
    Procedure lower.Action lower.Result → Procedure upper.Action upper.Result → Prop
  | .respond response, upperProcedure => upperProcedure = .respond response
  | .perform action next, upperProcedure =>
    ∀ (before : lower.State) (result : lower.Result) (after : lower.State),
      lower.step before action result after →
      (stateOf after = stateOf before ∧
        Implements lower upper stateOf (next result) upperProcedure) ∨
      ∃ (upperAction : upper.Action) (upperNext : upper.Result → Procedure upper.Action upper.Result)
        (upperResult : upper.Result),
        upperProcedure = .perform upperAction upperNext ∧
        upper.step (stateOf before) upperAction upperResult (stateOf after) ∧
        Implements lower upper stateOf (next result) (upperNext upperResult)

/-- The lower procedure that does `procedure`: each action is replaced by `how action next`, which
carries the action out and goes on with `next result`. -/
def Procedure.carryOut {Action Result LowerAction LowerResult : Type}
    (how : Action → (Result → Procedure LowerAction LowerResult) →
      Procedure LowerAction LowerResult) :
    Procedure Action Result → Procedure LowerAction LowerResult
  | .respond response => .respond response
  | .perform action next => how action fun result => (next result).carryOut how

/-- If `how` carries out every action, `carryOut how` does every procedure. -/
theorem carryOut_implements {lower upper : App} {stateOf : lower.State → upper.State}
    {how : upper.Action → (upper.Result → Procedure lower.Action lower.Result) →
      Procedure lower.Action lower.Result}
    (carriesOut : ∀ (action : upper.Action)
      (next : upper.Result → Procedure lower.Action lower.Result)
      (upperNext : upper.Result → Procedure upper.Action upper.Result),
      (∀ result : upper.Result, Implements lower upper stateOf (next result) (upperNext result)) →
      Implements lower upper stateOf (how action next) (.perform action upperNext))
    (procedure : Procedure upper.Action upper.Result) :
    Implements lower upper stateOf (procedure.carryOut how) procedure := by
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

`related state lowerProcedure upperProcedure` says that, when the lower model is in `state`, a request
that has `lowerProcedure` left to do in the lower model has `upperProcedure` left to do in the upper
one. -/
structure Simulation (lower upper : App) where
  stateOf : lower.State → upper.State
  related : lower.State → Procedure lower.Action lower.Result →
    Procedure upper.Action upper.Result → Prop
  initial : stateOf lower.initial = upper.initial
  /-- A request starts related. -/
  arrives : ∀ (state : lower.State) (request : Request),
    related state (lower.procedure request) (upper.procedure request)
  /-- Related procedures give the same response. -/
  responds : ∀ (state : lower.State) (response : Response)
    (upperProcedure : Procedure upper.Action upper.Result),
    related state (.respond response) upperProcedure → upperProcedure = .respond response
  /-- An action of the lower model is no action of the upper one, or its next action. -/
  acts : ∀ (before : lower.State) (action : lower.Action)
    (next : lower.Result → Procedure lower.Action lower.Result)
    (upperProcedure : Procedure upper.Action upper.Result) (result : lower.Result)
    (after : lower.State),
    related before (.perform action next) upperProcedure →
    lower.step before action result after →
    (stateOf after = stateOf before ∧ related after (next result) upperProcedure) ∨
    ∃ (upperAction : upper.Action) (upperNext : upper.Result → Procedure upper.Action upper.Result)
      (upperResult : upper.Result),
      upperProcedure = .perform upperAction upperNext ∧
      upper.step (stateOf before) upperAction upperResult (stateOf after) ∧
      related after (next result) (upperNext upperResult)
  /-- The actions of other requests keep procedures related. -/
  stable : ∀ (before : lower.State) (action : lower.Action) (result : lower.Result)
    (after : lower.State) (lowerProcedure : Procedure lower.Action lower.Result)
    (upperProcedure : Procedure upper.Action upper.Result),
    lower.step before action result after →
    related before lowerProcedure upperProcedure → related after lowerProcedure upperProcedure
  /-- A change without a request in the lower model is no change in the upper one, or one that the
  upper model allows too, and it keeps procedures related. A lower model that allows no such change
  need not say so. -/
  environment : ∀ before after : lower.State, lower.environment before after →
    (stateOf after = stateOf before ∨ upper.environment (stateOf before) (stateOf after)) ∧
    ∀ (lowerProcedure : Procedure lower.Action lower.Result)
      (upperProcedure : Procedure upper.Action upper.Result),
      related before lowerProcedure upperProcedure → related after lowerProcedure upperProcedure :=
    by exact fun _ _ change => change.elim

/-- What is left to do for one request in the two models is related. -/
def Simulation.Entries {lower upper : App} (simulation : Simulation lower upper)
    (state : lower.State) : Option (Procedure lower.Action lower.Result) →
    Option (Procedure upper.Action upper.Result) → Prop
  | none, none => True
  | some lowerProcedure, some upperProcedure =>
    simulation.related state lowerProcedure upperProcedure
  | _, _ => False

/-- What is left to do in the two models is related, for every request. -/
def Simulation.Pending {lower upper : App} (simulation : Simulation lower upper)
    (state : lower.State) (lowerPending : lower.Pending) (upperPending : upper.Pending) : Prop :=
  ∀ requestId : ReqId, simulation.Entries state (lowerPending requestId) (upperPending requestId)

section simulation
variable {lower upper : App} (simulation : Simulation lower upper)

theorem Simulation.Entries.some {state : lower.State}
    {lowerProcedure : Procedure lower.Action lower.Result}
    {upperEntry : Option (Procedure upper.Action upper.Result)}
    (entries : simulation.Entries state (some lowerProcedure) upperEntry) :
    ∃ upperProcedure, upperEntry = some upperProcedure ∧
      simulation.related state lowerProcedure upperProcedure := by
  cases upperEntry with
  | none => exact entries.elim
  | some upperProcedure => exact ⟨upperProcedure, rfl, entries⟩

theorem Simulation.Pending.set {state : lower.State} {lowerPending : lower.Pending}
    {upperPending : upper.Pending} (pending : simulation.Pending state lowerPending upperPending)
    (requestId : ReqId) {lowerEntry : Option (Procedure lower.Action lower.Result)}
    {upperEntry : Option (Procedure upper.Action upper.Result)}
    (entries : simulation.Entries state lowerEntry upperEntry) :
    simulation.Pending state (lowerPending.set requestId lowerEntry)
      (upperPending.set requestId upperEntry) := by
  intro otherId
  unfold App.Pending.set
  by_cases same : otherId = requestId
  · rw [ite_eq_left same, ite_eq_left same]; exact entries
  · rw [ite_eq_right same, ite_eq_right same]; exact pending otherId

theorem Simulation.Pending.mono {before after : lower.State} {lowerPending : lower.Pending}
    {upperPending : upper.Pending} (pending : simulation.Pending before lowerPending upperPending)
    (keep : ∀ (lowerProcedure : Procedure lower.Action lower.Result)
      (upperProcedure : Procedure upper.Action upper.Result),
      simulation.related before lowerProcedure upperProcedure →
      simulation.related after lowerProcedure upperProcedure) :
    simulation.Pending after lowerPending upperPending := by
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
    exact keep _ _ related

theorem Simulation.Pending.step {before after : lower.State} {lowerPending : lower.Pending}
    {upperPending : upper.Pending} (pending : simulation.Pending before lowerPending upperPending)
    {action : lower.Action} {result : lower.Result} (step : lower.step before action result after) :
    simulation.Pending after lowerPending upperPending :=
  pending.mono simulation fun _ _ => simulation.stable _ _ _ _ _ _ step

/-- A run of the lower model, read as a run of the upper model with the same HTTP events. -/
theorem Simulation.run {trace : List (TraceItem lower)} {state : lower.State}
    {pending : lower.Pending} (run : lower.Run trace state pending) :
    ∃ (upperTrace : List (TraceItem upper)) (upperPending : upper.Pending),
      upper.Run upperTrace (simulation.stateOf state) upperPending ∧
      httpEvents upperTrace = httpEvents trace ∧
      simulation.Pending state pending upperPending := by
  induction run with
  | start =>
    refine ⟨[], fun _ => none, ?_, rfl, fun _ => trivial⟩
    rw [simulation.initial]
    exact .start
  | requestArrives requestId request _ ih =>
    obtain ⟨upperTrace, upperPending, upperRun, events, pending⟩ := ih
    refine ⟨_, _, upperRun.requestArrives requestId request, ?_,
      pending.set simulation requestId (simulation.arrives _ request)⟩
    rw [httpEvents_append, httpEvents_append, events]
    rfl
  | @actionHappens _ before after lowerPending requestId action next result _ left step ih =>
    obtain ⟨upperTrace, upperPending, upperRun, events, pending⟩ := ih
    obtain ⟨upperProcedure, upperLeft, related⟩ := (left ▸ pending requestId).some
    have others := pending.step simulation step
    rcases simulation.acts _ _ _ _ _ _ related step with
      ⟨same, related⟩ | ⟨upperAction, upperNext, upperResult, rfl, upperStep, related⟩
    · refine ⟨upperTrace, upperPending, same ▸ upperRun, ?_, ?_⟩
      · rw [httpEvents_append, httpEvents_action, List.append_nil, events]
      · have := others.set simulation requestId (lowerEntry := some (next result))
          (upperEntry := some upperProcedure) related
        rwa [show upperPending.set requestId (some upperProcedure) = upperPending from
          funext fun otherId => by
            unfold App.Pending.set
            split
            · next same => rw [same, upperLeft]
            · rfl] at this
    · refine ⟨_, _, upperRun.actionHappens upperLeft upperStep, ?_,
        others.set simulation requestId (lowerEntry := some (next result))
          (upperEntry := some (upperNext upperResult)) related⟩
      rw [httpEvents_append, httpEvents_append, httpEvents_action, httpEvents_action, events]
  | @responseLeaves _ state lowerPending requestId response _ left ih =>
    obtain ⟨upperTrace, upperPending, upperRun, events, pending⟩ := ih
    obtain ⟨upperProcedure, upperLeft, related⟩ := (left ▸ pending requestId).some
    rw [simulation.responds _ _ _ related] at upperLeft
    refine ⟨_, _, upperRun.responseLeaves upperLeft, ?_,
      pending.set simulation requestId (lowerEntry := none) (upperEntry := none) trivial⟩
    rw [httpEvents_append, httpEvents_append, events]
    rfl
  | malformedArrives requestId _ ih =>
    obtain ⟨upperTrace, upperPending, upperRun, events, pending⟩ := ih
    refine ⟨_, _, upperRun.malformedArrives requestId, ?_, pending⟩
    rw [httpEvents_append, httpEvents_append, events]
    rfl
  | malformedRefused _ arrived ih =>
    obtain ⟨upperTrace, upperPending, upperRun, events, pending⟩ := ih
    refine ⟨_, _, upperRun.malformedRefused (events ▸ arrived), ?_, pending⟩
    rw [httpEvents_append, httpEvents_append, events]
    rfl
  | environmentActs _ change ih =>
    obtain ⟨upperTrace, upperPending, upperRun, events, pending⟩ := ih
    obtain ⟨seen, keep⟩ := simulation.environment _ _ change
    have pending := pending.mono simulation keep
    rcases seen with same | upperChange
    · refine ⟨upperTrace, upperPending, same ▸ upperRun, ?_, pending⟩
      rw [httpEvents_append, httpEvents_environment, List.append_nil, events]
    · refine ⟨_, _, upperRun.environmentActs upperChange, ?_, pending⟩
      rw [httpEvents_append, httpEvents_append, httpEvents_environment, httpEvents_environment,
        events]

end simulation

/-- With a simulation, every HTTP history of the lower model is one of the upper model. -/
theorem Simulation.produces {lower upper : App} (simulation : Simulation lower upper)
    {history : List Event} (produced : lower.Produces history) : upper.Produces history := by
  obtain ⟨trace, state, pending, run, events⟩ := produced
  obtain ⟨upperTrace, upperPending, upperRun, upperEvents, -⟩ := simulation.run run
  exact ⟨upperTrace, _, upperPending, upperRun, upperEvents.trans events⟩

/-- If the procedure of every request in the lower model does what its procedure in the upper model
does, every HTTP history of the lower model is one of the upper model. The changes without a request
in the lower model must be changes that the upper one allows, or none that it sees; a lower model
that allows none need not say so. -/
theorem produces_of_implements {lower upper : App} (stateOf : lower.State → upper.State)
    (initial : stateOf lower.initial = upper.initial)
    (procedures : ∀ request : Request,
      Implements lower upper stateOf (lower.procedure request) (upper.procedure request))
    {history : List Event} (produced : lower.Produces history)
    (environment : ∀ before after : lower.State, lower.environment before after →
      stateOf after = stateOf before ∨ upper.environment (stateOf before) (stateOf after) := by
      exact fun _ _ change => change.elim) : upper.Produces history :=
  Simulation.produces (lower := lower) (upper := upper)
    { stateOf := stateOf
      related := fun _ => Implements lower upper stateOf
      initial := initial
      arrives := fun _ => procedures
      responds := fun _ _ _ related => related
      acts := fun before _ _ _ result after related step => related before result after step
      stable := fun _ _ _ _ _ _ _ related => related
      environment := fun _ _ change => ⟨environment _ _ change, fun _ _ related => related⟩ }
    produced

end Wandler
