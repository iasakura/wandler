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
* `Simulation`: the same idea with a relation that may depend on the state and on the result of
  the request's next action, for layers where a lower action is matched with an upper one later
  or earlier (`Wandler/App/Snapshot.lean`).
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

`related coming state lowerProcedure upperProcedure` says that, when the lower model is in `state`, a
request that has `lowerProcedure` left to do in the lower model has `upperProcedure` left to do in
the upper one.

`coming` is the result that the next action of the request has in the run that is read, if the
request acts again in it. So the reading may look ahead by one action: the upper model can take its
action when the lower one starts something, and not take it if the lower one is going to fail.
`acts` is asked only for the result that was announced. For a request that does not act again,
`coming` can be anything: `Simulation.run` holds for every choice. -/
structure Simulation (lower upper : App) where
  stateOf : lower.State → upper.State
  related : (coming : Option lower.Result) → lower.State → Procedure lower.Action lower.Result →
    Procedure upper.Action upper.Result → Prop
  initial : stateOf lower.initial = upper.initial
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
    (after : lower.State) (coming : Option lower.Result),
    related (some result) before (.perform action next) upperProcedure →
    lower.step before action result after →
    (stateOf after = stateOf before ∧ related coming after (next result) upperProcedure) ∨
    ∃ (upperAction : upper.Action) (upperNext : upper.Result → Procedure upper.Action upper.Result)
      (upperResult : upper.Result),
      upperProcedure = .perform upperAction upperNext ∧
      upper.step (stateOf before) upperAction upperResult (stateOf after) ∧
      related coming after (next result) (upperNext upperResult)
  /-- The actions of other requests keep procedures related. -/
  stable : ∀ (coming : Option lower.Result) (before : lower.State) (action : lower.Action)
    (result : lower.Result) (after : lower.State)
    (lowerProcedure : Procedure lower.Action lower.Result)
    (upperProcedure : Procedure upper.Action upper.Result),
    lower.step before action result after →
    related coming before lowerProcedure upperProcedure →
    related coming after lowerProcedure upperProcedure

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

theorem Simulation.Pending.step {coming : ReqId → Option lower.Result}
    {before after : lower.State} {lowerPending : lower.Pending}
    {upperPending : upper.Pending}
    (pending : simulation.Pending coming before lowerPending upperPending)
    {action : lower.Action} {result : lower.Result} (step : lower.step before action result after) :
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
    exact simulation.stable _ _ _ _ _ _ _ step related

/-- A run of the lower model, read as a run of the upper model with the same HTTP events. The two
are related whatever is announced for the actions that come after the run. -/
theorem Simulation.run {trace : List (TraceItem lower)} {state : lower.State}
    {pending : lower.Pending} (run : lower.Run trace state pending)
    (coming : ReqId → Option lower.Result) :
    ∃ (upperTrace : List (TraceItem upper)) (upperPending : upper.Pending),
      upper.Run upperTrace (simulation.stateOf state) upperPending ∧
      httpEvents upperTrace = httpEvents trace ∧
      simulation.Pending coming state pending upperPending := by
  induction run generalizing coming with
  | start =>
    refine ⟨[], fun _ => none, ?_, rfl, fun _ => trivial⟩
    rw [simulation.initial]
    exact .start
  | requestArrives requestId request _ ih =>
    obtain ⟨upperTrace, upperPending, upperRun, events, pending⟩ := ih coming
    refine ⟨_, _, upperRun.requestArrives requestId request, ?_,
      pending.set simulation requestId (fun _ _ => rfl) (simulation.arrives _ _ request)⟩
    rw [httpEvents_append, httpEvents_append, events]
    rfl
  | @actionHappens _ before after lowerPending requestId action next result _ left step ih =>
    -- read the run so far with the result of this action announced
    obtain ⟨upperTrace, upperPending, upperRun, events, pending⟩ :=
      ih fun otherId => if otherId = requestId then some result else coming otherId
    have others : ∀ otherId : ReqId, otherId ≠ requestId →
        (if otherId = requestId then some result else coming otherId) = coming otherId :=
      fun otherId other => ite_eq_right other
    have announced := pending requestId
    dsimp only at announced
    rw [ite_eq_left rfl, left] at announced
    obtain ⟨upperProcedure, upperLeft, related⟩ := announced.some
    have rest := pending.step simulation step
    rcases simulation.acts _ _ _ _ _ _ (coming requestId) related step with
      ⟨same, related⟩ | ⟨upperAction, upperNext, upperResult, rfl, upperStep, related⟩
    · refine ⟨upperTrace, upperPending, same ▸ upperRun, ?_, ?_⟩
      · rw [httpEvents_append, httpEvents_action, List.append_nil, events]
      · have := rest.set simulation requestId others (lowerEntry := some (next result))
          (upperEntry := some upperProcedure) related
        rwa [show upperPending.set requestId (some upperProcedure) = upperPending from
          funext fun otherId => by
            unfold App.Pending.set
            split
            · next same => rw [same, upperLeft]
            · rfl] at this
    · refine ⟨_, _, upperRun.actionHappens upperLeft upperStep, ?_,
        rest.set simulation requestId others (lowerEntry := some (next result))
          (upperEntry := some (upperNext upperResult)) related⟩
      rw [httpEvents_append, httpEvents_append, httpEvents_action, httpEvents_action, events]
  | @responseLeaves _ state lowerPending requestId response _ left ih =>
    obtain ⟨upperTrace, upperPending, upperRun, events, pending⟩ := ih coming
    obtain ⟨upperProcedure, upperLeft, related⟩ := (left ▸ pending requestId).some
    rw [simulation.responds _ _ _ _ related] at upperLeft
    refine ⟨_, _, upperRun.responseLeaves upperLeft, ?_,
      pending.set simulation requestId (fun _ _ => rfl) (lowerEntry := none) (upperEntry := none)
        trivial⟩
    rw [httpEvents_append, httpEvents_append, events]
    rfl
  | malformedArrives requestId _ ih =>
    obtain ⟨upperTrace, upperPending, upperRun, events, pending⟩ := ih coming
    refine ⟨_, _, upperRun.malformedArrives requestId, ?_, pending⟩
    rw [httpEvents_append, httpEvents_append, events]
    rfl
  | malformedRefused _ arrived ih =>
    obtain ⟨upperTrace, upperPending, upperRun, events, pending⟩ := ih coming
    refine ⟨_, _, upperRun.malformedRefused (events ▸ arrived), ?_, pending⟩
    rw [httpEvents_append, httpEvents_append, events]
    rfl

end simulation

/-- With a simulation, every HTTP history of the lower model is one of the upper model. -/
theorem Simulation.produces {lower upper : App} (simulation : Simulation lower upper)
    {history : List Event} (produced : lower.Produces history) : upper.Produces history := by
  obtain ⟨trace, state, pending, run, events⟩ := produced
  obtain ⟨upperTrace, upperPending, upperRun, upperEvents, -⟩ := simulation.run run fun _ => none
  exact ⟨upperTrace, _, upperPending, upperRun, upperEvents.trans events⟩

/-- If the procedure of every request in the lower model does what its procedure in the upper model
does, every HTTP history of the lower model is one of the upper model. -/
theorem produces_of_implements {lower upper : App} (stateOf : lower.State → upper.State)
    (initial : stateOf lower.initial = upper.initial)
    (procedures : ∀ request : Request,
      Implements lower upper stateOf (lower.procedure request) (upper.procedure request))
    {history : List Event} (produced : lower.Produces history) : upper.Produces history :=
  Simulation.produces (lower := lower) (upper := upper)
    { stateOf := stateOf
      related := fun _ _ => Implements lower upper stateOf
      initial := initial
      arrives := fun _ _ => procedures
      responds := fun _ _ _ _ related => related
      acts := fun before _ _ _ result after _ related step => related before result after step
      stable := fun _ _ _ _ _ _ _ _ related => related }
    produced

end Wandler
