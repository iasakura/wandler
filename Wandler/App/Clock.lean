/-
Models of applications that know the time.

The time is that of the server's clock: what has passed since the clock was made, in nanoseconds. It
is not in the requests, and it does not pass by itself in the model. It comes with the result of
every action, which so takes place at a moment, and the model promises one thing about it: it never
goes back from one action to the next (`App.withClock_ordered`).

How the server's clock follows real time is not said here. A clock that stands still does what the
model asks. See `Wandler/Proof/Clock.lean` for what is proved of the clock of the Go code.
-/
module

public import Wandler.App.Facts

@[expose] public section

namespace Wandler

/-- The time on the server's clock: the nanoseconds since the clock was made. -/
abbrev Time : Type := Nat

/-- A value, and the time that it belongs to. -/
structure Timed (Value : Type) where
  time : Time
  value : Value

/-- A model whose actions know the time. `step now stateBefore action result stateAfter` is what an
action does at the time `now`. The result of an action comes with its time, so procedures can use it
in the response. The state comes with the time of the latest action, before which nothing may happen
any more. -/
abbrev App.withClock {State Action Result : Type} (initial : State)
    (step : (now : Time) → (stateBefore : State) → (action : Action) → (result : Result) →
      (stateAfter : State) → Prop)
    (procedure : (request : Request) → Procedure Action (Timed Result)) : App where
  State := Timed State
  Action := Action
  Result := Timed Result
  initial := ⟨0, initial⟩
  step stateBefore action result stateAfter :=
    stateBefore.time ≤ result.time ∧ stateAfter.time = result.time ∧
      step result.time stateBefore.value action result.value stateAfter.value
  procedure := procedure

section facts
variable {State Action Result : Type} {initial : State}
  {step : Time → State → Action → Result → State → Prop}
  {procedure : Request → Procedure Action (Timed Result)}
  {state : Timed State} {pending : (App.withClock initial step procedure).Pending}

/-- An action, and the state after it: what `App.Run.at_action` says for these models. -/
theorem App.withClock_action
    {before after : List (TraceItem (App.withClock initial step procedure))}
    {requestId : ReqId} {action : Action} {result : Timed Result} {stateBefore : Timed State}
    (run : (App.withClock initial step procedure).Run
      (before ++ .action requestId action result stateBefore :: after) state pending) :
    stateBefore.time ≤ result.time ∧
      ∃ stateAfter : State, step result.time stateBefore.value action result.value stateAfter := by
  obtain ⟨_, stateAfter, _, _, _, ordered, _, acts⟩ := run.at_action
  exact ⟨ordered, _, acts⟩

/-- What holds of the values and of all times from an action on still holds before any later one. -/
theorem App.withClock_stable (Q : Time → State → Prop)
    (keep : ∀ {time now : Time} {stateBefore stateAfter : State} {action : Action}
      {result : Result}, time ≤ now → step now stateBefore action result stateAfter → Q time stateBefore →
      Q now stateAfter)
    {before between after : List (TraceItem (App.withClock initial step procedure))}
    {firstId secondId : ReqId} {first second : Action} {firstResult secondResult : Timed Result}
    {stateAtFirst stateAtSecond : Timed State}
    (run : (App.withClock initial step procedure).Run
      (before ++ .action firstId first firstResult stateAtFirst :: between ++
        .action secondId second secondResult stateAtSecond :: after) state pending)
    (here : ∀ stateAfter : State,
      step firstResult.time stateAtFirst.value first firstResult.value stateAfter →
      Q firstResult.time stateAfter) :
    Q stateAtSecond.time stateAtSecond.value := by
  obtain ⟨_, _, _, run, -, -⟩ := run.at_action
  rw [List.append_cons before] at run
  refine run.stable (A := App.withClock initial step procedure)
    (fun state : Timed State => Q state.time state.value) ?_ ?_
  · rintro _ _ _ _ ⟨ordered, same, acts⟩ holds
    exact same ▸ keep ordered acts holds
  · intro _ _ run
    obtain ⟨_, _, _, -, -, same, acts⟩ := run.snoc
    exact same ▸ here _ acts

/-- The time does not go back: of two actions, the later one has the later time, or the same. -/
theorem App.withClock_ordered
    {before between after : List (TraceItem (App.withClock initial step procedure))}
    {firstId secondId : ReqId} {first second : Action} {firstResult secondResult : Timed Result}
    {stateAtFirst stateAtSecond : Timed State}
    (run : (App.withClock initial step procedure).Run
      (before ++ .action firstId first firstResult stateAtFirst :: between ++
        .action secondId second secondResult stateAtSecond :: after) state pending) :
    firstResult.time ≤ secondResult.time :=
  Nat.le_trans
    (App.withClock_stable (fun time _ => firstResult.time ≤ time)
      (fun later _ earlier => Nat.le_trans earlier later) run fun _ _ => Nat.le_refl _)
    (App.withClock_action run).1

end facts

end Wandler
