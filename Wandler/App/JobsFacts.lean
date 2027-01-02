/-
A way to prove facts about the runs of a model with jobs (`App.withJobs`).

In such a model, a request or a job takes its actions one at a time, and others act between them. What a
procedure does next depends on the results that it got before, such as the value that it has read. So a fact
about a run, such as "every call carries a value that is stored", needs what each procedure knows at each
moment. `App.Run.sound` takes care of that. The application says

* `Inv`: what is to hold of the state and the calls, at every moment;
* `Ok state action result stateAfter`: what is to hold of each step where it is taken;
* `Later`: how the state and the calls only ever change, so that what a procedure has learned stays true while
  others act.

It shows that each step that is `Ok` keeps `Inv` and moves to a `Later` state, and that the procedures of
requests and of jobs take only steps that are `Ok` (`Procedure.Sound`): this is shown by following the
procedure, with what its earlier results say as hypotheses. Then `Inv` holds in every run.
-/
module

public import Wandler.App.Jobs

@[expose] public section

namespace Wandler

section sound
variable {State Action Result Job : Type}

/-- From `state` on, every step that the procedure takes is `ok`, whatever others do in between: they move
the state and the calls only to `later` ones. -/
def Procedure.Sound (step : State → Action → Result → State → Prop)
    (later : WithCalls State → WithCalls State → Prop)
    (ok : WithCalls State → CallAction Action → CallResult Result → WithCalls State → Prop) :
    Procedure (CallAction Action) (CallResult Result) → WithCalls State → Prop
  | .respond _, _ => True
  | .perform action next, state =>
    ∀ now : WithCalls State, later state now →
      ∀ (result : CallResult Result) (stateAfter : WithCalls State),
        CallStep step now action result stateAfter →
        ok now action result stateAfter ∧ (next result).Sound step later ok stateAfter

variable {step : State → Action → Result → State → Prop}
  {later : WithCalls State → WithCalls State → Prop}
  {ok : WithCalls State → CallAction Action → CallResult Result → WithCalls State → Prop}

/-- What is sound stays sound while others act. -/
theorem Procedure.Sound.mono
    (trans : ∀ first second third, later first second → later second third → later first third)
    {steps : Procedure (CallAction Action) (CallResult Result)} {state stateLater : WithCalls State}
    (sound : steps.Sound step later ok state) (moved : later state stateLater) :
    steps.Sound step later ok stateLater := by
  cases steps with
  | respond response => trivial
  | perform action next =>
    intro now isLater result stateAfter acts
    exact sound now (trans _ _ _ moved isLater) result stateAfter acts

/-- The state of the application itself and the calls: a state of a model with jobs, without the jobs. -/
def withoutJobs (state : WithCalls (WithJobs State Job (CallResult Result))) : WithCalls State :=
  ⟨state.value.value, state.calls⟩

/-- A step of a request in a model with jobs is the same step without the jobs. -/
theorem CallStep.withoutJobs {stateBefore stateAfter : WithCalls (WithJobs State Job (CallResult Result))}
    {action : CallAction Action} {result : CallResult Result}
    (acts : CallStep (withJobsStep step) stateBefore action result stateAfter) :
    CallStep step (Wandler.withoutJobs stateBefore) action result (Wandler.withoutJobs stateAfter) ∧
      stateAfter.value.jobs = stateBefore.value.jobs := by
  cases acts with
  | own allowed => exact ⟨.own allowed.1, allowed.2⟩
  | started => exact ⟨.started, rfl⟩
  | noConnection => exact ⟨.noConnection, rfl⟩
  | answered waiting => exact ⟨.answered waiting, rfl⟩
  | noAnswer waiting => exact ⟨.noAnswer waiting, rfl⟩

variable {initial : State}
  {procedure : Request → Procedure (CallAction Action) (CallResult Result)}
  {work : Job → Procedure (CallAction Action) (CallResult Result)}
  {trace : List (TraceItem (App.withJobs initial step procedure work))}
  {state : WithCalls (WithJobs State Job (CallResult Result))}
  {pending : (App.withJobs initial step procedure work).Pending}

/-- If each step that is `ok` keeps `inv` and moves to a `later` state, and the procedures of requests and of
jobs take only steps that are `ok`, then `inv` holds of the state and the calls in every run. -/
theorem App.Run.sound {inv : WithCalls State → Prop}
    (refl : ∀ state, later state state)
    (trans : ∀ first second third, later first second → later second third → later first third)
    (moves : ∀ stateBefore action result stateAfter, CallStep step stateBefore action result stateAfter →
      ok stateBefore action result stateAfter → later stateBefore stateAfter)
    (start : inv ⟨initial, []⟩)
    (keeps : ∀ stateBefore action result stateAfter, inv stateBefore →
      CallStep step stateBefore action result stateAfter → ok stateBefore action result stateAfter →
      inv stateAfter)
    (requests : ∀ request state, (procedure request).Sound step later ok state)
    (jobs : ∀ job state, (work job).Sound step later ok state)
    (run : (App.withJobs initial step procedure work).Run trace state pending) :
    inv (withoutJobs state) := by
  suffices all : inv (withoutJobs state) ∧
      (∀ (requestId : ReqId) (left : Procedure (CallAction Action) (CallResult Result)),
        pending requestId = some left → left.Sound step later ok (withoutJobs state)) ∧
      ∀ (number : Nat) (job : Job) (results : List (CallResult Result))
        (left : Procedure (CallAction Action) (CallResult Result)),
        state.value.jobs[number]? = some (job, results) → (work job).after results = some left →
        left.Sound step later ok (withoutJobs state) from all.1
  induction run with
  | start =>
    exact ⟨start, fun _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h)⟩
  | requestArrives requestId request _ ih =>
    refine ⟨ih.1, fun otherId left isLeft => ?_, ih.2.2⟩
    unfold App.Pending.set at isLeft
    split at isLeft
    · cases isLeft; exact requests request _
    · exact ih.2.1 otherId left isLeft
  | @actionHappens _ stateBefore stateAfter _ requestId action next result _ isPending acts ih =>
    obtain ⟨acts, sameJobs⟩ := CallStep.withoutJobs acts
    obtain ⟨isOk, rest⟩ := ih.2.1 requestId _ isPending _ (refl _) result _ acts
    have moved := moves _ _ _ _ acts isOk
    refine ⟨keeps _ _ _ _ ih.1 acts isOk, fun otherId left isLeft => ?_,
      fun number job results left here isLeft => ?_⟩
    · unfold App.Pending.set at isLeft
      split at isLeft
      · cases isLeft; exact rest
      · exact (ih.2.1 otherId left isLeft).mono trans moved
    · rw [sameJobs] at here
      exact (ih.2.2 number job results left here isLeft).mono trans moved
  | responseLeaves _ _ ih =>
    refine ⟨ih.1, fun otherId left isLeft => ?_, ih.2.2⟩
    unfold App.Pending.set at isLeft
    split at isLeft
    · cases isLeft
    · exact ih.2.1 otherId left isLeft
  | refusedArrives _ _ _ ih => exact ih
  | refusalLeaves _ _ ih => exact ih
  | environmentActs _ change ih =>
    cases change with
    | @starts value jobsBefore calls job =>
      refine ⟨ih.1, ih.2.1, fun number other results left here isLeft => ?_⟩
      by_cases early : number < jobsBefore.length
      · rw [List.getElem?_append_left early] at here
        exact ih.2.2 number other results left here isLeft
      · rw [List.getElem?_append_right (by omega)] at here
        obtain ⟨last, isLast⟩ : ∃ last, number - jobsBefore.length = last := ⟨_, rfl⟩
        rw [isLast] at here
        cases last with
        | zero =>
          cases here
          rw [Procedure.after_nil] at isLeft
          cases isLeft
          exact jobs _ _
        | succ _ => cases here
    | @acts value valueAfter jobsBefore calls callsAfter changed job results action next result here
        isLeft acts =>
      obtain ⟨isOk, rest⟩ := ih.2.2 changed job results _ here isLeft _ (refl _) result _ acts
      have moved := moves _ _ _ _ acts isOk
      refine ⟨keeps _ _ _ _ ih.1 acts isOk,
        fun otherId left isPending => (ih.2.1 otherId left isPending).mono trans moved,
        fun number other otherResults left there isOther => ?_⟩
      by_cases same : changed = number
      · subst same
        rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 here).1] at there
        cases there
        rw [Procedure.after_snoc result isLeft] at isOther
        cases isOther
        exact rest
      · rw [List.getElem?_set_ne same] at there
        exact (ih.2.2 number other otherResults left there isOther).mono trans moved

end sound

end Wandler
