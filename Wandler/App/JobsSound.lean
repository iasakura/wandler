/-
A way to prove facts about the runs of a model with jobs (`App.withJobs`).

In such a model, a request or a job takes its actions one at a time, and others act between them. What a
procedure does next depends on the results that it got before, such as the value that it has read. So a fact
about a run, such as "every call carries a value that is stored", needs what each procedure knows at each
moment. `App.Run.sound` takes care of that. The application says

* `inv`: what is to hold of the state and the calls, at every moment;
* `ok byJob state action result stateAfter`: what is to hold of each step where it is taken, by a request or
  by a job;
* `later`: how the state and the calls only ever change, so that what a procedure has learned stays true while
  others act.

It shows that each step that is `ok` keeps `inv` and moves to a `later` state, and that the procedures of
requests and of jobs take only steps that are `ok` (`Procedure.Sound`): this is shown by following the
procedure, with what its earlier results say as hypotheses. Then `inv` holds in every run.

`App.Run.sound_trace` is the same for an `inv` that is also about what has happened so far, such as "each
item was handed in by a request". `Procedure.sound_ask` and `Procedure.sound_askHttp` are for a procedure that
asks another server: what comes after the call may use that the call has the answer that it got.

`Wandler/App/JobFacts.lean` has facts of another kind about the same models: who took an action that is in a
trace, and who started a call.
-/
module

public import Wandler.App.AskHttp
public import Wandler.App.JobFacts

@[expose] public section

namespace Wandler

section sound
variable {State Action Result Job : Type}

/-- From `state` on, every step that the procedure takes is `ok`, whatever others do in between: they move
the state and the calls only to `later` ones. `byJob` says whether a job takes the steps, or a request. -/
def Procedure.Sound (step : State → Action → Result → State → Prop)
    (later : WithCalls State → WithCalls State → Prop)
    (ok : Bool → WithCalls State → CallAction Action → CallResult Result → WithCalls State → Prop)
    (byJob : Bool) :
    Procedure (CallAction Action) (CallResult Result) → WithCalls State → Prop
  | .respond _, _ => True
  | .perform action next, state =>
    ∀ now : WithCalls State, later state now →
      ∀ (result : CallResult Result) (stateAfter : WithCalls State),
        CallStep step now action result stateAfter →
        ok byJob now action result stateAfter ∧
          (next result).Sound step later ok byJob stateAfter

variable {step : State → Action → Result → State → Prop}
  {later : WithCalls State → WithCalls State → Prop}
  {ok : Bool → WithCalls State → CallAction Action → CallResult Result → WithCalls State → Prop}

/-- What is sound stays sound while others act. -/
theorem Procedure.Sound.mono
    (trans : ∀ first second third, later first second → later second third → later first third)
    {byJob : Bool} {steps : Procedure (CallAction Action) (CallResult Result)}
    {state stateLater : WithCalls State}
    (sound : steps.Sound step later ok byJob state) (moved : later state stateLater) :
    steps.Sound step later ok byJob stateLater := by
  cases steps with
  | respond response => trivial
  | perform action next =>
    intro now isLater result stateAfter acts
    exact sound now (trans _ _ _ moved isLater) result stateAfter acts

/-! ## Calls -/

section calls
variable (refl : ∀ state, later state state)
  (trans : ∀ first second third, later first second → later second third → later first third)
  (moves : ∀ byJob stateBefore action result stateAfter,
    CallStep step stateBefore action result stateAfter →
    ok byJob stateBefore action result stateAfter → later stateBefore stateAfter)
  (numbered : ∀ (before after : WithCalls State) (number : Nat) (called : Called),
    later before after → before.calls[number]? = some called →
    ∃ status, after.calls[number]? = some ⟨called.call, status⟩)
include refl trans moves numbered

omit refl in
/-- A call is sound if its two steps are `ok` where they are taken, and what comes after it is sound: without
an answer from every later state, and with the answer `answer` from every later state in which the call has
this answer. For this, `later` has to keep each call at its number. -/
theorem Procedure.sound_ask {byJob : Bool} {state : WithCalls State} (call : Call)
    (next : Option Bytes → Procedure (CallAction Action) (CallResult Result))
    (startOk : ∀ now result stateAfter, later state now →
      CallStep step now (.start call) result stateAfter → ok byJob now (.start call) result stateAfter)
    (finishOk : ∀ now number result stateAfter, CallStep step now (.finish number) result stateAfter →
      ok byJob now (.finish number) result stateAfter)
    (unanswered : ∀ now, later state now → (next none).Sound step later ok byJob now)
    (answered : ∀ now answer, later state now → (⟨call, .answered answer⟩ : Called) ∈ now.calls →
      (next (some answer)).Sound step later ok byJob now) :
    (Procedure.ask call next).Sound step later ok byJob state := by
  intro now isLater result stateAfter acts
  have started := startOk now result stateAfter isLater acts
  have first := trans _ _ _ isLater (moves _ _ _ _ _ acts started)
  refine ⟨started, ?_⟩
  cases acts with
  | noConnection => exact unanswered _ first
  | @started value calls =>
    intro then_ isThen finished stateThen ends
    have finishes := finishOk _ _ _ _ ends
    have last := trans _ _ _ (trans _ _ _ first isThen) (moves _ _ _ _ _ ends finishes)
    refine ⟨finishes, ?_⟩
    obtain ⟨status, here⟩ := numbered _ then_ calls.length ⟨call, .waiting⟩ isThen
      (by simp)
    cases ends with
    | answered waiting =>
      rw [here] at waiting
      cases waiting
      refine answered _ _ last (List.mem_of_getElem? (i := calls.length) ?_)
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 here).1]
    | noAnswer _ => exact unanswered _ last

/-- A question to another server is sound if its call may be started, its end is `ok`, and what comes after
it is sound: without a response from every later state, and with the response that is read from `answer`
from every later state in which the call has this answer. -/
theorem Procedure.sound_askHttp {byJob : Bool} {state : WithCalls State} (address : Bytes)
    (question : Request) (next : Option Response → Procedure (CallAction Action) (CallResult Result))
    (startOk : ∀ now result stateAfter, later state now →
      CallStep step now (.start (httpCall address question)) result stateAfter →
      ok byJob now (.start (httpCall address question)) result stateAfter)
    (finishOk : ∀ now number result stateAfter, CallStep step now (.finish number) result stateAfter →
      ok byJob now (.finish number) result stateAfter)
    (unanswered : ∀ now, later state now → (next none).Sound step later ok byJob now)
    (answered : ∀ now answer response, later state now →
      (⟨httpCall address question, .answered answer⟩ : Called) ∈ now.calls →
      readAnswer question.method answer = some response →
      (next (some response)).Sound step later ok byJob now) :
    (Procedure.askHttp address question next).Sound step later ok byJob state := by
  -- one call, with what comes after it
  have once : ∀ (state : WithCalls State)
      (after : Option Response → Procedure (CallAction Action) (CallResult Result)),
      (∀ now result stateAfter, later state now →
        CallStep step now (.start (httpCall address question)) result stateAfter →
        ok byJob now (.start (httpCall address question)) result stateAfter) →
      (∀ now, later state now → (after none).Sound step later ok byJob now) →
      (∀ now answer response, later state now →
        (⟨httpCall address question, .answered answer⟩ : Called) ∈ now.calls →
        readAnswer question.method answer = some response →
        (after (some response)).Sound step later ok byJob now) →
      (Procedure.askHttpOnce address question after).Sound step later ok byJob state := by
    intro state after starts none some
    unfold Procedure.askHttpOnce
    split
    · refine Procedure.sound_ask trans moves numbered _ _ starts finishOk
        (fun now isLater => none now isLater) fun now answer isLater made => ?_
      show (after (readAnswer question.method answer)).Sound step later ok byJob now
      cases read : readAnswer question.method answer with
      | none => exact none now isLater
      | some response => exact some now answer response isLater made read
    · exact none state (refl state)
  unfold Procedure.askHttp
  refine once state _ startOk (fun now isLater => ?_) answered
  show (if question.Idempotent then Procedure.askHttpOnce address question next
    else next none).Sound step later ok byJob now
  split
  · exact once now next
      (fun now' result stateAfter isThen acts =>
        startOk now' result stateAfter (trans _ _ _ isLater isThen) acts)
      (fun now' isThen => unanswered now' (trans _ _ _ isLater isThen))
      (fun now' answer response isThen made read =>
        answered now' answer response (trans _ _ _ isLater isThen) made read)
  · exact unanswered now isLater

end calls

variable {initial : State}
  {procedure : Request → Procedure (CallAction Action) (CallResult Result)}
  {work : Job → Procedure (CallAction Action) (CallResult Result)}
  {trace : List (TraceItem (App.withJobs initial step procedure work))}
  {state : WithCalls (WithJobs State Job (CallResult Result))}
  {pending : (App.withJobs initial step procedure work).Pending}

/-- If each step that is `ok` keeps `inv` and moves to a `later` state, and the procedures of requests and of
jobs take only steps that are `ok`, then `inv` holds in every run, of what has happened, the state and the
calls. `seen` is for the HTTP events, `acted` for the actions of requests, `worked` for those of jobs, and
`began` for the start of a job. -/
theorem App.Run.sound_trace
    {inv : List (TraceItem (App.withJobs initial step procedure work)) → WithCalls State → Prop}
    (refl : ∀ state, later state state)
    (trans : ∀ first second third, later first second → later second third → later first third)
    (moves : ∀ byJob stateBefore action result stateAfter,
      CallStep step stateBefore action result stateAfter →
      ok byJob stateBefore action result stateAfter → later stateBefore stateAfter)
    (start : inv [] ⟨initial, []⟩)
    (seen : ∀ trace state event, inv trace state → inv (trace ++ [.http event]) state)
    (acted : ∀ trace (before : WithCalls (WithJobs State Job (CallResult Result))) requestId action
      result stateAfter, inv trace before.withoutJobs →
      CallStep step before.withoutJobs action result stateAfter →
      ok false before.withoutJobs action result stateAfter →
      inv (trace ++ [.action requestId action result before]) stateAfter)
    (worked : ∀ trace stateBefore action result stateAfter before after, inv trace stateBefore →
      CallStep step stateBefore action result stateAfter →
      ok true stateBefore action result stateAfter →
      inv (trace ++ [.environment before after]) stateAfter)
    (began : ∀ trace state before after, inv trace state →
      inv (trace ++ [.environment before after]) state)
    (requests : ∀ request state, (procedure request).Sound step later ok false state)
    (jobs : ∀ job state, (work job).Sound step later ok true state)
    (run : (App.withJobs initial step procedure work).Run trace state pending) :
    inv trace state.withoutJobs := by
  suffices all : inv trace state.withoutJobs ∧
      (∀ (requestId : ReqId) (left : Procedure (CallAction Action) (CallResult Result)),
        pending requestId = some left → left.Sound step later ok false state.withoutJobs) ∧
      ∀ (number : Nat) (job : Job) (results : List (CallResult Result))
        (left : Procedure (CallAction Action) (CallResult Result)),
        state.value.jobs[number]? = some (job, results) → (work job).after results = some left →
        left.Sound step later ok true state.withoutJobs from all.1
  induction run with
  | start =>
    exact ⟨start, fun _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h)⟩
  | requestArrives requestId request _ ih =>
    refine ⟨seen _ _ _ ih.1, fun otherId left isLeft => ?_, ih.2.2⟩
    unfold App.Pending.set at isLeft
    split at isLeft
    · cases isLeft; exact requests request _
    · exact ih.2.1 otherId left isLeft
  | @actionHappens _ stateBefore stateAfter _ requestId action next result _ isPending acts ih =>
    obtain ⟨acts, sameJobs⟩ := CallStep.withoutJobs acts
    obtain ⟨isOk, rest⟩ := ih.2.1 requestId _ isPending _ (refl _) result _ acts
    have moved := moves _ _ _ _ _ acts isOk
    refine ⟨acted _ _ _ _ _ _ ih.1 acts isOk, fun otherId left isLeft => ?_,
      fun number job results left here isLeft => ?_⟩
    · unfold App.Pending.set at isLeft
      split at isLeft
      · cases isLeft; exact rest
      · exact (ih.2.1 otherId left isLeft).mono trans moved
    · rw [sameJobs] at here
      exact (ih.2.2 number job results left here isLeft).mono trans moved
  | responseLeaves _ _ ih =>
    refine ⟨seen _ _ _ ih.1, fun otherId left isLeft => ?_, ih.2.2⟩
    unfold App.Pending.set at isLeft
    split at isLeft
    · cases isLeft
    · exact ih.2.1 otherId left isLeft
  | refusedArrives _ _ _ ih => exact ⟨seen _ _ _ ih.1, ih.2⟩
  | refusalLeaves _ _ ih => exact ⟨seen _ _ _ ih.1, ih.2⟩
  | environmentActs _ change ih =>
    cases change with
    | @starts value jobsBefore calls job =>
      refine ⟨began _ _ _ _ ih.1, ih.2.1, fun number other results left here isLeft => ?_⟩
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
      have moved := moves _ _ _ _ _ acts isOk
      refine ⟨worked _ _ _ _ _ _ _ ih.1 acts isOk,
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

/-- `App.Run.sound_trace`, for an `inv` of the state and the calls alone. -/
theorem App.Run.sound {inv : WithCalls State → Prop}
    (refl : ∀ state, later state state)
    (trans : ∀ first second third, later first second → later second third → later first third)
    (moves : ∀ byJob stateBefore action result stateAfter,
      CallStep step stateBefore action result stateAfter →
      ok byJob stateBefore action result stateAfter → later stateBefore stateAfter)
    (start : inv ⟨initial, []⟩)
    (keeps : ∀ byJob stateBefore action result stateAfter, inv stateBefore →
      CallStep step stateBefore action result stateAfter →
      ok byJob stateBefore action result stateAfter → inv stateAfter)
    (requests : ∀ request state, (procedure request).Sound step later ok false state)
    (jobs : ∀ job state, (work job).Sound step later ok true state)
    (run : (App.withJobs initial step procedure work).Run trace state pending) :
    inv state.withoutJobs :=
  App.Run.sound_trace (inv := fun _ state => inv state) refl trans moves start
    (fun _ _ _ holds => holds) (fun _ _ _ _ _ _ holds acts isOk => keeps _ _ _ _ _ holds acts isOk)
    (fun _ _ _ _ _ _ _ holds acts isOk => keeps _ _ _ _ _ holds acts isOk)
    (fun _ _ _ _ holds => holds) requests jobs run

end sound

end Wandler
