/-
What holds for every model with jobs (`App.withJobs`, `Wandler/App/Jobs.lean`).

In a run of such a model, a request takes its actions as the items `.action` of the trace, and a job
takes its actions as changes of the state without a request. The facts here are about whoever takes
an action (`Actor`), a request or a job, so a proof about a model with jobs need not say everything
twice. `PerformedBy work trace actor action result` says that `actor` performed `action` and got
`result`. For a request it is `Performed`.

* `App.Run.at_action_by`: whoever acts is a request that had arrived or a job that had been started,
  and goes on with its own procedure, after the results of its own earlier actions.
* `App.Run.asked_by`: who goes on with an answer after `Procedure.ask call` has started a call
  `call` itself, and the answer is that of this call.
* `App.Run.started_by`, `App.Run.answered_by`, `App.Run.started_once_by`, `App.Run.caller_by`: every
  call was started by one request or by one job, and has the answer that they got. They are
  `App.Run.started`, `answered`, `started_once` and `caller` of `Wandler/App/Calls.lean`, where only
  requests call other servers.
* `App.Run.stable_by`, `App.Run.learned_by`: what no action undoes stays true, whoever acts. So
  what somebody's action makes true is true from then on.
-/
module

public import Wandler.App.Jobs

@[expose] public section

namespace Wandler

/-- Who takes an action: a request, or a job. -/
inductive Actor where
  | request (requestId : ReqId)
  | job (number : Nat)

section definitions
variable {State Action Result Job : Type}

/-- The state of the application itself and the calls made, without the jobs. -/
def WithCalls.withoutJobs (state : WithCalls (WithJobs State Job (CallResult Result))) :
    WithCalls State :=
  ⟨state.value.value, state.calls⟩

/-- Between the two states, the job `number` performed `action`, which was the next one of its
procedure, and got `result`. -/
def JobPerforms (work : Job → Procedure (CallAction Action) (CallResult Result)) (number : Nat)
    (action : CallAction Action) (result : CallResult Result)
    (stateBefore stateAfter : WithCalls (WithJobs State Job (CallResult Result))) : Prop :=
  ∃ (job : Job) (results : List (CallResult Result))
    (next : CallResult Result → Procedure (CallAction Action) (CallResult Result)),
    stateBefore.value.jobs[number]? = some (job, results) ∧
    (work job).after results = some (.perform action next) ∧
    stateAfter.value.jobs = stateBefore.value.jobs.set number (job, results ++ [result])

variable {initial : State} {step : State → Action → Result → State → Prop}
  {procedure : Request → Procedure (CallAction Action) (CallResult Result)}

/-- In this item of a trace, `actor` performed `action` in the state `stateBefore`, and got
`result`. -/
def TraceItem.IsBy (work : Job → Procedure (CallAction Action) (CallResult Result))
    (item : TraceItem (App.withJobs initial step procedure work)) (actor : Actor)
    (action : CallAction Action) (result : CallResult Result)
    (stateBefore : WithCalls (WithJobs State Job (CallResult Result))) : Prop :=
  match actor with
  | .request requestId => item = .action requestId action result stateBefore
  | .job number => ∃ stateAfter : WithCalls (WithJobs State Job (CallResult Result)),
      item = .environment stateBefore stateAfter ∧
      JobPerforms work number action result stateBefore stateAfter

/-- `actor` performed `action` at some time in the trace, and got `result`. -/
def PerformedBy (work : Job → Procedure (CallAction Action) (CallResult Result))
    (trace : List (TraceItem (App.withJobs initial step procedure work))) (actor : Actor)
    (action : CallAction Action) (result : CallResult Result) : Prop :=
  ∃ item ∈ trace, ∃ stateBefore : WithCalls (WithJobs State Job (CallResult Result)),
    item.IsBy work actor action result stateBefore

/-- After `trace`, in the state `state`, `actor` is there, and `whole` is all that it does: the
procedure of its request, or of its job. -/
inductive Actor.Does (work : Job → Procedure (CallAction Action) (CallResult Result))
    (trace : List (TraceItem (App.withJobs initial step procedure work)))
    (state : WithCalls (WithJobs State Job (CallResult Result))) :
    Actor → (whole : Procedure (CallAction Action) (CallResult Result)) → Prop
  | request {requestId : ReqId} {request : Request} :
      .req requestId request ∈ httpEvents trace →
      Actor.Does work trace state (.request requestId) (procedure request)
  | job {number : Nat} {job : Job} {results : List (CallResult Result)} :
      state.value.jobs[number]? = some (job, results) →
      Actor.Does work trace state (.job number) (work job)

end definitions

/-! ## One step -/

section step
variable {State Action Result Job : Type} {step : State → Action → Result → State → Prop}
  {work : Job → Procedure (CallAction Action) (CallResult Result)}
  {stateBefore stateAfter : WithCalls (WithJobs State Job (CallResult Result))}
  {action action' : CallAction Action} {result result' : CallResult Result} {number number' : Nat}

/-- An action of a request, without the jobs. -/
theorem CallStep.withoutJobs
    (acts : CallStep (withJobsStep step) stateBefore action result stateAfter) :
    CallStep step stateBefore.withoutJobs action result stateAfter.withoutJobs ∧
      stateAfter.value.jobs = stateBefore.value.jobs := by
  cases acts with
  | own acts => exact ⟨.own acts.1, acts.2⟩
  | started => exact ⟨.started, rfl⟩
  | noConnection => exact ⟨.noConnection, rfl⟩
  | answered waiting => exact ⟨.answered waiting, rfl⟩
  | noAnswer waiting => exact ⟨.noAnswer waiting, rfl⟩

/-- The same action, with any jobs. -/
theorem CallStep.withJobs {before after : WithCalls State}
    (acts : CallStep step before action result after)
    (jobs : List (Job × List (CallResult Result))) :
    CallStep (withJobsStep step) ⟨⟨before.value, jobs⟩, before.calls⟩ action result
      ⟨⟨after.value, jobs⟩, after.calls⟩ := by
  cases acts with
  | own acts => exact .own ⟨acts, rfl⟩
  | started => exact .started
  | noConnection => exact .noConnection
  | answered waiting => exact .answered waiting
  | noAnswer waiting => exact .noAnswer waiting

/-- One change of the state is an action of one job. -/
theorem JobPerforms.unique (performs : JobPerforms work number action result stateBefore stateAfter)
    (performs' : JobPerforms work number' action' result' stateBefore stateAfter) :
    number = number' ∧ action = action' ∧ result = result' := by
  obtain ⟨job, results, next, here, left, after⟩ := performs
  obtain ⟨job', results', next', here', left', after'⟩ := performs'
  have inside := (List.getElem?_eq_some_iff.1 here).1
  have same : number = number' := by
    refine Decidable.byContradiction fun other => ?_
    have changed := congrArg (·[number]?) (after.symm.trans after')
    simp only [List.getElem?_set_self inside, List.getElem?_set_ne (Ne.symm other), here,
      Option.some.injEq, Prod.mk.injEq, true_and] at changed
    simp at changed
  subst same
  rw [here] at here'
  cases here'
  rw [left] at left'
  cases left'
  have changed := congrArg (·[number]?) (after.symm.trans after')
  simp only [List.getElem?_set_self inside, Option.some.injEq, Prod.mk.injEq, true_and,
    List.append_cancel_left_eq, List.cons.injEq, and_true] at changed
  exact ⟨rfl, rfl, changed⟩

/-- A change of the state that is an action of a job is allowed by `step`. -/
theorem JobActs.performs (acts : JobActs step work stateBefore stateAfter)
    (performs : JobPerforms work number action result stateBefore stateAfter) :
    CallStep step stateBefore.withoutJobs action result stateAfter.withoutJobs := by
  cases acts with
  | starts job =>
    obtain ⟨_, _, _, _, _, after⟩ := performs
    have lengths := congrArg List.length after
    simp at lengths
  | acts here left acts =>
    obtain ⟨-, rfl, rfl⟩ := JobPerforms.unique performs ⟨_, _, _, here, left, rfl⟩
    exact acts

/-- Without a request, a job is started or a job acts. -/
theorem JobActs.cases (acts : JobActs step work stateBefore stateAfter) :
    (∃ job : Job, stateAfter = ⟨⟨stateBefore.value.value,
      stateBefore.value.jobs ++ [(job, [])]⟩, stateBefore.calls⟩) ∨
    ∃ (number : Nat) (action : CallAction Action) (result : CallResult Result),
      JobPerforms work number action result stateBefore stateAfter := by
  cases acts with
  | starts job => exact .inl ⟨job, rfl⟩
  | acts here left _ => exact .inr ⟨_, _, _, _, _, _, here, left, rfl⟩

/-- A call that was made stays the same call. -/
theorem CallStep.keeps_call {before after : WithCalls State} {call : Call}
    (acts : CallStep step before action result after)
    (here : ∃ status : CallStatus, before.calls[number]? = some ⟨call, status⟩) :
    ∃ status : CallStatus, after.calls[number]? = some ⟨call, status⟩ := by
  obtain ⟨status, here⟩ := here
  cases acts with
  | own _ | noConnection => exact ⟨status, here⟩
  | started => exact ⟨status, by
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 here).1]; exact here⟩
  | @answered _ _ other _ _ waiting | @noAnswer _ _ other _ waiting =>
    by_cases same : other = number
    · subst same
      rw [waiting] at here
      cases here
      exact ⟨_, by rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 waiting).1]⟩
    · exact ⟨status, by rw [List.getElem?_set_ne same]; exact here⟩

/-- An answer stays. -/
theorem CallStep.keeps_answer {before after : WithCalls State} {call : Call} {answer : Bytes}
    (acts : CallStep step before action result after)
    (here : before.calls[number]? = some ⟨call, .answered answer⟩) :
    after.calls[number]? = some ⟨call, .answered answer⟩ := by
  cases acts with
  | own _ | noConnection => exact here
  | started => rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 here).1]; exact here
  | @answered _ _ other _ _ waiting | @noAnswer _ _ other _ waiting =>
    by_cases same : other = number
    · subst same
      rw [waiting] at here
      cases here
    · rw [List.getElem?_set_ne same]; exact here

end step

/-! ## Runs -/

section runs
variable {State Action Result Job : Type} {initial : State}
  {step : State → Action → Result → State → Prop}
  {procedure : Request → Procedure (CallAction Action) (CallResult Result)}
  {work : Job → Procedure (CallAction Action) (CallResult Result)}
  {trace trace' : List (TraceItem (App.withJobs initial step procedure work))}
  {item : TraceItem (App.withJobs initial step procedure work)}
  {state stateBefore : WithCalls (WithJobs State Job (CallResult Result))}
  {pending : (App.withJobs initial step procedure work).Pending}
  {actor actor' : Actor} {action : CallAction Action} {result : CallResult Result}

theorem PerformedBy.append (performed : PerformedBy work trace actor action result)
    (trace' : List (TraceItem (App.withJobs initial step procedure work))) :
    PerformedBy work (trace ++ trace') actor action result :=
  let ⟨item, here, acts⟩ := performed
  ⟨item, List.mem_append_left _ here, acts⟩

/-- For a request, `PerformedBy` is `Performed`. -/
theorem performedBy_request {requestId : ReqId} :
    PerformedBy work trace (.request requestId) action result ↔
      Performed trace requestId action result :=
  ⟨fun ⟨_, here, stateBefore, same⟩ => ⟨stateBefore, same ▸ here⟩,
    fun ⟨stateBefore, here⟩ => ⟨_, here, stateBefore, rfl⟩⟩

/-- What an item does to the state, without the jobs: nothing, or it is an action of somebody. -/
theorem App.Run.last_item
    (run : (App.withJobs initial step procedure work).Run (trace ++ [item]) state pending) :
    ∃ stateBefore pendingBefore,
      (App.withJobs initial step procedure work).Run trace stateBefore pendingBefore ∧
      ((state.withoutJobs = stateBefore.withoutJobs ∧
          ∀ actor action result before, ¬ item.IsBy work actor action result before) ∨
        ∃ (actor : Actor) (action : CallAction Action) (result : CallResult Result),
          item.IsBy work actor action result stateBefore ∧
          CallStep step stateBefore.withoutJobs action result state.withoutJobs) := by
  obtain ⟨stateBefore, pendingBefore, before, moves⟩ := run.snoc
  refine ⟨stateBefore, pendingBefore, before, ?_⟩
  cases item with
  | http event =>
    cases moves
    refine .inl ⟨rfl, fun actor _ _ _ acts => ?_⟩
    cases actor with
    | request _ => cases acts
    | job _ => obtain ⟨_, same, -⟩ := acts; cases same
  | action requestId action result _ =>
    obtain ⟨rfl, acts⟩ := moves
    exact .inr ⟨.request requestId, action, result, rfl, acts.withoutJobs.1⟩
  | environment _ _ =>
    obtain ⟨rfl, rfl, acts⟩ := moves
    rcases JobActs.cases acts with ⟨job, rfl⟩ | ⟨number, action, result, performs⟩
    · refine .inl ⟨rfl, fun actor _ _ _ acts => ?_⟩
      cases actor with
      | request _ => cases acts
      | job _ =>
        obtain ⟨_, same, _, _, _, _, _, after⟩ := acts
        cases same
        have lengths := congrArg List.length after
        simp at lengths
    · exact .inr ⟨.job number, action, result, ⟨_, rfl, performs⟩, JobActs.performs acts performs⟩

/-- An item is an action of one request or job. -/
theorem TraceItem.IsBy.unique {action' : CallAction Action} {result' : CallResult Result}
    {stateBefore' : WithCalls (WithJobs State Job (CallResult Result))}
    (acts : item.IsBy work actor action result stateBefore)
    (acts' : item.IsBy work actor' action' result' stateBefore') :
    actor = actor' ∧ action = action' ∧ result = result' ∧ stateBefore = stateBefore' := by
  cases actor <;> cases actor'
  · cases acts.symm.trans acts'
    exact ⟨rfl, rfl, rfl, rfl⟩
  · obtain ⟨_, same, -⟩ := acts'
    cases acts.symm.trans same
  · obtain ⟨_, same, -⟩ := acts
    cases acts'.symm.trans same
  · obtain ⟨_, rfl, performs⟩ := acts
    obtain ⟨_, same, performs'⟩ := acts'
    cases same
    obtain ⟨rfl, rfl, rfl⟩ := performs.unique performs'
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- What no action undoes stays true, whoever acts. To start a job changes nothing that is said
here. -/
theorem App.Run.stable_by (Q : WithCalls State → Prop)
    (keep : ∀ before action result after, CallStep step before action result after →
      Q before → Q after)
    (here : ∀ state pending, (App.withJobs initial step procedure work).Run trace state pending →
      Q state.withoutJobs)
    (run : (App.withJobs initial step procedure work).Run (trace ++ trace') state pending) :
    Q state.withoutJobs := by
  induction trace' using snocInduction generalizing state pending with
  | nil => rw [List.append_nil] at run; exact here _ _ run
  | snoc _ _ ih =>
    rw [← List.append_assoc] at run
    obtain ⟨_, _, before, ⟨same, -⟩ | ⟨_, _, _, -, acts⟩⟩ := run.last_item
    · rw [same]; exact ih before
    · exact keep _ _ _ _ acts (ih before)

/-- **What somebody's action makes true, and no action undoes, is true** from then on. -/
theorem App.Run.learned_by (Q : WithCalls State → Prop)
    (keep : ∀ before action result after, CallStep step before action result after →
      Q before → Q after)
    (learn : ∀ before after, CallStep step before action result after → Q after)
    (performed : PerformedBy work trace actor action result)
    (run : (App.withJobs initial step procedure work).Run trace state pending) :
    Q state.withoutJobs := by
  obtain ⟨item, here, stateBefore, acts⟩ := performed
  obtain ⟨first, later, rfl⟩ := List.append_of_mem here
  rw [List.append_cons] at run
  refine App.Run.stable_by Q keep (fun _ _ run => ?_) run
  obtain ⟨_, _, _, ⟨-, nobody⟩ | ⟨_, _, _, acts', step⟩⟩ := run.last_item
  · exact absurd acts (nobody _ _ _ _)
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := acts.unique acts'
    exact learn _ _ step

/-- What is left of a job that was started is left of its own procedure, after the results of its
own actions. -/
theorem App.Run.job_follows
    (run : (App.withJobs initial step procedure work).Run trace state pending) {number : Nat}
    {job : Job} {results : List (CallResult Result)}
    (here : state.value.jobs[number]? = some (job, results)) :
    ∃ left : Procedure (CallAction Action) (CallResult Result),
      (work job).after results = some left ∧
      (work job).Follows (PerformedBy work trace (.job number)) left := by
  induction trace using snocInduction generalizing state pending results with
  | nil =>
    generalize isEmpty : ([] : List (TraceItem (App.withJobs initial step procedure work))) = trace
      at run
    cases run with
    | start => cases here
    | _ => simp at isEmpty
  | snoc trace item ih =>
    obtain ⟨before, _, runBefore, moves⟩ := run.snoc
    have earlier (here : before.value.jobs[number]? = some (job, results)) :
        ∃ left : Procedure (CallAction Action) (CallResult Result),
          (work job).after results = some left ∧
          (work job).Follows (PerformedBy work (trace ++ [item]) (.job number)) left :=
      let ⟨left, isLeft, follows⟩ := ih runBefore here
      ⟨left, isLeft, follows.mono fun _ _ performed => performed.append _⟩
    cases item with
    | http _ => cases moves; exact earlier here
    | action _ _ _ _ =>
      obtain ⟨rfl, acts⟩ := moves
      rw [acts.withoutJobs.2] at here
      exact earlier here
    | environment before _ =>
      obtain ⟨rfl, rfl, acts⟩ := moves
      rcases JobActs.cases acts with ⟨started, rfl⟩ | ⟨other, action, result, performs⟩
      · rcases Nat.lt_or_ge number before.value.jobs.length with inside | outside
        · rw [List.getElem?_append_left inside] at here
          exact earlier here
        · rw [List.getElem?_append_right outside] at here
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.1 (List.mem_of_getElem? here))
          exact ⟨_, Procedure.after_nil _, .start⟩
      · have performed := performs
        obtain ⟨job', results', next, here', left, after⟩ := performs
        rw [after] at here
        by_cases same : other = number
        · subst same
          rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 here').1] at here
          cases here
          obtain ⟨_, isLeft, follows⟩ := ih runBefore here'
          cases left.symm.trans isLeft
          exact ⟨_, Procedure.after_snoc _ left,
            (follows.mono fun _ _ performed => performed.append _).perform
              ⟨_, List.mem_append_right _ (List.mem_singleton.2 rfl), before, _, rfl, performed⟩⟩
        · rw [List.getElem?_set_ne same] at here
          exact earlier here

/-- **Where somebody acted.** It was a request that had arrived, or a job that had been started. The
action was the next one of its own procedure, after the results of its own earlier actions, and
`step` allowed it in the state before. -/
theorem App.Run.at_action_by
    (run : (App.withJobs initial step procedure work).Run (trace ++ item :: trace') state pending)
    (acts : item.IsBy work actor action result stateBefore) :
    ∃ (pendingBefore : (App.withJobs initial step procedure work).Pending)
      (stateAfter : WithCalls State)
      (whole : Procedure (CallAction Action) (CallResult Result))
      (next : CallResult Result → Procedure (CallAction Action) (CallResult Result)),
      (App.withJobs initial step procedure work).Run trace stateBefore pendingBefore ∧
      actor.Does work trace stateBefore whole ∧
      whole.Follows (PerformedBy work trace actor) (.perform action next) ∧
      CallStep step stateBefore.withoutJobs action result stateAfter := by
  cases actor with
  | request requestId =>
    cases acts
    obtain ⟨_, _, next, before, left, acts⟩ := run.at_action
    obtain ⟨request, arrived, follows⟩ := before.pending_follows left
    exact ⟨_, _, _, next, before, .request arrived,
      follows.mono fun _ _ => performedBy_request.2, acts.withoutJobs.1⟩
  | job number =>
    obtain ⟨stateAfter, rfl, performs⟩ := acts
    rw [List.append_cons] at run
    obtain ⟨_, _, run⟩ := run.prefix
    obtain ⟨_, pendingBefore, before, rfl, rfl, acts⟩ := run.snoc
    have allowed := JobActs.performs acts performs
    obtain ⟨job, results, next, here, left, -⟩ := performs
    obtain ⟨_, isLeft, follows⟩ := before.job_follows here
    cases left.symm.trans isLeft
    exact ⟨pendingBefore, _, _, next, before, .job here, follows, allowed⟩

/-! ## Calls -/

variable {call call' : Call} {number : Nat}

/-- The number that somebody got for a call is that of the call, whatever became of it. -/
theorem App.Run.started_by
    (run : (App.withJobs initial step procedure work).Run trace state pending)
    (performed : PerformedBy work trace actor (.start call) (.started number)) :
    ∃ status : CallStatus, state.calls[number]? = some ⟨call, status⟩ := by
  refine App.Run.learned_by (fun state : WithCalls State => ∃ status : CallStatus,
    state.calls[number]? = some ⟨call, status⟩) (fun _ _ _ _ => CallStep.keeps_call) ?_
    performed run
  rintro _ _ ⟨⟩
  exact ⟨.waiting, by simp⟩

/-- The answer that somebody got is that of the call. -/
theorem App.Run.answered_by
    (run : (App.withJobs initial step procedure work).Run trace state pending) {answer : Bytes}
    (performed : PerformedBy work trace actor (.finish number) (.answered answer)) :
    ∃ call : Call, state.calls[number]? = some ⟨call, .answered answer⟩ := by
  refine App.Run.learned_by (fun state : WithCalls State => ∃ call : Call,
    state.calls[number]? = some ⟨call, .answered answer⟩)
    (fun _ _ _ _ acts => Exists.imp fun _ => CallStep.keeps_answer acts) ?_ performed run
  rintro _ _ ⟨⟩
  next waiting =>
  exact ⟨_, by rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 waiting).1]⟩

/-- Nobody has the call of somebody else: one request or one job started it. -/
theorem App.Run.started_once_by
    (run : (App.withJobs initial step procedure work).Run trace state pending)
    (performed : PerformedBy work trace actor (.start call) (.started number))
    (performed' : PerformedBy work trace actor' (.start call') (.started number)) :
    actor = actor' := by
  induction trace using snocInduction generalizing state pending with
  | nil => obtain ⟨_, here, -⟩ := performed; cases here
  | snoc trace item ih =>
    obtain ⟨before, _, runBefore, moves⟩ := run.last_item
    -- the last item of the trace starts a call whose number no call had before
    have fresh {first second : Actor} {call call' : Call}
        {stateBefore : WithCalls (WithJobs State Job (CallResult Result))}
        (earlier : PerformedBy work trace first (.start call) (.started number))
        (acts : item.IsBy work second (.start call') (.started number) stateBefore) : False := by
      obtain ⟨_, here⟩ := runBefore.started_by earlier
      rcases moves with ⟨-, nobody⟩ | ⟨_, _, _, acts', step⟩
      · exact nobody _ _ _ _ acts
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := acts.unique acts'
        generalize state.withoutJobs = after at step
        cases step
        simp at here
    obtain ⟨one, here, stateOne, acts⟩ := performed
    obtain ⟨two, here', stateTwo, acts'⟩ := performed'
    rcases List.mem_append.1 here with here | here <;>
      rcases List.mem_append.1 here' with here' | here'
    · exact ih runBefore ⟨one, here, stateOne, acts⟩ ⟨two, here', stateTwo, acts'⟩
    · cases List.mem_singleton.1 here'
      exact (fresh ⟨one, here, stateOne, acts⟩ acts').elim
    · cases List.mem_singleton.1 here
      exact (fresh ⟨two, here', stateTwo, acts'⟩ acts).elim
    · cases List.mem_singleton.1 here
      cases List.mem_singleton.1 here'
      exact (acts.unique acts').1

/-- Every call was started by a request that had arrived, or by a job. -/
theorem App.Run.caller_by
    (run : (App.withJobs initial step procedure work).Run trace state pending)
    {called : Called} (made : called ∈ state.calls) :
    ∃ (actor : Actor) (number : Nat),
      PerformedBy work trace actor (.start called.call) (.started number) := by
  induction trace using snocInduction generalizing state pending called with
  | nil =>
    generalize isEmpty : ([] : List (TraceItem (App.withJobs initial step procedure work))) = trace
      at run
    cases run with
    | start => cases made
    | _ => simp at isEmpty
  | snoc trace item ih =>
    obtain ⟨before, _, run, moves⟩ := run.last_item
    have earlier {called' : Called} (made' : called' ∈ before.calls)
        (same : called'.call = called.call) : ∃ (actor : Actor) (number : Nat),
          PerformedBy work (trace ++ [item]) actor (.start called.call) (.started number) :=
      let ⟨actor, number, performed⟩ := ih run made'
      ⟨actor, number, same ▸ performed.append _⟩
    change called ∈ state.withoutJobs.calls at made
    rcases moves with ⟨same, -⟩ | ⟨actor, action, result, acts, step⟩
    · rw [same] at made
      exact earlier made rfl
    generalize state.withoutJobs = after at step made
    cases step with
    | own _ | noConnection => exact earlier made rfl
    | started =>
      rcases List.mem_append.1 made with made | made
      · exact earlier made rfl
      · cases List.mem_singleton.1 made
        exact ⟨actor, _, item, List.mem_append_right _ (List.mem_singleton.2 rfl), before, acts⟩
    | answered waiting | noAnswer waiting =>
      rcases List.mem_or_eq_of_mem_set made with made | rfl
      · exact earlier made rfl
      · exact earlier (List.mem_of_getElem? waiting) rfl

/-- **Where somebody is that made a call** with `Procedure.ask`: it has not started the call, or it
waits for the answer, or it goes on with the answer to the call that it started itself, or it goes
on without an answer. -/
theorem App.Run.asked_by
    (run : (App.withJobs initial step procedure work).Run trace state pending)
    {next : Option Bytes → Procedure (CallAction Action) (CallResult Result)}
    {left : Procedure (CallAction Action) (CallResult Result)}
    (follows : (Procedure.ask call next).Follows (PerformedBy work trace actor) left) :
    left = .ask call next ∨
    (∃ number : Nat, PerformedBy work trace actor (.start call) (.started number) ∧
      left = .await number next) ∨
    (∃ (number : Nat) (answer : Bytes),
      PerformedBy work trace actor (.start call) (.started number) ∧
      state.calls[number]? = some ⟨call, .answered answer⟩ ∧
      (next (some answer)).Follows (PerformedBy work trace actor) left) ∨
    (next none).Follows (PerformedBy work trace actor) left := by
  rcases Procedure.Follows.head follows with same | ⟨result, started, rest⟩
  · exact .inl same
  cases result with
  | started number =>
    rcases Procedure.Follows.head rest with same | ⟨result, finished, rest⟩
    · exact .inr (.inl ⟨number, started, same⟩)
    cases result with
    | answered answer =>
      obtain ⟨status, here⟩ := run.started_by started
      obtain ⟨call', here'⟩ := run.answered_by finished
      rw [here] at here'
      cases here'
      exact .inr (.inr (.inl ⟨number, answer, started, here, rest⟩))
    | _ => exact .inr (.inr (.inr rest))
  | _ => exact .inr (.inr (.inr rest))

end runs

end Wandler
