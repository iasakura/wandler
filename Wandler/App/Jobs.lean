/-
Models of applications that also work without a request.

A job is what a server does by itself: it sends the messages that it has stored, or tidies up. No
request starts it, and it has no response. In a model, a job is a procedure, as the work of a
request is: actions of the application itself, and calls of other servers. The server may start a
job at any time, and a job that it has started takes its actions one at a time, between the actions
of requests and of other jobs.

`App.withJobs initial step procedure work` is the model of such an application, where `work job` is
what the job `job` does. Its state has, next to the state of the application itself and the calls
made, the jobs that were started, each with the results of its actions so far: what is left of a
job is computed from these (`Procedure.after`). A step of a job is a change of the state without a
request (`JobActs`), so a run of the model is an `App.Run` as before, with the same HTTP history,
and the calls of jobs are among the calls of the state, which `App.ProducesWithCalls` compares
with the connections that the program opened.

What a job does when it ends is not in the model: the response at the end of its procedure is not
used. A job that a crash interrupts takes no more actions, which the model allows of any job.
-/
module

public import Wandler.App.Calls

@[expose] public section

namespace Wandler

/-! ## What is left of a procedure -/

/-- What is left of `procedure` after actions with these results, if it takes so many. -/
def Procedure.after {Action Result : Type} :
    Procedure Action Result → List Result → Option (Procedure Action Result)
  | procedure, [] => some procedure
  | .perform _ next, result :: results => (next result).after results
  | .respond _, _ :: _ => none

theorem Procedure.after_nil {Action Result : Type} (procedure : Procedure Action Result) :
    procedure.after [] = some procedure := by
  cases procedure <;> rfl

theorem Procedure.after_snoc {Action Result : Type} {procedure : Procedure Action Result}
    {results : List Result} {action : Action} {next : Result → Procedure Action Result}
    (result : Result) (left : procedure.after results = some (.perform action next)) :
    procedure.after (results ++ [result]) = some (next result) := by
  induction results generalizing procedure with
  | nil =>
    rw [Procedure.after_nil] at left
    cases left
    simp [Procedure.after, Procedure.after_nil]
  | cons first rest ih =>
    cases procedure with
    | respond response => simp [Procedure.after] at left
    | perform action' next' =>
      simp only [List.cons_append, Procedure.after] at left ⊢
      exact ih left

theorem Procedure.AllActions.after {Action Result : Type} {allowed : Action → Prop}
    {procedure left : Procedure Action Result} (ok : procedure.AllActions allowed)
    {results : List Result} (isLeft : procedure.after results = some left) :
    left.AllActions allowed := by
  induction results generalizing procedure with
  | nil =>
    rw [Procedure.after_nil] at isLeft
    cases isLeft
    exact ok
  | cons first rest ih =>
    cases procedure with
    | respond response => simp [Procedure.after] at isLeft
    | perform action next => exact ih (ok.2 first) isLeft

/-- The end of a job. A procedure ends with a response, and that of a job is not used. -/
def Procedure.done {Action Result : Type} : Procedure Action Result :=
  .respond { status := 200, body := [] }

/-- Take the action `action` of the application itself, and go on with its result. -/
def Procedure.act {Action Result : Type} (action : Action)
    (next : (result : Result) → Procedure (CallAction Action) (CallResult Result)) :
    Procedure (CallAction Action) (CallResult Result) :=
  .perform (.own action) fun
    | .own result => next result
    | _ => .done

/-! ## Models -/

/-- The state of an application, and the jobs that it has started, the first one first: for each,
which job it is, and the results of its actions so far. -/
structure WithJobs (State Job Result : Type) where
  value : State
  jobs : List (Job × List Result)

section model
variable {State Action Result Job : Type}

/-- What an action of the application itself does to a state with jobs: what `step` says, to the
state of the application itself. It sees nothing of the jobs. -/
def withJobsStep (step : (stateBefore : State) → (action : Action) → (result : Result) →
      (stateAfter : State) → Prop)
    (stateBefore : WithJobs State Job (CallResult Result)) (action : Action) (result : Result)
    (stateAfter : WithJobs State Job (CallResult Result)) : Prop :=
  step stateBefore.value action result stateAfter.value ∧ stateAfter.jobs = stateBefore.jobs

/-- What the server does without a request, where `work job` is what the job `job` does. -/
inductive JobActs
    (step : (stateBefore : State) → (action : Action) → (result : Result) →
      (stateAfter : State) → Prop)
    (work : (job : Job) → Procedure (CallAction Action) (CallResult Result)) :
    (stateBefore : WithCalls (WithJobs State Job (CallResult Result))) →
    (stateAfter : WithCalls (WithJobs State Job (CallResult Result))) → Prop
  /-- The server starts the job `job`. Its number is the number of jobs started before. -/
  | starts {value : State} {jobs : List (Job × List (CallResult Result))} {calls : List Called}
      (job : Job) :
      JobActs step work ⟨⟨value, jobs⟩, calls⟩ ⟨⟨value, jobs ++ [(job, [])]⟩, calls⟩
  /-- The job `number` takes its next action, `action`, as a request would: an action of the
  application itself, the start of a call, or its end. -/
  | acts {value valueAfter : State} {jobs : List (Job × List (CallResult Result))}
      {calls callsAfter : List Called} {number : Nat} {job : Job}
      {results : List (CallResult Result)} {action : CallAction Action}
      {next : CallResult Result → Procedure (CallAction Action) (CallResult Result)}
      {result : CallResult Result} :
      jobs[number]? = some (job, results) →
      (work job).after results = some (.perform action next) →
      CallStep step ⟨value, calls⟩ action result ⟨valueAfter, callsAfter⟩ →
      JobActs step work ⟨⟨value, jobs⟩, calls⟩
        ⟨⟨valueAfter, jobs.set number (job, results ++ [result])⟩, callsAfter⟩

/-- A model whose server also works without a request. `step` is for the actions of the application
itself, `procedure` is what a request does, and `work` is what each job does. Requests and jobs may
call other servers. -/
abbrev App.withJobs (initial : State)
    (step : (stateBefore : State) → (action : Action) → (result : Result) →
      (stateAfter : State) → Prop)
    (procedure : (request : Request) → Procedure (CallAction Action) (CallResult Result))
    (work : (job : Job) → Procedure (CallAction Action) (CallResult Result)) : App :=
  App.withCalls (⟨initial, []⟩ : WithJobs State Job (CallResult Result)) (withJobsStep step)
    procedure (JobActs step work)

/-! ## What holds for every model with jobs -/

/-- An action that starts only calls that are `allowed` leaves only such calls. -/
theorem CallStep.calls_allowed {Own OwnAction OwnResult : Type}
    {step : Own → OwnAction → OwnResult → Own → Prop} {allowed : Call → Prop}
    {stateBefore stateAfter : WithCalls Own} {action : CallAction OwnAction}
    {result : CallResult OwnResult} (acts : CallStep step stateBefore action result stateAfter)
    (ok : CallAction.Allowed allowed action)
    (before : ∀ called ∈ stateBefore.calls, allowed called.call) :
    ∀ called ∈ stateAfter.calls, allowed called.call := by
  cases acts with
  | own _ => exact before
  | noConnection => exact before
  | started =>
    intro called made
    rcases List.mem_append.1 made with made | made
    · exact before called made
    · cases List.mem_singleton.1 made
      exact ok
  | answered waiting | noAnswer waiting =>
    intro called made
    rcases List.mem_or_eq_of_mem_set made with made | rfl
    · exact before called made
    · exact before ⟨_, .waiting⟩ (List.mem_of_getElem? waiting)

variable {initial : State} {step : State → Action → Result → State → Prop}
  {procedure : Request → Procedure (CallAction Action) (CallResult Result)}
  {work : Job → Procedure (CallAction Action) (CallResult Result)}
  {trace : List (TraceItem (App.withJobs initial step procedure work))}
  {state : WithCalls (WithJobs State Job (CallResult Result))}
  {pending : (App.withJobs initial step procedure work).Pending}

/-- If no request and no job starts a call that is not `allowed`, every call that was made is
`allowed`: a job sends to other servers only what its procedure says. -/
theorem App.Run.calls_allowed {allowed : Call → Prop}
    (requests : ∀ request : Request,
      (procedure request).AllActions (CallAction.Allowed allowed))
    (jobs : ∀ job : Job, (work job).AllActions (CallAction.Allowed allowed))
    (run : (App.withJobs initial step procedure work).Run trace state pending)
    {called : Called} (made : called ∈ state.calls) : allowed called.call := by
  suffices both : (∀ (requestId : ReqId) (left : Procedure (CallAction Action) (CallResult Result)),
      pending requestId = some left → left.AllActions (CallAction.Allowed allowed)) ∧
      ∀ called ∈ state.calls, allowed called.call from both.2 called made
  clear made
  induction run with
  | start => exact ⟨fun _ _ h => (nomatch h), fun _ h => (nomatch h)⟩
  | requestArrives requestId request _ ih =>
    refine ⟨fun otherId left isLeft => ?_, ih.2⟩
    unfold App.Pending.set at isLeft
    split at isLeft
    · cases isLeft; exact requests request
    · exact ih.1 otherId left isLeft
  | @actionHappens _ _ _ _ requestId action next result _ isPending acts ih =>
    have ok := ih.1 requestId _ isPending
    refine ⟨fun otherId left isLeft => ?_, CallStep.calls_allowed acts ok.1 ih.2⟩
    unfold App.Pending.set at isLeft
    split at isLeft
    · cases isLeft; exact ok.2 result
    · exact ih.1 otherId left isLeft
  | responseLeaves _ _ ih =>
    refine ⟨fun otherId left isLeft => ?_, ih.2⟩
    unfold App.Pending.set at isLeft
    split at isLeft
    · cases isLeft
    · exact ih.1 otherId left isLeft
  | refusedArrives _ _ _ ih => exact ih
  | refusalLeaves _ _ ih => exact ih
  | environmentActs _ change ih =>
    refine ⟨ih.1, ?_⟩
    cases change with
    | starts job => exact ih.2
    | acts _ isLeft acts =>
      have after := CallStep.calls_allowed acts ((jobs _).after isLeft).1 ih.2
      exact after

end model

end Wandler
