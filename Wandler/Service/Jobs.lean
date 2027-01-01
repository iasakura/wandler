/-
The jobs of an application (`Wandler/App/Jobs.lean`), in proofs.

The model is `App.withJobs initial step procedure work`. It is a model with calls whose state of
the application itself has the jobs that were started, so the invariant of the calls (`callsInv`)
and the rules for requests (`Wandler/Dial/App.lean`) hold for it as they are.

A thread that runs a job has `jobLeft work names number left`: `left` is what is left to do for the
job `number`. It is for a job what `App.remaining` is for a request. The rules:

* `App.startJob`: the server starts a job, at any time. A program does this where it starts the
  thread of the job, with a `go` statement.
* `App.wp_startJobCall`, for `Dial`: the job takes the action `start` at the step that opens the
  connection. `App.wp_tryJobCall` is the same for a program that does something else if there is no
  connection, and `App.noJobCall` is for a job that does not make the call. `App.answerJobCall` and
  `App.failJobCall` take the action `finish`. Sending, receiving and closing need no action, so their
  rules are those of requests (`wp_sendCall`, `wp_receiveCall`, `wp_closeCall`).
* `App.commitOwnJob`: the job takes an action of the application itself.

Where the jobs are is kept in an invariant, `jobsInv`, with the state of the application itself and
`Keeps value`: what the application keeps with its own state `value`. A step of a job that is a
call does not touch `Keeps`.

Nothing here is lost in a crash but `jobLeft`, which a thread has. A job of a crashed run takes no
more actions, and the next run starts jobs of its own.
-/
module

public import Wandler.App.Jobs
public import Wandler.Dial.App

@[expose] public section

noncomputable section

namespace Wandler

open Perennial Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

instance withJobs_countable {State Job Result : Type} [Pos.Countable State] [Pos.Countable Job]
    [Pos.Countable Result] : Pos.Countable (WithJobs State Job Result) :=
  .ofInjective (fun s => Pos.Countable.encode (s.value, s.jobs)) fun s t h => by
    have h := Pos.encode_inj h
    cases s; cases t; cases h; rfl

/-! ## The jobs that are known, as a table -/

theorem known_start {V : Type} {known : GMap Nat V} {jobs : List V}
    (same : ∀ number : Nat, known.lookup number = jobs[number]?) (entry : V) (number : Nat) :
    (known.insert jobs.length entry).lookup number = (jobs ++ [entry])[number]? := by
  have inserted : (known.insert jobs.length entry).lookup number =
      if jobs.length = number then some entry else known.lookup number :=
    GMap.lookup_insert_eq_iff known jobs.length number entry
  rw [inserted]
  by_cases last : jobs.length = number
  · subst last; simp
  · rw [ite_eq_right last, same]
    by_cases early : number < jobs.length
    · rw [List.getElem?_append_left early]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]

theorem known_set {V : Type} {known : GMap Nat V} {jobs : List V}
    (same : ∀ number : Nat, known.lookup number = jobs[number]?) {changed : Nat} {old : V}
    (here : jobs[changed]? = some old) (entry : V) (number : Nat) :
    (known.insert changed entry).lookup number = (jobs.set changed entry)[number]? := by
  have inserted : (known.insert changed entry).lookup number =
      if changed = number then some entry else known.lookup number :=
    GMap.lookup_insert_eq_iff known changed number entry
  rw [inserted]
  by_cases this : changed = number
  · subst this
    rw [ite_eq_left rfl, List.getElem?_set_self (List.getElem?_eq_some_iff.1 here).1]
  · rw [ite_eq_right this, same, List.getElem?_set_ne this]

/-! ## The invariant -/

/-- The namespace of the invariant of the jobs. -/
def jobsN : Namespace := nroot.@"wandler.jobs"

theorem callN_sub_jobs : (↑callN : CoPset) ⊆ ⊤ ∖ ↑jobsN := by
  unfold callN jobsN; solve_ndisj

theorem appN_sub_jobs_call : (↑appN : CoPset) ⊆ (⊤ ∖ ↑jobsN) ∖ ↑callN := by
  unfold appN jobsN callN; solve_ndisj

theorem jobsN_sub_call : (↑jobsN : CoPset) ⊆ ⊤ ∖ ↑callN := by
  unfold callN jobsN; solve_ndisj

theorem appN_sub_call_jobs : (↑appN : CoPset) ⊆ (⊤ ∖ ↑callN) ∖ ↑jobsN := by
  unfold appN jobsN callN; solve_ndisj

/-- The names of the ghost state of the jobs, next to those of the calls. -/
structure JobNames where
  calls : CallNames
  /-- The jobs that were started, by their numbers. -/
  jobs : GName

section jobs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt dialExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable {State Action Job Result : Type} [Pos.Countable State] [Pos.Countable Result]
  [Pos.Countable Job]
variable {initial : State} {step : State → Action → Result → State → Prop}
  {procedure : Request → Procedure (CallAction Action) (CallResult Result)}
variable (work : Job → Procedure (CallAction Action) (CallResult Result))
variable (names : JobNames)

/-- `left` is left to do for the job `number`. -/
def jobLeft (number : Nat) (left : Procedure (CallAction Action) (CallResult Result)) :
    IProp GF :=
  iprop(∃ (job : Job) (results : List (CallResult Result)),
    number ↪[names.jobs] (job, results) ∗ ⌜(work job).after results = some left⌝)

variable (Job Result) in
/-- What the invariant of the jobs holds: the application itself is in the state `value`, it has
started `jobs`, each of which has what is known of it, and `Keeps value` is what the application
keeps with its own state. -/
def jobsBody (Keeps : State → IProp GF) : IProp GF :=
  iprop(∃ (value : State) (jobs : List (Job × List (CallResult Result)))
      (known : GMap Nat (Job × List (CallResult Result))),
    ownState names.calls (⟨value, jobs⟩ : WithJobs State Job (CallResult Result)) ∗
    ghostMapAuth names.jobs 1 known ∗
    ⌜∀ number : Nat, known.lookup number = jobs[number]?⌝ ∗
    Keeps value)

instance jobsBody_timeless (Keeps : State → IProp GF) [∀ value, Timeless (Keeps value)] :
    Timeless (jobsBody (GF := GF) Job Result names Keeps) := by
  unfold jobsBody ownState; infer_instance

variable (Job Result) in
/-- At any moment, the jobs of the model are those that threads of the program have started, and the
application keeps its own state as `Keeps` says. -/
def jobsInv (Keeps : State → IProp GF) : IProp GF :=
  inv jobsN (jobsBody Job Result names Keeps)

instance jobsInv_persistent (Keeps : State → IProp GF) :
    Persistent (jobsInv (GF := GF) Job Result names Keeps) := by
  unfold jobsInv; infer_instance

omit [HasExt tcpExt] [HasExt dialExt] in
/-- When the server first starts, no job was started, and the application itself is in its initial
state. What it keeps with that state may name the jobs, so it is given for any names. -/
theorem jobsInv_alloc (calls : CallNames) (Keeps : JobNames → State → IProp GF)
    (initial : State) :
    ⊢ ownState (GF := GF) calls (⟨initial, []⟩ : WithJobs State Job (CallResult Result)) -∗
      (∀ names : JobNames, ⌜names.calls = calls⌝ -∗ Keeps names initial) ={⊤}=∗
      ∃ names : JobNames, ⌜names.calls = calls⌝ ∗ jobsInv Job Result names (Keeps names) := by
  iintro Hown Hkeeps
  imod ghost_map_alloc_empty (GF := GF) (K := Nat) (V := Job × List (CallResult Result))
    with ⟨%jobs, HM⟩
  ispecialize Hkeeps $$ %(⟨calls, jobs⟩ : JobNames) %rfl
  imod inv_alloc jobsN ⊤ (jobsBody (GF := GF) Job Result ⟨calls, jobs⟩ (Keeps ⟨calls, jobs⟩))
    $$ [Hown HM Hkeeps] with #Hinv
  · inext
    unfold jobsBody
    iexists initial, [], ∅
    iframe Hown HM Hkeeps
    ipureintro
    intro number; rfl
  imodintro
  iexists ⟨calls, jobs⟩
  unfold jobsInv
  iframe Hinv
  ipureintro; rfl

/-! ## The steps of a job -/

variable {work}

/-- The server starts the job `job`. -/
theorem App.startJob (Keeps : State → IProp GF) [∀ value, Timeless (Keeps value)] (job : Job) :
    ⊢ callsInv (GF := GF) (WithJobs State Job (CallResult Result)) names.calls -∗
      (App.withJobs initial step procedure work).isApp names.calls.app -∗
      jobsInv Job Result names Keeps ={⊤}=∗
      ∃ number : Nat, jobLeft work names number (work job) := by
  iintro #Hcalls #Happ #Hjobs
  unfold jobsInv
  imod inv_acc (E := ⊤) (N := jobsN) (fun _ _ => CoPset.mem_full) $$ Hjobs with ⟨>Hbody, Hclose⟩
  unfold jobsBody
  icases Hbody with ⟨%value, %jobs, %known, Hown, HM, %same, Hkeeps⟩
  unfold callsInv
  imod inv_acc (E := ⊤ ∖ ↑jobsN) (N := callN) callN_sub_jobs $$ Hcalls
    with ⟨>Hmade, Hcloses⟩
  unfold callsBody ownState
  icases Hmade with ⟨%own, %calls, %dialed, %unfinished, Hdial, Hstate, Hown', HU, %agree⟩
  icases ghostVar_agree _ _ _ _ _ $$ Hown Hown' with %isOwn
  subst isOwn
  imod ghostVar_update_halves
    (⟨value, jobs ++ [(job, [])]⟩ : WithJobs State Job (CallResult Result)) _ _ _
    $$ Hown Hown' with ⟨Hown, Hown'⟩
  imod (App.withJobs initial step procedure work).commitEnvironment names.calls.app
    appN_sub_jobs_call ⟨⟨value, jobs⟩, calls⟩ ⟨⟨value, jobs ++ [(job, [])]⟩, calls⟩
    (.starts job) $$ Happ [Hstate] with Hstate
  · unfold App.modelState; iexact Hstate
  imod Perennial.ghost_map_insert jobs.length ((job, []) : Job × List (CallResult Result))
    (by rw [same]; simp) $$ HM with ⟨HM, Hjob⟩
  imod Hcloses $$ [Hdial Hstate Hown' HU] with -
  · inext
    iexists ⟨value, jobs ++ [(job, [])]⟩, calls, dialed, unfinished
    unfold App.modelState
    iframe Hdial Hstate Hown' HU
    ipureintro; exact agree
  imod Hclose $$ [Hown HM Hkeeps] with -
  · inext
    iexists value, jobs ++ [(job, [])], known.insert jobs.length (job, [])
    iframe Hown HM Hkeeps
    ipureintro; exact known_start same _
  imodintro
  iexists jobs.length
  unfold jobLeft
  iexists job, []
  iframe Hjob
  ipureintro; exact Procedure.after_nil _

omit [HasExt dialExt] in
/-- A step of a job that leaves the state of the application itself as it is: the start or the end
of a call. Whoever uses it has the invariant of the calls open, and gets its parts back for the
state after the step. -/
theorem App.jobCallStep (Keeps : State → IProp GF) [∀ value, Timeless (Keeps value)]
    {mask : CoPset} (maskHasJobs : ↑jobsN ⊆ mask) (maskHasApp : ↑appN ⊆ mask ∖ ↑jobsN)
    (number : Nat) (action : CallAction Action)
    (next : CallResult Result → Procedure (CallAction Action) (CallResult Result))
    (result : CallResult Result) (own : WithJobs State Job (CallResult Result))
    (calls callsAfter : List Called)
    (allowed : ∀ value : State, CallStep step ⟨value, calls⟩ action result ⟨value, callsAfter⟩) :
    ⊢ (App.withJobs initial step procedure work).isApp (GF := GF) names.calls.app -∗
      jobsInv Job Result names Keeps -∗
      (App.withJobs initial step procedure work).modelState names.calls.app ⟨own, calls⟩ -∗
      ownState names.calls own -∗
      jobLeft work names number (.perform action next) ={mask}=∗
      ∃ ownAfter : WithJobs State Job (CallResult Result),
        (App.withJobs initial step procedure work).modelState names.calls.app
          ⟨ownAfter, callsAfter⟩ ∗
        ownState names.calls ownAfter ∗ jobLeft work names number (next result) := by
  iintro #Happ #Hjobs Hstate Hown' Hleft
  unfold jobsInv jobLeft
  icases Hleft with ⟨%job, %results, Hjob, %isLeft⟩
  imod inv_acc (E := mask) (N := jobsN) maskHasJobs $$ Hjobs with ⟨>Hbody, Hclose⟩
  unfold jobsBody ownState
  icases Hbody with ⟨%value, %jobs, %known, Hown, HM, %same, Hkeeps⟩
  icases ghostVar_agree _ _ _ _ _ $$ Hown Hown' with %isOwn
  subst isOwn
  icases Perennial.ghost_map_lookup $$ HM Hjob with %here
  rw [same] at here
  imod ghostVar_update_halves
    (⟨value, jobs.set number (job, results ++ [result])⟩ :
      WithJobs State Job (CallResult Result)) _ _ _ $$ Hown Hown' with ⟨Hown, Hown'⟩
  imod (App.withJobs initial step procedure work).commitEnvironment names.calls.app maskHasApp
    ⟨⟨value, jobs⟩, calls⟩ ⟨⟨value, jobs.set number (job, results ++ [result])⟩, callsAfter⟩
    (.acts here isLeft (allowed value)) $$ Happ Hstate with Hstate
  imod Perennial.ghost_map_update ((job, results ++ [result]) : Job × List (CallResult Result))
    $$ HM Hjob with ⟨HM, Hjob⟩
  imod Hclose $$ [Hown HM Hkeeps] with -
  · inext
    iexists value, jobs.set number (job, results ++ [result]),
      known.insert number (job, results ++ [result])
    iframe Hown HM Hkeeps
    ipureintro; exact known_set same here _
  imodintro
  iexists ⟨value, jobs.set number (job, results ++ [result])⟩
  iframe Hstate Hown'
  iexists job, results ++ [result]
  iframe Hjob
  ipureintro; exact Procedure.after_snoc result isLeft

/-- The job takes the action `action` of the application itself, at a moment at which it can change
what the application keeps with its state: from `Keeps value`, it chooses a result that `step`
allows, and gives `Keeps` of the state after. -/
theorem App.commitOwnJob (Keeps : State → IProp GF) [∀ value, Timeless (Keeps value)]
    (number : Nat) (action : Action)
    (next : CallResult Result → Procedure (CallAction Action) (CallResult Result))
    (Done : Result → IProp GF) :
    ⊢ callsInv (GF := GF) (WithJobs State Job (CallResult Result)) names.calls -∗
      (App.withJobs initial step procedure work).isApp names.calls.app -∗
      jobsInv Job Result names Keeps -∗
      jobLeft work names number (.perform (.own action) next) -∗
      (∀ value : State, Keeps value ={⊤ ∖ ↑jobsN}=∗
        ∃ (result : Result) (valueAfter : State),
          ⌜step value action result valueAfter⌝ ∗ Keeps valueAfter ∗ Done result) ={⊤}=∗
      ∃ result : Result, Done result ∗ jobLeft work names number (next (.own result)) := by
  iintro #Hcalls #Happ #Hjobs Hleft Hact
  unfold jobsInv jobLeft
  icases Hleft with ⟨%job, %results, Hjob, %isLeft⟩
  imod inv_acc (E := ⊤) (N := jobsN) (fun _ _ => CoPset.mem_full) $$ Hjobs with ⟨>Hbody, Hclose⟩
  unfold jobsBody
  icases Hbody with ⟨%value, %jobs, %known, Hown, HM, %same, Hkeeps⟩
  imod Hact $$ %value Hkeeps with ⟨%result, %valueAfter, %allowed, Hkeeps, Hdone⟩
  unfold callsInv
  imod inv_acc (E := ⊤ ∖ ↑jobsN) (N := callN) callN_sub_jobs $$ Hcalls
    with ⟨>Hmade, Hcloses⟩
  unfold callsBody ownState
  icases Hmade with ⟨%own, %calls, %dialed, %unfinished, Hdial, Hstate, Hown', HU, %agree⟩
  icases ghostVar_agree _ _ _ _ _ $$ Hown Hown' with %isOwn
  subst isOwn
  icases Perennial.ghost_map_lookup $$ HM Hjob with %here
  rw [same] at here
  imod ghostVar_update_halves
    (⟨valueAfter, jobs.set number (job, results ++ [.own result])⟩ :
      WithJobs State Job (CallResult Result)) _ _ _ $$ Hown Hown' with ⟨Hown, Hown'⟩
  imod (App.withJobs initial step procedure work).commitEnvironment names.calls.app
    appN_sub_jobs_call ⟨⟨value, jobs⟩, calls⟩
    ⟨⟨valueAfter, jobs.set number (job, results ++ [.own result])⟩, calls⟩
    (.acts here isLeft (.own allowed)) $$ Happ [Hstate] with Hstate
  · unfold App.modelState; iexact Hstate
  imod Perennial.ghost_map_update
    ((job, results ++ [.own result]) : Job × List (CallResult Result))
    $$ HM Hjob with ⟨HM, Hjob⟩
  imod Hcloses $$ [Hdial Hstate Hown' HU] with -
  · inext
    iexists ⟨valueAfter, jobs.set number (job, results ++ [.own result])⟩, calls, dialed,
      unfinished
    unfold App.modelState
    iframe Hdial Hstate Hown' HU
    ipureintro; exact agree
  imod Hclose $$ [Hown HM Hkeeps] with -
  · inext
    iexists valueAfter, jobs.set number (job, results ++ [.own result]),
      known.insert number (job, results ++ [.own result])
    iframe Hown HM Hkeeps
    ipureintro; exact known_set same here _
  imodintro
  iexists result
  iframe Hdone
  iexists job, results ++ [.own result]
  iframe Hjob
  ipureintro; exact Procedure.after_snoc (.own result) isLeft

/-- The action `finish` of a job, with any status that the record bears out. -/
theorem App.finishJobCall (Keeps : State → IProp GF) [∀ value, Timeless (Keeps value)]
    (number : Nat) (c : w64) (call : Call) (callNumber : Nat) (sent received : Bytes)
    (next : CallResult Result → Procedure (CallAction Action) (CallResult Result))
    (status : CallStatus) (result : CallResult Result)
    (allowed : ∀ (value : State) (calls : List Called),
      calls[callNumber]? = some ⟨call, .waiting⟩ →
      CallStep step ⟨value, calls⟩ (.finish callNumber) result
        ⟨value, calls.set callNumber ⟨call, status⟩⟩)
    (answer : ∀ answer : Bytes, status = .answered answer →
      sent = call.message ∧ received = answer) :
    ⊢ callsInv (GF := GF) (WithJobs State Job (CallResult Result)) names.calls -∗
      (App.withJobs initial step procedure work).isApp names.calls.app -∗
      jobsInv Job Result names Keeps -∗
      onCall names.calls c call callNumber sent received -∗
      jobLeft work names number (.perform (.finish callNumber) next) ={⊤}=∗
      jobLeft work names number (next result) := by
  iintro #Hcalls #Happ #Hjobs Hcall Hleft
  unfold callsInv onCall
  imod inv_acc (E := ⊤) (N := callN) (fun _ _ => CoPset.mem_full) $$ Hcalls with ⟨>Hbody, Hclose⟩
  unfold callsBody
  icases Hbody with ⟨%own, %calls, %dialed, %unfinished, Hdial, Hstate, Hown, HU, %agree⟩
  icases Perennial.ghost_map_lookup $$ HU Hcall with %here
  imod Perennial.ghost_map_delete $$ HU Hcall with HU
  have waiting := (agree.progress _ _ here).2.1
  imod App.jobCallStep names Keeps jobsN_sub_call appN_sub_call_jobs number (.finish callNumber)
    next result own calls (calls.set callNumber ⟨call, status⟩)
    (fun value => allowed value calls waiting) $$ Happ Hjobs [Hstate] Hown Hleft
    with ⟨%ownAfter, Hstate, Hown, Hleft⟩
  · unfold App.modelState; iexact Hstate
  imod Hclose $$ [Hdial Hstate Hown HU] with -
  · inext
    iexists ownAfter, calls.set callNumber ⟨call, status⟩, dialed,
      unfinished.delete (dialConn GF c)
    unfold App.modelState
    iframe Hdial Hstate Hown HU
    ipureintro; exact agree.finish here status answer
  imodintro
  iexact Hleft

/-- The whole message was sent, and the job takes what was received for the answer. -/
theorem App.answerJobCall (Keeps : State → IProp GF) [∀ value, Timeless (Keeps value)]
    (number : Nat) (c : w64) (call : Call) (callNumber : Nat) (received : Bytes)
    (next : Option Bytes → Procedure (CallAction Action) (CallResult Result)) :
    ⊢ callsInv (GF := GF) (WithJobs State Job (CallResult Result)) names.calls -∗
      (App.withJobs initial step procedure work).isApp names.calls.app -∗
      jobsInv Job Result names Keeps -∗
      onCall names.calls c call callNumber call.message received -∗
      jobLeft work names number (.await callNumber next) ={⊤}=∗
      jobLeft work names number (next (some received)) := by
  unfold Procedure.await
  exact App.finishJobCall names Keeps number c call callNumber call.message received
    (fun | .answered answer => next (some answer) | _ => next none)
    (.answered received) (.answered received) (fun _ _ waiting => .answered waiting)
    fun _ same => ⟨rfl, by cases same; rfl⟩

/-- The job waits no longer for an answer. -/
theorem App.failJobCall (Keeps : State → IProp GF) [∀ value, Timeless (Keeps value)]
    (number : Nat) (c : w64) (call : Call) (callNumber : Nat) (sent received : Bytes)
    (next : Option Bytes → Procedure (CallAction Action) (CallResult Result)) :
    ⊢ callsInv (GF := GF) (WithJobs State Job (CallResult Result)) names.calls -∗
      (App.withJobs initial step procedure work).isApp names.calls.app -∗
      jobsInv Job Result names Keeps -∗
      onCall names.calls c call callNumber sent received -∗
      jobLeft work names number (.await callNumber next) ={⊤}=∗
      jobLeft work names number (next none) := by
  unfold Procedure.await
  exact App.finishJobCall names Keeps number c call callNumber sent received
    (fun | .answered answer => next (some answer) | _ => next none)
    .failed .failed (fun _ _ waiting => .noAnswer waiting) fun _ same => nomatch same

/-- The job does not make the call. It is no step of the network: in the model, there may always be no
connection. -/
theorem App.noJobCall (Keeps : State → IProp GF) [∀ value, Timeless (Keeps value)] (number : Nat)
    (call : Call) (next : CallResult Result → Procedure (CallAction Action) (CallResult Result)) :
    ⊢ callsInv (GF := GF) (WithJobs State Job (CallResult Result)) names.calls -∗
      (App.withJobs initial step procedure work).isApp names.calls.app -∗
      jobsInv Job Result names Keeps -∗
      jobLeft work names number (.perform (.start call) next) ={⊤}=∗
      jobLeft work names number (next .failed) := by
  iintro #Hcalls #Happ #Hjobs Hleft
  unfold callsInv
  imod inv_acc (E := ⊤) (N := callN) (fun _ _ => CoPset.mem_full) $$ Hcalls with ⟨>Hbody, Hclose⟩
  unfold callsBody
  icases Hbody with ⟨%own, %calls, %dialed, %unfinished, Hdial, Hstate, Hown, HU, %agree⟩
  imod App.jobCallStep names Keeps jobsN_sub_call appN_sub_call_jobs number (.start call) next
    .failed own calls calls (fun _ => .noConnection) $$ Happ Hjobs [Hstate] Hown Hleft
    with ⟨%ownAfter, Hstate, Hown, Hleft⟩
  · unfold App.modelState; iexact Hstate
  imod Hclose $$ [Hdial Hstate Hown HU] with -
  · inext
    iexists ownAfter, calls, dialed, unfinished
    unfold App.modelState
    iframe Hdial Hstate Hown HU
    ipureintro; exact agree
  imodintro
  iexact Hleft

/-- `Dial(call.address)` takes the action `start call` of a job, or does nothing. -/
theorem App.wp_tryJobCall [go.IntoValInj GoString] [go.IntoValInj w64]
    (Keeps : State → IProp GF) [∀ value, Timeless (Keeps value)] (number : Nat) (call : Call)
    (next : CallResult Result → Procedure (CallAction Action) (CallResult Result))
    (Φ : val → IProp GF) :
    ⊢ callsInv (WithJobs State Job (CallResult Result)) names.calls -∗
      (App.withJobs initial step procedure work).isApp names.calls.app -∗
      jobsInv Job Result names Keeps -∗
      jobLeft work names number (.perform (.start call) next) -∗
      ((jobLeft work names number (.perform (.start call) next) -∗ Φ (PairV #(W64 0) #false)) ∧
       (∀ (c : w64) (callNumber : Nat), onCall names.calls c call callNumber [] [] -∗
          jobLeft work names number (next (.started callNumber)) -∗
          Φ (PairV #c #true))) -∗
      WP (ExternalOp dialExt.name "Dial" (Val #(call.address : GoString))) {{ Φ }} := by
  iintro #Hcalls #Happ #Hjobs Hleft HΦ
  iapply wp_dialDial
  rw [Std.LawfulSet.diff_empty]
  inext
  unfold callsInv
  imod inv_acc (E := ⊤) (N := callN) (fun _ _ => CoPset.mem_full) $$ Hcalls with ⟨>Hbody, Hclose⟩
  unfold callsBody
  icases Hbody with ⟨%own, %calls, %dialed, %unfinished, Hdial, Hstate, Hown, HU, %agree⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  iexists dialed
  iframe Hdial
  iintro %c %ok ⟨-, Hdial⟩
  cases ok with
  | false =>
    rw [ite_eq_right (by decide)]
    icases Hdial with ⟨%zero, Hdial⟩
    subst zero
    imod Hmask
    imod Hclose $$ [Hdial Hstate Hown HU] with -
    · inext
      iexists own, calls, dialed, unfinished
      iframe Hdial Hstate Hown HU
      ipureintro; exact agree
    iintro !> -
    icases HΦ with ⟨HΦ, -⟩
    iapply HΦ $$ Hleft
  | true =>
    rw [ite_eq_left rfl]
    icases Hdial with ⟨%fresh, Hdial⟩
    obtain ⟨unknown, agree⟩ := agree.dial fresh call
    imod Hmask
    imod Perennial.ghost_map_insert (dialConn GF c) (⟨calls.length, call, [], []⟩ : CallProgress)
      unknown $$ HU with ⟨HU, Hcall⟩
    imod App.jobCallStep names Keeps jobsN_sub_call appN_sub_call_jobs number (.start call) next
      (.started calls.length) own calls (calls ++ [⟨call, .waiting⟩]) (fun _ => .started)
      $$ Happ Hjobs [Hstate] Hown Hleft with ⟨%ownAfter, Hstate, Hown, Hleft⟩
    · unfold App.modelState; iexact Hstate
    imod Hclose $$ [Hdial Hstate Hown HU] with -
    · inext
      iexists ownAfter, calls ++ [⟨call, .waiting⟩],
        dialed ++ [.dial (dialConn GF c) call.address], _
      unfold App.modelState
      iframe Hdial Hstate Hown HU
      ipureintro; exact agree
    iintro !> -
    icases HΦ with ⟨-, HΦ⟩
    unfold onCall
    iapply HΦ $$ Hcall Hleft

/-- `Dial(call.address)` takes the action `start call` of a job. -/
theorem App.wp_startJobCall [go.IntoValInj GoString] [go.IntoValInj w64]
    (Keeps : State → IProp GF) [∀ value, Timeless (Keeps value)] (number : Nat) (call : Call)
    (next : CallResult Result → Procedure (CallAction Action) (CallResult Result))
    (Φ : val → IProp GF) :
    ⊢ callsInv (WithJobs State Job (CallResult Result)) names.calls -∗
      (App.withJobs initial step procedure work).isApp names.calls.app -∗
      jobsInv Job Result names Keeps -∗
      jobLeft work names number (.perform (.start call) next) -∗
      ((jobLeft work names number (next .failed) -∗ Φ (PairV #(W64 0) #false)) ∧
       (∀ (c : w64) (callNumber : Nat), onCall names.calls c call callNumber [] [] -∗
          jobLeft work names number (next (.started callNumber)) -∗
          Φ (PairV #c #true))) -∗
      WP (ExternalOp dialExt.name "Dial" (Val #(call.address : GoString))) {{ Φ }} := by
  iintro #Hcalls #Happ #Hjobs Hleft HΦ
  iapply wp_fupd
  iapply App.wp_tryJobCall names Keeps number call next _ $$ Hcalls Happ Hjobs Hleft
  isplit
  · iintro Hleft
    imod App.noJobCall names Keeps number call next $$ Hcalls Happ Hjobs Hleft with Hleft
    icases HΦ with ⟨HΦ, -⟩
    imodintro
    iapply HΦ $$ Hleft
  · iintro %c %callNumber Hcall Hleft
    icases HΦ with ⟨-, HΦ⟩
    imodintro
    iapply HΦ $$ Hcall Hleft

end jobs

end Wandler
