/-
From proofs in Iris to runs of a service with jobs.

`App.adequacy_service_jobs` is `App.adequacy_service` (`Wandler/Service/Adequacy.lean`) for a model
with jobs (`App.withJobs`), and the same executions. The proof of the program gets the invariant of
the jobs (`jobsInv`) where that theorem gives the invariant of the database. With it, a thread that
the program starts with a `go` statement runs a job: `App.startJob` gives what is left of the job
(`jobLeft`), and the thread takes the rules of `Wandler/Service/Jobs.lean`.

The conclusion is that of `App.adequacy_service`. It is about all threads of all nodes, those of
jobs too: none has panicked, and none is stuck. And the connections that the nodes opened, for
requests and for jobs, are those of the calls of one run of the model.

Here the application keeps nothing with its own state (`Keeps` is `True`), so neither requests nor
jobs take actions of the application itself: they respond and call other servers. The database of
the machine may hold anything. `CallsServer.adequacy_service_of` is the theorem for any way of
keeping that state (`Keeper`).
-/
module

public import Wandler.Service.Adequacy
public import Wandler.Service.JobsDatabase

@[expose] public section

noncomputable section

namespace Wandler

open Perennial Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

attribute [local instance] serviceExts serviceExtsSemantics serviceExtsInterp serviceExts_hasTcp
  serviceExts_hasKv serviceExts_hasDial serviceExts_hasClock serviceExts_hasReflect
  serviceExts_hasSettings serviceExtsCrashInterp

section adequacy
variable [GoGlobalContext] [lctx : GoLocalContext]
variable {State Action Job Result : Type} [Pos.Countable State] [Pos.Countable Result]
  [Pos.Countable Job]

omit lctx in
/-- The application keeps the jobs that it has started, and nothing with its own state. -/
def Keeper.jobs (Job Result : Type) [Pos.Countable Result] [Pos.Countable Job] (initial : State)
    (store : KvStore) :
    Keeper (WithJobs State Job (CallResult Result)) ⟨initial, []⟩ store where
  holds names :=
    iprop(∃ jobs : GName, jobsInv Job Result ⟨names, jobs⟩ fun _ : State => iprop(True))
  persistent _ := inferInstance
  next _ _ _ := .rfl
  start names := by
    iintro - Hown
    imod jobsInv_alloc (Job := Job) (Result := Result) names
      (fun _ (_ : State) => iprop(True)) initial $$ Hown [] with ⟨%jobNames, %same, #Hjobs⟩
    · iintro %_ _; itrivial
    obtain ⟨calls, jobs⟩ := jobNames
    cases same
    imodintro
    iexists jobs
    iexact Hjobs

/-- If `program` is proved with the invariants of the framework, of the model, of its calls and of
its jobs, for the settings of which `configured` holds, then in each execution of `program` on
several nodes with such settings, with crashes, the HTTP history of all the nodes and all their
runs together and the connections that all of them opened, for requests and for jobs, are those of
one run of the model, no thread of any node has panicked, and none is stuck. -/
theorem App.adequacy_service_jobs (initial : State)
    (step : State → Action → Result → State → Prop)
    (procedure : Request → Procedure (CallAction Action) (CallResult Result))
    (work : Job → Procedure (CallAction Action) (CallResult Result))
    (limits : Limits) (program : Expr) (configured : Settings → Prop) (store : KvStore)
    (proof : ∀ [hG : HeapGS .hasLC serverGF] (names : JobNames),
      hG.goose_localGS.goose_go_local_context = lctx →
      configured (nodeSettings serverGF) →
      ⊢@{IProp serverGF} httpInv limits
          (Contract.ofApp (App.withJobs initial step procedure work)
            names.calls.app).toOrdered.onWire -∗
        (App.withJobs initial step procedure work).isApp names.calls.app -∗
        callsInv (WithJobs State Job (CallResult Result)) names.calls -∗
        jobsInv Job Result names (fun _ : State => iprop(True)) -∗
        ownGoState ∅ -∗ WP program @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }})
    {history : List NetEvent} {dialed : List DialEvent} {system : DistCfg}
    (execution : ServiceExecution program configured store history dialed system) :
    (Wf (httpOf limits history) ∧
      (App.withJobs initial step procedure work).ProducesWithCalls WithCalls.calls
        (httpOf limits history) (exchanges dialed)) ∧
      ∀ (node : Nat) (threads : List Expr) (σ : state),
        system.nodes[node]? = some (threads, σ) →
        ∀ thread ∈ threads,
          RealNotStuck thread (σ, system.global) ∧ ¬ UnrecoveredPanic thread :=
  (CallsServer.http1 (⟨initial, []⟩ : WithJobs State Job (CallResult Result))
      (withJobsStep step) procedure limits (JobActs step work)).adequacy_service_of _ store
    (Keeper.jobs Job Result initial store)
    (fun other {_} names sameContext ok => by
      obtain ⟨rfl, ok⟩ := ok
      have each (jobs : GName) :
          ⊢@{IProp serverGF} httpInv limits
              (Contract.ofApp (App.withJobs initial step procedure work)
                names.app).toOrdered.onWire -∗
            (App.withJobs initial step procedure work).isApp names.app -∗
            callsInv (WithJobs State Job (CallResult Result)) names -∗
            jobsInv Job Result ⟨names, jobs⟩ (fun _ : State => iprop(True)) -∗
            ownGoState ∅ -∗ WP other @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} :=
        proof ⟨names, jobs⟩ sameContext ok
      show ⊢ httpInv limits
          (Contract.ofApp (App.withJobs initial step procedure work) names.app).toOrdered.onWire -∗
        (App.withJobs initial step procedure work).isApp names.app -∗
        callsInv (WithJobs State Job (CallResult Result)) names -∗
        iprop(∃ jobs : GName, jobsInv Job Result ⟨names, jobs⟩ fun _ : State => iprop(True)) -∗
        ownGoState ∅ -∗ WP other @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }}
      iintro #Hhttp #Happ #Hcalls ⟨%jobs, #Hjobs⟩ Hgs
      iapply each jobs $$ Hhttp Happ Hcalls Hjobs Hgs)
    execution

omit lctx in
/-- The application keeps its own state in the database, and the jobs that it has started
(`jobsInDatabase`). -/
def Keeper.jobsDatabase {initial : State} (step : State → Action → Result → State → Prop)
    (procedure : Request → Procedure (CallAction Action) (CallResult Result))
    (work : Job → Procedure (CallAction Action) (CallResult Result)) {store : KvStore}
    (Stores : KvStore → State → Prop) (stores : Stores store initial) :
    Keeper (WithJobs State Job (CallResult Result)) ⟨initial, []⟩ store where
  holds names :=
    iprop(∃ jobs : GName, jobsInDatabase initial step procedure work ⟨names, jobs⟩ Stores)
  persistent _ := inferInstance
  next _ _ _ := .rfl
  start names := by
    iintro Hs Hown
    imod jobsInv_alloc (Job := Job) (Result := Result) names
      (fun jobNames => keptInDatabase initial step procedure work jobNames Stores) initial
      $$ Hown [Hs] with ⟨%jobNames, %same, #Hjobs⟩
    · iintro %jobNames _
      unfold keptInDatabase
      iexists { store := store }
      iframe Hs
      isplitl []
      · ipureintro; exact stores
      · iapply BigSepL.bigSepL_nil.2
        itrivial
    obtain ⟨calls, jobs⟩ := jobNames
    cases same
    imodintro
    iexists jobs
    unfold jobsInDatabase
    iexact Hjobs

/-- `App.adequacy_service_jobs`, for an application that keeps its own state in the database: the
proof of the program gets `jobsInDatabase`, with which requests and jobs take transactions as
their actions (`Wandler/Service/JobsDatabase.lean`). The nodes need not run the same program, as in
`App.adequacy_service_of`. -/
theorem App.adequacy_service_jobs_database_of (initial : State)
    (step : State → Action → Result → State → Prop)
    (procedure : Request → Procedure (CallAction Action) (CallResult Result))
    (work : Job → Procedure (CallAction Action) (CallResult Result))
    (limits : Limits) (allowed : Expr → Settings → Prop) (store : KvStore)
    (Stores : KvStore → State → Prop) (stores : Stores store initial)
    (proof : ∀ (program : Expr) [hG : HeapGS .hasLC serverGF] (names : JobNames),
      hG.goose_localGS.goose_go_local_context = lctx →
      allowed program (nodeSettings serverGF) →
      ⊢@{IProp serverGF} httpInv limits
          (Contract.ofApp (App.withJobs initial step procedure work)
            names.calls.app).toOrdered.onWire -∗
        (App.withJobs initial step procedure work).isApp names.calls.app -∗
        callsInv (WithJobs State Job (CallResult Result)) names.calls -∗
        jobsInDatabase initial step procedure work names Stores -∗
        ownGoState ∅ -∗ WP program @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }})
    {history : List NetEvent} {dialed : List DialEvent} {system : DistCfg}
    (execution : ServiceExecutionOf allowed store history dialed system) :
    (Wf (httpOf limits history) ∧
      (App.withJobs initial step procedure work).ProducesWithCalls WithCalls.calls
        (httpOf limits history) (exchanges dialed)) ∧
      ∀ (node : Nat) (threads : List Expr) (σ : state),
        system.nodes[node]? = some (threads, σ) →
        ∀ thread ∈ threads,
          RealNotStuck thread (σ, system.global) ∧ ¬ UnrecoveredPanic thread :=
  (CallsServer.http1 (⟨initial, []⟩ : WithJobs State Job (CallResult Result))
      (withJobsStep step) procedure limits (JobActs step work)).adequacy_service_of allowed store
    (Keeper.jobsDatabase step procedure work Stores stores)
    (fun other {_} names sameContext ok => by
      have each (jobs : GName) :
          ⊢@{IProp serverGF} httpInv limits
              (Contract.ofApp (App.withJobs initial step procedure work)
                names.app).toOrdered.onWire -∗
            (App.withJobs initial step procedure work).isApp names.app -∗
            callsInv (WithJobs State Job (CallResult Result)) names -∗
            jobsInDatabase initial step procedure work ⟨names, jobs⟩ Stores -∗
            ownGoState ∅ -∗ WP other @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} :=
        proof other ⟨names, jobs⟩ sameContext ok
      show ⊢ httpInv limits
          (Contract.ofApp (App.withJobs initial step procedure work) names.app).toOrdered.onWire -∗
        (App.withJobs initial step procedure work).isApp names.app -∗
        callsInv (WithJobs State Job (CallResult Result)) names -∗
        iprop(∃ jobs : GName,
          jobsInDatabase initial step procedure work ⟨names, jobs⟩ Stores) -∗
        ownGoState ∅ -∗ WP other @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }}
      iintro #Hhttp #Happ #Hcalls ⟨%jobs, #Hjobs⟩ Hgs
      iapply each jobs $$ Hhttp Happ Hcalls Hjobs Hgs)
    execution

/-- `App.adequacy_service_jobs_database_of`, for nodes that all run `program`. -/
theorem App.adequacy_service_jobs_database (initial : State)
    (step : State → Action → Result → State → Prop)
    (procedure : Request → Procedure (CallAction Action) (CallResult Result))
    (work : Job → Procedure (CallAction Action) (CallResult Result))
    (limits : Limits) (program : Expr) (configured : Settings → Prop) (store : KvStore)
    (Stores : KvStore → State → Prop) (stores : Stores store initial)
    (proof : ∀ [hG : HeapGS .hasLC serverGF] (names : JobNames),
      hG.goose_localGS.goose_go_local_context = lctx →
      configured (nodeSettings serverGF) →
      ⊢@{IProp serverGF} httpInv limits
          (Contract.ofApp (App.withJobs initial step procedure work)
            names.calls.app).toOrdered.onWire -∗
        (App.withJobs initial step procedure work).isApp names.calls.app -∗
        callsInv (WithJobs State Job (CallResult Result)) names.calls -∗
        jobsInDatabase initial step procedure work names Stores -∗
        ownGoState ∅ -∗ WP program @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }})
    {history : List NetEvent} {dialed : List DialEvent} {system : DistCfg}
    (execution : ServiceExecution program configured store history dialed system) :
    (Wf (httpOf limits history) ∧
      (App.withJobs initial step procedure work).ProducesWithCalls WithCalls.calls
        (httpOf limits history) (exchanges dialed)) ∧
      ∀ (node : Nat) (threads : List Expr) (σ : state),
        system.nodes[node]? = some (threads, σ) →
        ∀ thread ∈ threads,
          RealNotStuck thread (σ, system.global) ∧ ¬ UnrecoveredPanic thread :=
  App.adequacy_service_jobs_database_of initial step procedure work limits _ store Stores stores
    (fun other {_} names sameContext ok => by
      obtain ⟨rfl, ok⟩ := ok
      exact proof names sameContext ok)
    execution

end adequacy

end Wandler
