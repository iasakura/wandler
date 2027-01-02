/-
Every execution of any number of processes of a program whose application is a `ServiceApp`
(`Wandler/App/Service.lean`): it keeps its state in a database, asks other servers, and works by itself.

An execution (`ServiceExecution`, Wandler/Service/Machine.lean) is one of the operational semantics of Go: each
process, a node, may crash and start again at any time, connections may be lost, and the database may not say
whether it committed a transaction. `history` is the record of the clients' connections of all the nodes and all
their runs together, and `dialed` that of the connections that all of them opened to other servers, each in the
order in which things happened. Each node is started with settings of which `S.configured` holds.

`ServiceApp.IsRunBy` says that a program follows its application. `ServiceApp.wp_goProgram` proves it from the
theorem about `main`, and `App.wp_Run` is `serve.Run` for such a `main`. What follows for every execution does
not mention Iris:

* `ServiceApp.nodes_serve`: what clients see and what was sent to other servers and received from them come
  from one run of the model, in which requests and jobs take their steps. A client cannot tell several nodes
  from one;
* `ServiceApp.nodes_safe`: no thread of any node panics or gets stuck, also not one that runs a job.
-/
module

public import Wandler.App.Service
public import Wandler.App.StoredNodes
public import Wandler.Proof.KvServe
public import Wandler.Proof.Settings
public import Wandler.Service.JobsAdequacy

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section run
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt kvExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.kv.serve.Assumptions]

namespace github_com.iasakura.wandler.kv.serve

/-- `serve.Run(newMux, first)`, for any application whose handler follows its model. -/
theorem _root_.Wandler.App.wp_Run (A : Wandler.App) [Pos.Countable A.State] [Pos.Countable A.Result]
    (names : AppNames) (newMux : GoFunc) (first : GoSlice) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.kv.serve ∗
        A.httpShared names ∗
        □ (∀ (stop : GoFunc) (health : Loc), {{ isStop stop ∗ wandler.isHealth health }}
          (App (App (Val #newMux) (Val #stop)) (Val #health))
          {{ (m : Loc), RET #m; A.serves names m }}) }}
      (App (App (Val (@! Run)) (Val #newMux)) (Val #first))
    {{ RET #(); True }} := by
  wp_start as ⟨#Hhttp, #Hnew⟩
  wp_auto
  wp_apply wp_configure as %address -
  wp_apply wandler.wp_Listen as %l %ok _
  cases ok
  · wp_auto
    wp_apply wp_fail
    iapply HΦ; itrivial
  wp_auto
  ipersist l
  wp_apply wandler.wp_NewHealth as %health #Hhealth
  ipersist health
  wp_apply wp_fork
  · wp_apply wp_waitForSignal
    wp_apply wandler.wp_Health_Stop $$ [$Hhealth]
    wp_apply wp_waitForBalancers
    wp_apply wandler.wp_CloseListener
    ipureintro; simp
  wp_apply Hnew $$ [] as %m #Hserves
  · iframe #
    iapply halt_isStop
  wp_apply A.wp_Serve names l m $$ [$Hhttp $Hserves]
  iapply HΦ; itrivial

end github_com.iasakura.wandler.kv.serve

end run

end Perennial

namespace Wandler

open Perennial Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section rules
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt kvExt] [HasExt dialExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]

/-- The program runs without a panic, and answers its requests and does its jobs as `S` says, if its `main` does
so. `table_ok` is by `init_table`, and `initialized` is the theorem that `package_initialization` proves. -/
theorem ServiceApp.wp_goProgram (S : ServiceApp) (names : JobNames) {package : GoString}
    [IsPkgInit (IProp GF) package] [GetIsPkgInitWf (IProp GF) package] {initialize' : val}
    (main : GoString)
    (table_ok : ∃ table, GetIsPkgInitProp (PROP := IProp GF) package table)
    (initialized : ∀ table, GetIsPkgInitProp (PROP := IProp GF) package table →
      {{ ownInitializing table }} (Expr.App (Val initialize') (Val #()))
      {{ RET #(); ownInitializing table ∗ isPkgInit (PROP := IProp GF) package }})
    (main_ok : {{ isPkgInit (PROP := IProp GF) package ∗ S.app.httpShared names.calls.app ∗
        S.shared names }}
      (Expr.App (Val (@! main)) (Val #())) {{ RET #(); True }}) :
    ⊢@{IProp GF} S.app.httpShared names.calls.app -∗ S.app.isApp names.calls.app -∗
      callsInv (WithJobs S.State S.Job (CallResult S.Result)) names.calls -∗
      jobsInDatabase S.initial S.step S.procedure S.work names S.Stores -∗
      ownGoState ∅ -∗
      WP (goProgram initialize' main) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro #Hhttp #Happ #Hcalls #Hdb Hgs
  iapply Perennial.wp_goProgram main table_ok initialized $$ Hgs
  iintro #Hpkg
  wp_apply main_ok $$ []
  · unfold ServiceApp.shared
    iframe #
  ipureintro; rfl

end rules

/-! ## Every execution -/

section executions
attribute [local instance] serviceExts serviceExtsSemantics serviceExtsInterp serviceExts_hasTcp
  serviceExts_hasKv serviceExts_hasDial serviceExts_hasClock serviceExts_hasReflect
  serviceExts_hasSettings serviceExtsCrashInterp

variable [GoGlobalContext] [lctx : GoLocalContext] (S : ServiceApp) {program : Expr}

/-- Each process that runs `program`, started with settings of which `S.configured` holds, follows the
application `S`. -/
def ServiceApp.IsRunBy (program : Expr) : Prop :=
  ∀ [hG : HeapGS .hasLC serverGF] (names : JobNames),
    hG.goose_localGS.goose_go_local_context = lctx → S.configured (nodeSettings serverGF) →
    ⊢@{IProp serverGF} S.app.httpShared names.calls.app -∗ S.app.isApp names.calls.app -∗
      callsInv (WithJobs S.State S.Job (CallResult S.Result)) names.calls -∗
      jobsInDatabase S.initial S.step S.procedure S.work names S.Stores -∗ ownGoState ∅ -∗
      WP program @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }}

variable {S} (runs : S.IsRunBy program) {store : KvStore} (stores : S.Stores store S.initial)
  {history : List NetEvent} {dialed : List DialEvent} {system : DistCfg}
  (execution : ServiceExecution program S.configured store history dialed system)
include runs stores execution

/-- Clients and the other servers see one run of the model: the HTTP history is what clients see of it, and the
connections that the nodes opened carry its calls, those of requests and those of jobs. -/
theorem ServiceApp.nodes_serve :
    Wf (httpOf Limits.default history) ∧
      S.app.ProducesWithCalls WithCalls.calls (httpOf Limits.default history) (exchanges dialed) :=
  (App.adequacy_service_jobs_database S.initial S.step S.procedure S.work Limits.default program
    S.configured store S.Stores stores runs execution).1

/-- No thread of any node has panicked, and none is stuck. -/
theorem ServiceApp.nodes_safe {node : Nat} {threads : List Expr} {σ : state}
    (at_node : system.nodes[node]? = some (threads, σ)) :
    ∀ thread ∈ threads, RealNotStuck thread (σ, system.global) ∧ ¬ UnrecoveredPanic thread :=
  (App.adequacy_service_jobs_database S.initial S.step S.procedure S.work Limits.default program
    S.configured store S.Stores stores runs execution).2 node threads σ at_node

end executions

end Wandler
