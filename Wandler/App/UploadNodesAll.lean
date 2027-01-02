/-
Every execution of any number of processes of a program that reads the bodies of requests while they
arrive from clients of HTTP/1.1 and of HTTP/2 (`ServeAllUploads`), and whose application keeps its state
in a database (`StoredApp`).

It is `Wandler/App/UploadNodes.lean` for the history of both versions (`uploadsAllOf`).
`StoredApp.IsUploadAllRunBy` says that a program follows its application, and
`StoredApp.wp_uploadAllProgram` proves it from the theorem about `main`. What follows for every
execution does not mention Iris:

* `StoredApp.uploadsAll_serve`: what clients see of all processes together is what the model produces,
  also of the requests that were answered before they were complete;
* `StoredApp.uploadsAll_serve_whole`: the history of the complete requests is one that the model
  produces;
* `StoredApp.uploadsAll_safe`: no thread of any node panics or gets stuck.
-/
module

public import Wandler.App.StoredNodes
public import Wandler.App.UploadMux

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Wandler

open Perennial Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section rules
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]

/-- What clients see of all processes together is in the order of a run of `A`. Each process may use
this. -/
abbrev App.uploadsAllShared (A : App) [Pos.Countable A.State] [Pos.Countable A.Result] (names : AppNames)
    (limits : Limits) : IProp GF :=
  uploadInvAll limits (UploadAllContract.ofApp A names)

/-- The program runs without a panic, and answers its requests as `S` does, if its `main` does so.
`table_ok` is by `init_table`, and `initialized` is the theorem that `package_initialization` proves. -/
theorem StoredApp.wp_uploadAllProgram [HasExt kvExt] (S : StoredApp) [Pos.Countable S.app.State]
    [Pos.Countable S.app.Result] (names : AppNames) (limits : Limits) {package : GoString}
    [IsPkgInit (IProp GF) package] [GetIsPkgInitWf (IProp GF) package] {initialize' : val}
    (main : GoString)
    (table_ok : ∃ table, GetIsPkgInitProp (PROP := IProp GF) package table)
    (initialized : ∀ table, GetIsPkgInitProp (PROP := IProp GF) package table →
      {{ ownInitializing table }} (Expr.App (Val initialize') (Val #()))
      {{ RET #(); ownInitializing table ∗ isPkgInit (PROP := IProp GF) package }})
    (main_ok : {{ isPkgInit (PROP := IProp GF) package ∗ S.app.uploadsAllShared names limits ∗
        S.inDatabase names }}
      (Expr.App (Val (@! main)) (Val #())) {{ RET #(); True }}) :
    ⊢@{IProp GF} S.app.uploadsAllShared names limits -∗ S.app.isApp names -∗
      S.app.inDatabase names S.Stores -∗ ownGoState ∅ -∗
      WP (goProgram initialize' main) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro #Hhttp #Happ #Hdb Hgs
  iapply Perennial.wp_goProgram main table_ok initialized $$ Hgs
  iintro #Hpkg
  wp_apply main_ok $$ []
  · unfold StoredApp.inDatabase
    iframe #
  ipureintro; rfl

end rules

/-! ## Every execution -/

section executions
attribute [local instance] dbExts dbExtsSemantics dbExtsInterp dbExts_hasTcp dbExts_hasKv
  dbExtsCrashInterp

variable [GoGlobalContext] [lctx : GoLocalContext]
  (S : StoredApp) [Pos.Countable S.app.State] [Pos.Countable S.app.Result] {program : Expr}

/-- Each process that runs `program` follows the application `S`. `limits` are those of its server. -/
def StoredApp.IsUploadAllRunBy (limits : Limits) (program : Expr) : Prop :=
  ∀ [hG : HeapGS .hasLC serverGF] (names : AppNames), hG.goose_localGS.goose_go_local_context = lctx →
    ⊢@{IProp serverGF} S.app.uploadsAllShared names limits -∗ S.app.isApp names -∗
      S.app.inDatabase names S.Stores -∗ ownGoState ∅ -∗
      WP program @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }}

variable {S} {limits : Limits} (runs : S.IsUploadAllRunBy limits program) {store : KvStore}
  (stores : S.Stores store S.app.initial) {history : List NetEvent} {system : DistCfg}
  (execution : DbNodesExecution program store history system)
include runs stores execution

/-- Clients see one run of the model, and the answers to requests that were not complete are right. -/
theorem StoredApp.uploadsAll_serve : S.app.ProducesUploads (uploadsAllOf limits H2.hpack history) :=
  ((HttpServer.uploadsAll S.app limits).adequacy_database_nodes program store S.Stores stores runs
    execution).1.2

/-- The history of the complete requests is well-formed, and one that the model produces. -/
theorem StoredApp.uploadsAll_serve_whole :
    Wf (wholeOf (streamIn (uploadsAllOf limits H2.hpack history))) ∧
      S.app.ProducesOnWire (wholeOf (streamIn (uploadsAllOf limits H2.hpack history))) :=
  ((HttpServer.uploadsAll S.app limits).adequacy_database_nodes program store S.Stores stores runs
    execution).1.1

/-- No thread of any node has panicked, and none is stuck. -/
theorem StoredApp.uploadsAll_safe {node : Nat} {threads : List Expr} {σ : state}
    (at_node : system.nodes[node]? = some (threads, σ)) :
    ∀ thread ∈ threads, RealNotStuck thread (σ, system.global) ∧ ¬ UnrecoveredPanic thread :=
  ((HttpServer.uploadsAll S.app limits).adequacy_database_nodes program store S.Stores stores runs
    execution).2 node threads σ at_node

end executions

end Wandler
