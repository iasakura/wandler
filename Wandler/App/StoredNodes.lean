/-
Every execution of any number of processes of a program whose application keeps its state in a database
(`StoredApp`, `Wandler/App/Stored.lean`).

An execution (`DbNodesExecution`, Wandler/Kv/Nodes.lean) is one of the operational semantics of Go: each
process, a node, may crash and start again at any time, connections may be lost, and the database may not
say whether it committed a transaction. The history is that of all the nodes and all their runs together,
in the order in which things happened.

`StoredApp.IsRunBy` says that a program follows its application. `StoredApp.wp_goProgram` proves it from the
theorem about `main`. What follows for every execution does not mention Iris:

* `StoredApp.nodes_serve`: clients see a history that the model produces. A client cannot tell several nodes
  from one;
* `StoredApp.nodes_parts`: what a client has of a response that was cut off is the beginning of one that the
  model could have given;
* `StoredApp.nodes_safe`: no thread of any node panics or gets stuck.
-/
module

public import Wandler.App.Stored
public import Wandler.Kv.Nodes
public import Wandler.Proof.Program
public import Wandler.Proof.Serve

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Wandler

open Perennial Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open Perennial.github_com

section rules
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]

/-- What clients see of all processes together is in the order of a run of `A`. Each process may use this. -/
abbrev App.httpShared (A : App) [Pos.Countable A.State] [Pos.Countable A.Result] (names : AppNames) :
    IProp GF :=
  httpInv Limits.default (Contract.ofApp A names).toOrdered.onWire

/-- `wandler.Serve(l, m, wandler.Config{})`, with a `Mux` that follows the model. -/
theorem App.wp_Serve [package_sem : iasakura.wandler.Assumptions] (A : App) [Pos.Countable A.State]
    [Pos.Countable A.Result] (names : AppNames) (l : w64) (m : Loc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler ∗ A.httpShared names ∗
        A.serves names m }}
      (Expr.App (Expr.App (Expr.App (Val (@! iasakura.wandler.Serve)) (Val #l))
        (Val #(interface.ok (interface.mk (go.PointerType iasakura.wandler.Mux.ty) #m))))
        (Val #(zero_val iasakura.wandler.Config)))
    {{ RET #(); True }} := by
  iintro %Φ ⟨#Hpkg, #Hhttp, #Hserves⟩ HΦ
  wp_apply iasakura.wandler.wp_Serve (Contract.ofApp A names).toOrdered l
    (interface.mk (go.PointerType iasakura.wandler.Mux.ty) #m) _ $$ []
  · rw [limitsOf_zero]
    ihave #Hlog := isLog_nil
    iframe #
    rw [Contract.toOrdered_pre, Contract.toOrdered_post]
    unfold App.serves
    iexact Hserves
  iapply HΦ; itrivial

/-- The program runs without a panic, and answers its requests as `S` does, if its `main` does so. `table_ok` is by
`init_table`, and `initialized` is the theorem that `package_initialization` proves. -/
theorem StoredApp.wp_goProgram [HasExt kvExt] (S : StoredApp) [Pos.Countable S.app.State]
    [Pos.Countable S.app.Result] (names : AppNames) {package : GoString}
    [IsPkgInit (IProp GF) package] [GetIsPkgInitWf (IProp GF) package] {initialize' : val}
    (main : GoString)
    (table_ok : ∃ table, GetIsPkgInitProp (PROP := IProp GF) package table)
    (initialized : ∀ table, GetIsPkgInitProp (PROP := IProp GF) package table →
      {{ ownInitializing table }} (Expr.App (Val initialize') (Val #()))
      {{ RET #(); ownInitializing table ∗ isPkgInit (PROP := IProp GF) package }})
    (main_ok : {{ isPkgInit (PROP := IProp GF) package ∗ S.app.httpShared names ∗ S.inDatabase names }}
      (Expr.App (Val (@! main)) (Val #())) {{ RET #(); True }}) :
    ⊢@{IProp GF} S.app.httpShared names -∗ S.app.isApp names -∗ S.app.inDatabase names S.Stores -∗
      ownGoState ∅ -∗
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

/-- Each process that runs `program` follows the application `S`. -/
def StoredApp.IsRunBy (program : Expr) : Prop :=
  ∀ [hG : HeapGS .hasLC serverGF] (names : AppNames), hG.goose_localGS.goose_go_local_context = lctx →
    ⊢@{IProp serverGF} S.app.httpShared names -∗ S.app.isApp names -∗
      S.app.inDatabase names S.Stores -∗ ownGoState ∅ -∗
      WP program @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }}

variable {S} (runs : S.IsRunBy program) {store : KvStore} (stores : S.Stores store S.app.initial)
  {history : List NetEvent} {system : DistCfg}
  (execution : DbNodesExecution program store history system)
include runs stores execution

/-- Clients see one run of the model. -/
theorem StoredApp.nodes_serve :
    Wf (httpOf Limits.default history) ∧ S.app.ProducesOnWire (httpOf Limits.default history) :=
  (S.app.adequacy_database_nodes Limits.default program store S.Stores stores runs execution).1

/-- Whatever a client has of a response, also of one that the crash of a node or a lost connection cut
off, is the beginning of a response that the model could have given when the last of it left. -/
theorem StoredApp.nodes_parts : PartsFit S.app.ProducesOnWire (streamOf Limits.default history) :=
  S.app.adequacy_database_nodes_parts Limits.default program store S.Stores stores runs execution

/-- No thread of any node has panicked, and none is stuck. -/
theorem StoredApp.nodes_safe {node : Nat} {threads : List Expr} {σ : state}
    (at_node : system.nodes[node]? = some (threads, σ)) :
    ∀ thread ∈ threads, RealNotStuck thread (σ, system.global) ∧ ¬ UnrecoveredPanic thread :=
  (S.app.adequacy_database_nodes Limits.default program store S.Stores stores runs execution).2
    node threads σ at_node

end executions

end Wandler
