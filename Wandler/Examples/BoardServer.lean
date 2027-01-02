/-
The program `cmd/board/main.go`, which serves the board with its data in a database.

`runs` is about one process, from the initialization of its packages to the end of `main`. It uses only what all
processes share: the HTTP connections, the model and the database. So it is also the proof for any number of processes,
which the last theorems are about.
-/
module

public import Wandler.Examples.BoardProof
public import Wandler.GeneratedProof.github_com.iasakura.wandler.cmd.board
public import Wandler.Kv.Nodes
public import Wandler.Proof.KvServe

@[expose] public section

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.iasakura.wandler.cmd.board

/-- The style sheet, which a browser may use for an hour without asking for it again. -/
def sheet : StaticFile where
  contentType := ascii "text/css; charset=utf-8"
  content := styleContent
  maxAge := 3600

/-- What the program implements: a cookie that is also for HTTP, and sessions of 12 hours. -/
abbrev app : Wandler.App := Board.app false (12 * 60 * 60) sheet

/-- `app`, with its state in the database. -/
abbrev stored : StoredApp := examples.board.stored false (12 * 60 * 60) sheet

section initialization
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt kvExt] [HasExt secretExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.cmd.board.Assumptions]

package_initialization pkg_id.github_com.iasakura.wandler.cmd.board

end initialization

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt kvExt] [HasExt secretExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.cmd.board.Assumptions]

omit [HasExt tcpExt] [HasExt kvExt] [HasExt secretExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] in
theorem wp_styleSheet :
    {{ (True : IProp GF) }} (App (Val (@! styleSheet)) (Val #())) {{ RET #styleContent; True }} := by
  wp_start
  iapply HΦ; itrivial

theorem wp_newMux (names : AppNames) (stop : GoFunc) (health : Loc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.board ∗ isStop stop ∗
        wandler.isHealth health ∗ stored.inDatabase names }}
      (App (App (Val (@! newMux)) (Val #stop)) (Val #health))
    {{ (m : Loc), RET #m; app.serves names m }} := by
  wp_start as ⟨#Hstop, #Hhealth, #Hdb⟩
  wp_auto
  wp_apply wp_styleSheet
  wp_apply static.wp_New go!"text/css; charset=utf-8" styleContent (W64 3600)
    (show (⟨ascii "content-type", go!"text/css; charset=utf-8"⟩ : Wandler.Field).Addable by decide +kernel) as %file #Hfile
  wp_apply account.wp_New (W64 43200) false stop (by decide) $$ [$Hstop] as %accounts #Haccounts
  rw [show (43200 : Nat) = 12 * 60 * 60 from rfl]
  wp_apply examples.board.wp_New false (12 * 60 * 60) sheet names accounts file stop health
    $$ [$Haccounts $Hstop $Hhealth $Hdb] as %m #Hserves
  · iapply BIBase.Entails.of_eq ?_ $$ Hfile; rfl
  iapply HΦ $$ Hserves

theorem wp_main (names : AppNames) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.board ∗
        app.httpShared names ∗ stored.inDatabase names }}
      (App (Val (@! main)) (Val #()))
    {{ RET #(); True }} := by
  wp_start as ⟨#Hhttp, #Hdb⟩
  wp_apply stored.wp_Run names $$ [$Hhttp]
  · iintro !> %stop %health %Ψ !> ⟨#Hstop, #Hhealth⟩ HΨ
    wp_apply wp_newMux names stop health $$ [$Hpkg $Hstop $Hhealth $Hdb] HΨ
  iapply HΦ; itrivial

end proof

/-- What Go runs. -/
def program [GooseExts] [GoGlobalContext] : Expr := goProgram initialize' main

/-! ## Every execution of any number of processes that use one database

`Board.Opens store` says that the database `store` has no accounts and no posts when the processes first start. What the
theorems here mean for clients is in `Wandler/Examples/BoardGuarantees.lean`. -/

section executions
attribute [local instance] dbExts dbExtsSemantics dbExtsInterp dbExts_hasTcp dbExts_hasKv
  dbExts_hasSecret dbExts_hasClock dbExts_hasReflect dbExtsCrashInterp

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics] [Assumptions]
  {store : KvStore} {history : List NetEvent} {system : DistCfg}

/-- Each process that runs the program follows the application. -/
theorem runs : stored.IsRunBy program := by
  intro hG names sameContext
  obtain ⟨G, ⟨Lexts, Llctx, Lheap, Lgs, Lthr, Lcr⟩⟩ := hG
  cases sameContext
  letI hG : HeapGS .hasLC serverGF := ⟨G, ⟨Lexts, Llctx, Lheap, Lgs, Lthr, Lcr⟩⟩
  exact stored.wp_goProgram names main (by init_table) wp_initialize' (wp_main names)

/-- Clients see one run of the model. -/
theorem nodes_serve (execution : DbNodesExecution program store history system) (opens : Board.Opens store) :
    Wf (httpOf Limits.default history) ∧ app.ProducesOnWire (httpOf Limits.default history) :=
  StoredApp.nodes_serve runs opens.stores execution

/-- No thread of any process has panicked, and none is stuck. -/
theorem nodes_safe (execution : DbNodesExecution program store history system) (opens : Board.Opens store)
    {node : Nat} {threads : List Expr} {σ : state} (isNode : system.nodes[node]? = some (threads, σ)) :
    ∀ thread ∈ threads, RealNotStuck thread (σ, system.global) ∧ ¬ UnrecoveredPanic thread :=
  StoredApp.nodes_safe runs opens.stores execution isNode

end executions

end github_com.iasakura.wandler.cmd.board

end Perennial
