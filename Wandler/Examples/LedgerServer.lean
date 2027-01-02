/-
The program `cmd/ledger/main.go`, which serves the ledger with its data in a database.

`runs` is about one process, from the initialization of its packages to the end of `main`. It uses
only what all processes share: the HTTP connections, the model and the database. So it is also the proof
for any number of processes, which the last theorems are about.
-/
module

public import Perennial.Proof.arbitraryString
public import Wandler.Examples.LedgerProof
public import Wandler.GeneratedProof.github_com.iasakura.wandler.cmd.ledger
public import Wandler.App.StoredNodes

@[expose] public section

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.iasakura.wandler.cmd.ledger

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt kvExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.cmd.ledger.Assumptions]

package_initialization pkg_id.github_com.iasakura.wandler.cmd.ledger

/-! ## The functions that are trusted -/

omit [HasExt tcpExt] [HasExt kvExt] in
theorem wp_fail (message : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! fail)) (Val #message)) {{ RET #(); True }} := by
  wp_start
  iapply HΦ; itrivial

omit [HasExt tcpExt] [HasExt kvExt] in
theorem wp_waitForSignal :
    {{ (True : IProp GF) }} (App (Val (@! waitForSignal)) (Val #())) {{ RET #(); True }} := by
  wp_start
  iapply HΦ; itrivial

omit [HasExt tcpExt] [HasExt kvExt] in
theorem wp_waitForBalancers :
    {{ (True : IProp GF) }} (App (Val (@! waitForBalancers)) (Val #())) {{ RET #(); True }} := by
  wp_start
  iapply HΦ; itrivial

omit [HasExt tcpExt] [HasExt kvExt] in
/-- `halt` does not return. -/
theorem halt_isStop : ⊢ isStop (GF := GF) (functions halt []) := by
  unfold isStop
  iintro !> %Φ !> - HΦ
  wp_func_call
  iloeb as IH
  wp_call
  iapply IH $$ HΦ

omit [HasExt tcpExt] [HasExt kvExt] in
theorem wp_configure :
    {{ (True : IProp GF) }} (App (Val (@! configure)) (Val #()))
    {{ (address : GoString), RET #address; True }} := by
  wp_start
  wp_apply fmt.wp_arbitraryString as %address -
  iapply HΦ; itrivial

/-! ## `main` -/

theorem wp_main (accounts : Ledger.Accounts) (names : AppNames) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.ledger ∗
        (Ledger.app accounts).httpShared names ∗ (Ledger.stored accounts).inDatabase names }}
      (App (Val (@! main)) (Val #()))
    {{ RET #(); True }} := by
  wp_start as ⟨#Hhttp, #Hdb⟩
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
  wp_apply examples.ledger.wp_New accounts names (functions halt []) health $$ [] as %m #Hserves
  · iframe #
    iapply halt_isStop
  wp_apply (Ledger.app accounts).wp_Serve names l m $$ [$Hhttp $Hserves]
  iapply HΦ; itrivial

end proof

/-! ## Every execution of any number of processes that use one database

`Ledger.Opens accounts store` says that the database `store` has the accounts, and no transfer, when the
processes first start. What the theorems here mean for the money is in `Wandler/Examples/LedgerGuarantees.lean`. -/

/-- What Go runs. -/
def program [GooseExts] [GoGlobalContext] : Expr := goProgram initialize' main

section executions
attribute [local instance] dbExts dbExtsSemantics dbExtsInterp dbExts_hasTcp dbExts_hasKv
  dbExtsCrashInterp

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics] [Assumptions]
  {accounts : Ledger.Accounts} {store : KvStore} {history : List NetEvent} {system : DistCfg}

theorem runs (accounts : Ledger.Accounts) : (Ledger.stored accounts).IsRunBy program := by
  intro hG names sameContext
  obtain ⟨G, ⟨Lexts, Llctx, Lheap, Lgs, Lthr, Lcr⟩⟩ := hG
  cases sameContext
  letI hG : HeapGS .hasLC serverGF := ⟨G, ⟨Lexts, Llctx, Lheap, Lgs, Lthr, Lcr⟩⟩
  exact (Ledger.stored accounts).wp_goProgram names main (by init_table) wp_initialize'
    (wp_main accounts names)

/-- Clients see one run of the model. A client cannot tell several nodes from one. -/
theorem nodes_serves (execution : DbNodesExecution program store history system)
    (opens : Ledger.Opens accounts store) : Ledger.Serves accounts (httpOf Limits.default history) :=
  StoredApp.nodes_serve (runs accounts) opens.stores execution

/-- Whatever a client has of a response, also of one that the crash of a node or a lost connection cut
off, is the beginning of a response that the model could have given when the last of it left. -/
theorem nodes_parts (execution : DbNodesExecution program store history system)
    (opens : Ledger.Opens accounts store) :
    PartsFit (Ledger.app accounts).ProducesOnWire (streamOf Limits.default history) :=
  StoredApp.nodes_parts (runs accounts) opens.stores execution

/-- No thread of any node has panicked, and none is stuck. -/
theorem nodes_safe (execution : DbNodesExecution program store history system)
    (opens : Ledger.Opens accounts store) {node : Nat} {threads : List Expr} {σ : state}
    (at_node : system.nodes[node]? = some (threads, σ)) :
    ∀ thread ∈ threads, RealNotStuck thread (σ, system.global) ∧ ¬ UnrecoveredPanic thread :=
  StoredApp.nodes_safe (runs accounts) opens.stores execution at_node

end executions

end github_com.iasakura.wandler.cmd.ledger

end Perennial
