/-
The program `cmd/ledger/main.go`, which serves the ledger with its data in a database.

`wp_program` is about one process, from the initialization of its packages to the end of `main`. It uses
only what all processes share: the HTTP connections, the model and the database. So it is also the proof
for any number of processes, in `Wandler/Examples/LedgerNodes.lean`, which has the theorems about
executions.
-/
module

public import Perennial.Proof.arbitraryString
public import Wandler.Examples.LedgerProof
public import Wandler.GeneratedProof.github_com.iasakura.wandler.cmd.ledger
public import Wandler.Proof.Serve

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
theorem halt_isStop : ⊢ examples.ledger.isStop (GF := GF) (functions halt []) := by
  unfold examples.ledger.isStop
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
        httpInv Limits.default (Contract.ofApp (Ledger.app accounts) names).toOrdered.onWire ∗
        (Ledger.app accounts).isApp names ∗
        (Ledger.app accounts).inDatabase names (Ledger.Stores accounts) }}
      (App (Val (@! main)) (Val #()))
    {{ RET #(); True }} := by
  wp_start as ⟨#Hhttp, #Happ, #Hdb⟩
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
  wp_apply examples.ledger.wp_New accounts names (functions halt []) health $$ [] as %s #Hserver
  · iframe #
    iapply halt_isStop
  wp_apply wandler.wp_Serve (Contract.ofApp (Ledger.app accounts) names).toOrdered l
    (interface.mk (go.PointerType examples.ledger.Server.ty) #s) _ $$ []
  · rw [limitsOf_zero]
    ihave #Hlog := isLog_nil
    iframe #
    rw [Contract.toOrdered_pre, Contract.toOrdered_post]
    iapply examples.ledger.isServer_isHandler accounts names s $$ [] Hserver
    iPkgInit
  iapply HΦ; itrivial

/-! ## The whole program: the packages, then `main` -/

/-- What Go runs. -/
def program : Expr := goProgram initialize' main

theorem wp_program (accounts : Ledger.Accounts) (names : AppNames) :
    ⊢@{IProp GF} httpInv Limits.default
        (Contract.ofApp (Ledger.app accounts) names).toOrdered.onWire -∗
      (Ledger.app accounts).isApp names -∗
      (Ledger.app accounts).inDatabase names (Ledger.Stores accounts) -∗ ownGoState ∅ -∗
      WP program @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro #Hhttp #Happ #Hdb Hgs
  unfold program
  iapply wp_goProgram main (by init_table) wp_initialize' $$ Hgs
  iintro #Hpkg
  wp_apply wp_main accounts names $$ []
  · iframe #
  ipureintro; rfl

end proof

end github_com.iasakura.wandler.cmd.ledger

end Perennial
