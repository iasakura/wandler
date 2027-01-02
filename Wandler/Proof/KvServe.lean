/-
`serve.Run` of package kv/serve, the main function of a program that serves an application whose data is all in a
database.

`StoredApp.wp_Run`: if `newMux` makes a handler that follows the application, then `Run` runs without a panic, and answers
the requests as the application does. A program calls `Run` in its `main`, and `StoredApp.wp_goProgram`
(`Wandler/App/StoredNodes.lean`) makes of that what holds in every execution of any number of processes.
-/
module

public import Perennial.Proof.arbitraryString
public import Wandler.App.StoredNodes
public import Wandler.Proof.Health
public import Wandler.Proof.Init
public import Wandler.Proof.Program
public import Wandler.Proof.Tcp
public import Wandler.GeneratedProof.github_com.iasakura.wandler.kv.serve

@[expose] public section

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.kv.serve.Assumptions]

namespace github_com.iasakura.wandler.kv.serve

package_initialization pkg_id.github_com.iasakura.wandler.kv.serve

variable [HasExt tcpExt] [HasExt kvExt]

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
theorem wp_configure (first : GoSlice) :
    {{ (True : IProp GF) }} (App (Val (@! configure)) (Val #first))
    {{ (address : GoString), RET #address; True }} := by
  wp_start
  wp_apply fmt.wp_arbitraryString as %address -
  iapply HΦ; itrivial

/-! ## Run -/

/-- `serve.Run(newMux, first)`, for an application `S` with its data in the database. -/
theorem _root_.Wandler.StoredApp.wp_Run (S : StoredApp) [Pos.Countable S.app.State] [Pos.Countable S.app.Result]
    (names : AppNames) (newMux : GoFunc) (first : GoSlice) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.kv.serve ∗
        S.app.httpShared names ∗
        □ (∀ (stop : GoFunc) (health : Loc), {{ isStop stop ∗ wandler.isHealth health }}
          (App (App (Val #newMux) (Val #stop)) (Val #health)) {{ (m : Loc), RET #m; S.app.serves names m }}) }}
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
  wp_apply S.app.wp_Serve names l m $$ [$Hhttp $Hserves]
  iapply HΦ; itrivial

end github_com.iasakura.wandler.kv.serve

end proof

end Perennial
