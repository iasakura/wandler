/-
What a program needs to know of the package `observe`, for its `Config.Log`: the functions return. They
are trusted, and their models do nothing else (`Wandler/TrustedCode/…/observe.lean`).
-/
module

public import Wandler.GeneratedProof.github_com.iasakura.wandler.observe
public import Wandler.Proof.Init
public import Wandler.Spec.Serve

@[expose] public section

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.iasakura.wandler.observe

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.observe.Assumptions]

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.github_com.iasakura.wandler.observe :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.github_com.iasakura.wandler.observe :=
  build_get_is_pkg_init_wf

omit [HasExt tcpExt] in
theorem wp_initialize' (table : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.github_com.iasakura.wandler.observe table) :
    {{ ownInitializing table }}
      (App (Val initialize') (Val #()))
    {{ RET #(); ownInitializing table ∗
        isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.observe }} := by
  wp_start as Hown
  iapply wp_package_init (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  wp_apply wandler.wp_initialize' _ Hinit.2.1 $$ Hown as ⟨Hown, #Hwandler⟩
  iframe Hown
  is_pkg_init_finish

omit [HasExt tcpExt] in
theorem wp_Count (e : wandler.LogEntry) :
    {{ (True : IProp GF) }} (App (Val (@! Count)) (Val #e)) {{ RET #(); True }} := by
  wp_start
  iapply HΦ; itrivial

omit [HasExt tcpExt] in
theorem wp_Print (e : wandler.LogEntry) :
    {{ (True : IProp GF) }} (App (Val (@! Print)) (Val #e)) {{ RET #(); True }} := by
  wp_start
  iapply HΦ; itrivial

omit [HasExt tcpExt] in
theorem wp_Event (name : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! Event)) (Val #name)) {{ RET #(); True }} := by
  wp_start
  iapply HΦ; itrivial

omit [HasExt tcpExt] in
/-- `Serve` listens on a port for the operators, or fails. Nothing is known of what it does there. -/
theorem wp_Serve (addr : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! Serve)) (Val #addr))
    {{ (ok : Bool), RET #ok; True }} := by
  wp_start
  wp_apply wp_ArbitraryInt as %answer _
  wp_pures
  iapply HΦ; itrivial

omit [HasExt tcpExt] in
/-- A program may give `Count` itself to `Config.Log`. -/
theorem Count_isLog : ⊢ isLog (GF := GF) (functions Count []) := by
  unfold isLog
  iright
  iintro !> %e %Φ !> - HΦ
  wp_apply wp_Count
  iapply HΦ; itrivial

end proof

end github_com.iasakura.wandler.observe

end Perennial
