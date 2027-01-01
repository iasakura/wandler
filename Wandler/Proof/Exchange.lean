/-
The functions of `exchange.go`, which tell `Config.Log` of each response. They change nothing that the
server relies on, whatever they say: the clock may show any number.
-/
module

public import Wandler.Proof.Render
public import Wandler.Spec.Serve

@[expose] public section

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.Assumptions]

namespace github_com.iasakura.wandler

theorem wp_ticks :
    {{ (True : IProp GF) }} (App (Val (@! ticks)) (Val #()))
    {{ (now : w64), RET #now; (True : IProp GF) }} := by
  wp_start
  wp_apply wp_ArbitraryInt as %now
  iapply HΦ

theorem wp_pathOf (target : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! pathOf)) (Val #target))
    {{ (path : GoString), RET #path; (True : IProp GF) }} := by
  wp_start as -
  wp_auto
  wp_apply wp_cutByte as %path %after %found -
  cases found with
  | false => wp_auto; iapply HΦ; itrivial
  | true => wp_auto; iapply HΦ; itrivial

theorem wp_arrived (log : GoFunc) (method target proto : GoString) :
    {{ (True : IProp GF) }}
      (App (App (App (App (Val (@! arrived)) (Val #log)) (Val #method)) (Val #target)) (Val #proto))
    {{ (e : Exchange), RET #e; (True : IProp GF) }} := by
  wp_start as -
  wp_auto
  by_cases isNil : log = func.nil
  · rw [decide_true_of isNil]
    wp_auto
    iapply HΦ; itrivial
  rw [decide_false_of isNil]
  wp_auto
  wp_apply wp_pathOf as %path -
  wp_apply wp_ticks as %now -
  iapply HΦ; itrivial

theorem wp_refusing (log : GoFunc) (proto : GoString) :
    {{ (True : IProp GF) }} (App (App (Val (@! refusing)) (Val #log)) (Val #proto))
    {{ (e : Exchange), RET #e; (True : IProp GF) }} := by
  wp_start as -
  wp_auto
  by_cases isNil : log = func.nil
  · rw [decide_true_of isNil]
    wp_auto
    iapply HΦ; itrivial
  rw [decide_false_of isNil]
  wp_auto
  wp_apply wp_ticks as %now -
  iapply HΦ; itrivial

theorem wp_conclude (log : GoFunc) (e : Exchange) (status sent : w64) (cut : Bool) :
    {{ (isLog log : IProp GF) }}
      (App (App (App (App (App (Val (@! conclude)) (Val #log)) (Val #e)) (Val #status)) (Val #sent))
        (Val #cut))
    {{ RET #(); (True : IProp GF) }} := by
  wp_start as #Hlog
  wp_auto
  by_cases isNil : log = func.nil
  · rw [decide_true_of isNil]
    wp_auto
    iapply HΦ; itrivial
  rw [decide_false_of isNil]
  wp_auto
  wp_apply wp_ticks as %now -
  unfold isLog
  icases Hlog with (%h | #Hlog)
  · exact absurd h isNil
  wp_apply Hlog
  iapply HΦ; itrivial

theorem wp_sentBytes (sent : Bool) (status size : w64) (headOnly : Bool) :
    {{ (True : IProp GF) }}
      (App (App (App (App (Val (@! sentBytes)) (Val #sent)) (Val #status)) (Val #size))
        (Val #headOnly))
    {{ (n : w64), RET #n; (True : IProp GF) }} := by
  wp_start as -
  wp_auto
  cases sent with
  | false => wp_auto; iapply HΦ; itrivial
  | true =>
  wp_auto
  cases headOnly with
  | true => wp_auto; iapply HΦ; itrivial
  | false =>
  wp_auto
  wp_apply wp_noBody
  cases Bool.or (decide (status = W64 204)) (decide (status = W64 304)) with
  | true => wp_auto; iapply HΦ; itrivial
  | false => wp_auto; iapply HΦ; itrivial

end github_com.iasakura.wandler

end proof

end Perennial
