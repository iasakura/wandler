/-
The limits of a `Config`, as the program uses them: `withDefaults` replaces each 0 by its default,
and the other functions take the numbers as they are.
-/
module

public import Wandler.Http.Message
public import Wandler.Proof.Chars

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

omit [GooseSemantics] [GooseInterp] in
/-- The limits with the numbers of `config`, where a 0 is not a default but the number 0. -/
def Config.words (config : Config) : Limits where
  head := config.MaxHead'.toNat
  body := config.MaxBody'.toNat
  overhead := config.MaxOverhead'.toNat

theorem wp_orDefault (value byDefault : w64) :
    {{ (True : IProp GF) }} (App (App (Val (@! orDefault)) (Val #value)) (Val #byDefault))
    {{ RET #(if value = W64 0 then byDefault else value); True }} := by
  wp_start
  wp_auto
  by_cases h : value = W64 0
  · rw [decide_true_of h, ite_eq_left h]
    wp_auto
    iapply HΦ; itrivial
  · rw [decide_false_of h, ite_eq_right h]
    wp_auto
    iapply HΦ; itrivial

omit [GooseSemantics] [GooseInterp] in
/-- What `withDefaults` returns. -/
def Config.full (config : Config) : Config where
  MaxHead' := if config.MaxHead' = W64 0 then W64 65536 else config.MaxHead'
  MaxBody' := if config.MaxBody' = W64 0 then W64 1048576 else config.MaxBody'
  MaxOverhead' := if config.MaxOverhead' = W64 0 then W64 1048576 else config.MaxOverhead'
  MaxConns' := if config.MaxConns' = W64 0 then W64 1000 else config.MaxConns'
  MaxLarge' := if config.MaxLarge' = W64 0 then W64 4 else config.MaxLarge'
  MaxWindow' := if config.MaxWindow' = W64 0 then W64 1048576 else config.MaxWindow'
  RequestSeconds' := if config.RequestSeconds' = W64 0 then W64 300 else config.RequestSeconds'
  Log' := config.Log'

theorem wp_withDefaults (config : Config) :
    {{ (True : IProp GF) }} (App (Val (config @!! Config.ty @!! go!"withDefaults")) (Val #()))
    {{ RET #config.full; True }} := by
  wp_start
  wp_auto
  wp_apply wp_orDefault
  wp_apply wp_orDefault
  wp_apply wp_orDefault
  wp_apply wp_orDefault
  wp_apply wp_orDefault
  wp_apply wp_orDefault
  wp_apply wp_orDefault
  rw [show Config.mk _ _ _ _ _ _ _ _ = config.full from rfl]
  iapply HΦ
  itrivial

end github_com.iasakura.wandler

end proof

end Perennial
