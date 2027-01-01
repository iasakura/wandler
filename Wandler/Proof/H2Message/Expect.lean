/-
`expect: 100-continue` in HTTP/2: the Go code finds it in the header section of a request
(`h2message.go`), as it does in the head of a request of HTTP/1.1 (`Wandler/Proof/Expect.lean`).
-/
module

public import Wandler.Http.H2.Message
public import Wandler.Proof.Expect
public import Wandler.Proof.Hpack.Static

@[expose] public section

noncomputable section

namespace Wandler

theorem H2.expectsContinue_iff (fields : List Field) :
    H2.ExpectsContinue fields ↔ fields.any Field.expectsContinue = true := by
  rw [← any_expectsContinue, List.any_eq_true, H2.ExpectsContinue]
  simp only [decide_eq_true_eq]

end Wandler

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.Assumptions]

namespace github_com.iasakura.wandler

/-- `h2ExpectsContinue` computes the specification's `ExpectsContinue`. -/
theorem wp_h2ExpectsContinue (s : GoSlice) (fields : List Wandler.Field) (dq : DFrac) :
    {{ (s ↦*{dq} fields.map Wandler.Field.toHpack : IProp GF) }}
      (App (Val (@! h2ExpectsContinue)) (Val #s))
    {{ RET #(decide (H2.ExpectsContinue fields));
        s ↦*{dq} fields.map Wandler.Field.toHpack }} := by
  wp_start as Hs
  rw [show decide (H2.ExpectsContinue fields) = fields.any Wandler.Field.expectsContinue by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, H2.expectsContinue_iff]]
  wp_auto
  ihave %Hlen := ownSlice_len $$ Hs
  have Hlen' : fields.length = sint.nat s.len ∧ fields.length < 2 ^ 63 := by
    simp only [List.length_map] at Hlen; constructor <;> word
  clear Hlen
  ihave HI : (∃ (before after : List Wandler.Field) (f : hpack.Field),
      "i" ∷ i_ptr ↦ W64 (before.length : Int) ∗ "f" ∷ f_ptr ↦ f ∗
      "%Hsplit" ∷ ⌜fields = before ++ after⌝ ∗
      "%Hbefore" ∷ ⌜before.any Wandler.Field.expectsContinue = false⌝ : IProp GF) $$ [i f]
  · iexists [], fields, _
    iframe
    ipureintro; exact ⟨rfl, rfl⟩
  wp_for HI
  cases after with
  | nil =>
    rw [List.append_nil] at Hsplit
    rw [loop_off (by rw [← Hsplit]; word)]
    wp_auto
    rw [Hsplit, Hbefore]
    iapply HΦ $$ Hs
  | cons field after =>
    have Hlt : before.length + after.length + 1 = fields.length := by simp [Hsplit]; omega
    rw [loop_on (by word)]
    wp_auto
    have Hi : sint.Z (W64 (before.length : Int)) = (before.length : Int) := by word
    rw [ite_eq_left (by word)]
    wp_apply wp_load_slice_index s _ _ _ field.toHpack (by omega) $$ [Hs] as Hs
    · iframe Hs
      ipureintro
      rw [Hi, Hsplit]; simp
    wp_apply wp_equalLower
    wp_join (v := #field.expectsContinue) at (if: _ then _ else #false) with [f]
    · rw [Wandler.Field.expectsContinue, show ascii "expect" = go!"expect" by decide,
        show ascii "100-continue" = go!"100-continue" by decide]
      by_cases Hname : Bytes.toLower field.name = go!"expect"
      · erw [decide_true_of Hname]
        wp_auto
        wp_apply wp_equalLower
        iframe
        ipureintro; simp
      · erw [decide_false_of Hname]
        wp_auto
        iframe
        ipureintro; simp
    cases Hexpects : field.expectsContinue with
    | true =>
      wp_auto
      wp_for_post
      rw [show fields.any Wandler.Field.expectsContinue = true by simp [Hsplit, Hexpects]]
      iapply HΦ $$ Hs
    | false =>
      wp_auto
      wp_for_post
      iframe
      iexists before ++ [field], after, field.toHpack
      rw [show W64 (before.length : Int) + W64 1 = W64 ((before ++ [field]).length : Int) by
        simp only [List.length_append, List.length_singleton]; word]
      iframe
      ipureintro
      exact ⟨by simp [Hsplit], by simp [Hbefore, Hexpects]⟩

end github_com.iasakura.wandler

end proof

end Perennial
