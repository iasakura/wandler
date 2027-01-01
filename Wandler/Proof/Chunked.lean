/-
The Go functions that read the lines of a chunked body compute the Lean ones (`readChunkSize` and
`readField` in `Wandler/Http/Message.lean`).
-/
module

public import Wandler.Proof.ChunkExt

@[expose] public section

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.Assumptions]

namespace github_com.iasakura.wandler

open github_com.mit_pdos.perennial.goose.model.strings (wp_string_len)

theorem wp_hexValue (b : w8) (hb : Byte.isHex b = true) :
    {{ (True : IProp GF) }} (App (Val (@! hexValue)) (Val #b))
    {{ RET #(W64 (Wandler.hexDigit b : Int)); True }} := by
  wp_start
  have hrange : (48 ≤ b.toNat ∧ b.toNat ≤ 57) ∨ (65 ≤ b.toNat ∧ b.toNat ≤ 70) ∨
      (97 ≤ b.toNat ∧ b.toNat ≤ 102) := by
    simpa [Byte.isHex, Byte.isDigit, _root_.or_assoc] using hb
  wp_auto
  wp_if_destruct
  · have hd : Wandler.hexDigit b = b.toNat - 48 := by
      unfold Wandler.hexDigit; rw [ite_eq_left (by word)]
    rw [show W64 (uint.Z (b - W8 48)) = W64 (Wandler.hexDigit b : Int) by rw [hd]; word]
    iapply HΦ; itrivial
  wp_if_destruct
  · have hd : Wandler.hexDigit b = b.toNat - 55 := by
      unfold Wandler.hexDigit; rw [ite_eq_right (by word), ite_eq_left (by word)]
    rw [show W64 (uint.Z (b - W8 65 + W8 10)) = W64 (Wandler.hexDigit b : Int) by rw [hd]; word]
    iapply HΦ; itrivial
  · have hd : Wandler.hexDigit b = b.toNat - 87 := by
      unfold Wandler.hexDigit; rw [ite_eq_right (by word), ite_eq_right (by word)]
    rw [show W64 (uint.Z (b - W8 97 + W8 10)) = W64 (Wandler.hexDigit b : Int) by rw [hd]; word]
    iapply HΦ; itrivial

/-- `chunkSize` returns the digits of the size that `readChunkSize` reads. -/
theorem wp_chunkSize (line : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! chunkSize)) (Val #line))
    {{ (digits : GoString) (ok : Bool), RET (PairV #digits #ok);
        ⌜if ok then digits.all Byte.isHex = true ∧
            readChunkSize line = some (hexadecimal digits)
          else readChunkSize line = none⌝ }} := by
  wp_start
  wp_auto
  wp_apply wp_string_len as %Hl
  irename «end» => Hend
  ihave HI : (∃ (pre post : GoString), "i" ∷ i_ptr ↦ W64 (pre.length : Int) ∗
      "%Hs" ∷ ⌜line = pre ++ post⌝ ∗ "%Hhex" ∷ ⌜pre.all Byte.isHex = true⌝ : IProp GF) $$ [i]
  · iexists [], line
    iframe
    ipureintro; exact ⟨rfl, rfl⟩
  wp_for HI
  subst Hs
  wp_join (v := #(post.head?.any Byte.isHex)) at (if: _ then _ else #false) with [i line Hend]
  · cases post with
    | nil =>
      rw [_root_.decide_eq_false (not_index_lt pre)]
      wp_auto
      iframe; ipureintro; rfl
    | cons b post =>
      rw [_root_.decide_eq_true (index_lt Hl)]
      wp_auto
      rw [byte_at Hl]
      wp_auto
      wp_apply wp_isHex
      iframe; ipureintro; rfl
  cases Hpost : post.head?.any Byte.isHex with
  | true =>
    obtain ⟨b, post, rfl⟩ : ∃ b rest, post = b :: rest := by
      cases post with
      | nil => cases Hpost
      | cons b post => exact ⟨b, post, rfl⟩
    have Hb : Byte.isHex b = true := by simpa using Hpost
    rw [loop_true]
    wp_auto
    wp_for_post
    iframe
    iexists pre ++ [b], post
    rw [next_index]
    iframe
    ipureintro
    exact ⟨by simp, by simp [Hhex, Hb]⟩
  | false =>
    rw [loop_false]
    wp_auto
    have Hsize := readChunkSize_eq Hhex Hpost
    by_cases Hempty : pre = []
    · rw [decide_true_of (by rw [Hempty]; rfl)]
      wp_auto
      iapply HΦ
      ipureintro
      exact Hsize.trans (ite_eq_right fun h => h.1 Hempty)
    have Hpos : 0 < pre.length := List.length_pos_iff.2 Hempty
    rw [decide_false_of (by simp only [List.length_append] at Hl; clear Hsize; word)]
    wp_auto
    wp_apply wp_string_len as %-
    rw [slice_from Hl]
    wp_apply wp_isChunkExt
    cases Hext : Wandler.isChunkExt post with
    | false =>
      wp_auto
      iapply HΦ
      ipureintro
      exact Hsize.trans (ite_eq_right fun h => by rw [Hext] at h; cases h.2)
    | true =>
      wp_auto
      rw [slice_to Hl]
      wp_auto
      iapply HΦ
      ipureintro
      exact ⟨Hhex, Hsize.trans (ite_eq_left ⟨Hempty, Hext⟩)⟩

/-- `parseSize` compares before it computes, so nothing overflows, whatever the limit is. -/
theorem wp_parseSize (digits : GoString) (limit : w64) (Hdigits : digits.all Byte.isHex = true) :
    {{ (True : IProp GF) }} (App (App (Val (@! parseSize)) (Val #digits)) (Val #limit))
    {{ (n : w64) (ok : Bool), RET (PairV #n #ok);
        ⌜if ok then n.toNat = hexadecimal digits ∧ hexadecimal digits ≤ limit.toNat
          else limit.toNat < hexadecimal digits⌝ }} := by
  wp_start
  wp_auto
  ihave HI : (∃ (pre post : GoString) (n : w64), "i" ∷ i_ptr ↦ W64 (pre.length : Int) ∗
      "n" ∷ n_ptr ↦ n ∗ "%Hsplit" ∷ ⌜digits = pre ++ post⌝ ∗
      "%Hn" ∷ ⌜n.toNat = hexadecimal pre⌝ ∗
      "%Hpre" ∷ ⌜hexadecimal pre ≤ limit.toNat⌝ : IProp GF) $$ [i n]
  · iexists [], digits, W64 0
    iframe
    ipureintro; simp [hexadecimal]
  wp_for HI
  subst Hsplit
  wp_apply wp_string_len as %Hl
  cases post with
  | nil =>
    rw [loop_end]
    wp_auto
    iapply HΦ
    ipureintro
    simp only [List.append_nil, ↓reduceIte]
    exact ⟨Hn, Hpre⟩
  | cons b post =>
    have Hb : Byte.isHex b = true := List.all_eq_true.1 Hdigits b (by simp)
    have Hdigit : Wandler.hexDigit b < 16 :=
      (by decide +kernel : ∀ b : Wandler.Byte, Byte.isHex b = true → Wandler.hexDigit b < 16) b Hb
    have Hnext := hexadecimal_snoc pre b
    have Hmore : hexadecimal (pre ++ [b]) ≤ hexadecimal (pre ++ b :: post) := by
      rw [show pre ++ b :: post = pre ++ [b] ++ post by simp]
      exact hexadecimal_append _ _
    rw [loop_body Hl]
    wp_auto
    rw [byte_at Hl]
    wp_auto
    wp_apply wp_hexValue b Hb
    generalize Hd : W64 (Wandler.hexDigit b : Int) = d at *
    have Hvalue : d.toNat = Wandler.hexDigit b := by rw [← Hd]; word
    by_cases Hlarge : limit.toNat < d.toNat
    · rw [decide_true_of (by word)]
      wp_auto
      wp_for_post
      iapply HΦ
      ipureintro
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega
    rw [decide_false_of (by word)]
    wp_auto
    have Hquot : uint.Z ((limit - d) / W64 16) = (limit.toNat - d.toNat) / 16 := by word
    by_cases Hmuch : (limit.toNat - d.toNat) / 16 < n.toNat
    · rw [decide_true_of (by rw [Hquot]; word)]
      wp_auto
      wp_for_post
      iapply HΦ
      ipureintro
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega
    rw [decide_false_of (by rw [Hquot]; word)]
    wp_auto
    wp_for_post
    iframe
    iexists pre ++ [b], post, n * W64 16 + d
    rw [next_index]
    iframe
    ipureintro
    refine ⟨by simp, ?_, by omega⟩
    have := limit.isLt
    rw [Hnext, ← Hn, ← Hvalue]
    clear Hl
    word

/-! ## Trailer fields -/

theorem wp_parseField (line : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! parseField)) (Val #line))
    {{ (f : Field) (ok : Bool), RET (PairV #f #ok);
        ⌜if ok then ∃ field, readField line = some field ∧ f = field.toGo
          else readField line = none⌝ }} := by
  wp_start
  generalize Hr : readField line = r
  rw [readField_eq] at Hr
  wp_auto
  wp_apply wp_cutByte as %name %value %ok %Hcut
  rw [show Wandler.cutByte 58 line = _ from Hcut] at Hr
  cases ok with
  | false => wp_auto; iapply HΦ; ipureintro; exact Hr.symm
  | true =>
  simp only [↓reduceIte] at Hr
  wp_auto
  wp_apply wp_isToken
  cases Htoken : decide (name ≠ []) && name.all Byte.isToken with
  | false => wp_auto; iapply HΦ; ipureintro; simp only [Bool.false_eq_true, ↓reduceIte]; grind
  | true =>
  wp_auto
  wp_apply wp_trim
  wp_apply wp_isFieldValue
  cases Hvalue : (Bytes.trim value).all Byte.isFieldValue with
  | false => wp_auto; iapply HΦ; ipureintro; simp only [Bool.false_eq_true, ↓reduceIte]; grind
  | true =>
  wp_auto
  iapply HΦ; ipureintro
  simp only [↓reduceIte]
  exact ⟨⟨name, Bytes.trim value⟩, by grind, rfl⟩

end github_com.iasakura.wandler

end proof

end Perennial
