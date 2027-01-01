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

/-- `chunkSize` returns the size that `readChunkSize` reads, if it is at most `maxBody`. -/
theorem wp_chunkSize (line : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! chunkSize)) (Val #line))
    {{ (n : w64) (ok : Bool), RET (PairV #n #ok);
        ⌜if ok then ∃ size, readChunkSize line = some size ∧ n = W64 (size : Int) ∧
            size ≤ Wandler.maxBody
          else ∀ size, readChunkSize line = some size → Wandler.maxBody < size⌝ }} := by
  wp_start
  unfold Wandler.maxBody
  wp_auto
  wp_apply wp_string_len as %Hl
  irename «end» => Hend
  ihave HI : (∃ (pre post : GoString), "i" ∷ i_ptr ↦ W64 (pre.length : Int) ∗
      "n" ∷ n_ptr ↦ W64 (hexadecimal pre : Int) ∗
      "%Hs" ∷ ⌜line = pre ++ post⌝ ∗
      "%Hpre" ∷ ⌜pre.all Byte.isHex = true ∧ hexadecimal pre ≤ 1048576⌝ : IProp GF) $$ [i n]
  · iexists [], line
    iframe
    ipureintro; exact ⟨rfl, rfl, Nat.zero_le _⟩
  wp_for HI
  obtain ⟨Hhex, Hmax⟩ := Hpre
  subst Hs
  wp_join (v := #(post.head?.any Byte.isHex)) at (if: _ then _ else #false) with [i n line Hend]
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
    have Hdigit : Wandler.hexDigit b < 16 :=
      (by decide : ∀ b : Wandler.Byte, Byte.isHex b = true → Wandler.hexDigit b < 16) b Hb
    have Hnext : (pre ++ [b]).all Byte.isHex = true := by simp [Hhex, Hb]
    rw [loop_true]
    wp_auto
    rw [byte_at Hl]
    wp_auto
    wp_apply wp_hexValue b Hb
    rw [show W64 (hexadecimal pre : Int) * W64 16 + W64 (Wandler.hexDigit b : Int) =
      W64 (hexadecimal (pre ++ [b]) : Int) by rw [hexadecimal_snoc]; word]
    have Hlt : hexadecimal (pre ++ [b]) < 2 ^ 32 := by rw [hexadecimal_snoc]; omega
    by_cases Hbig : 1048576 < hexadecimal (pre ++ [b])
    · rw [decide_true_of (by word)]
      wp_auto
      wp_for_post
      iapply HΦ
      ipureintro
      intro size Hsize
      rw [show pre ++ b :: post = pre ++ [b] ++ post by simp] at Hsize
      exact Nat.lt_of_lt_of_le Hbig (readChunkSize_le Hnext Hsize)
    · rw [decide_false_of (by word)]
      wp_auto
      wp_for_post
      iframe
      iexists pre ++ [b], post
      rw [next_index]
      iframe
      ipureintro
      exact ⟨by simp, Hnext, Nat.le_of_not_lt Hbig⟩
  | false =>
    rw [loop_false]
    wp_auto
    have Hsize := readChunkSize_eq Hhex Hpost
    by_cases Hempty : pre = []
    · rw [decide_true_of (by rw [Hempty]; rfl)]
      wp_auto
      iapply HΦ
      ipureintro
      intro size h
      rw [Hsize, ite_eq_right fun h => h.1 Hempty] at h
      cases h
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
      intro size h
      rw [Hsize, ite_eq_right fun h => by rw [Hext] at h; cases h.2] at h
      cases h
    | true =>
      wp_auto
      iapply HΦ
      ipureintro
      exact ⟨_, by rw [Hsize, ite_eq_left ⟨Hempty, Hext⟩], rfl, Hmax⟩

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
