/-
The Go functions that read a chunked body compute the Lean ones (`readChunks` in
`Wandler/Http/Message.lean`).
-/
module

public import Wandler.Proof.Uri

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
    {{ RET #(W64 (hexDigit b : Int)); True }} := by
  wp_start
  have hrange : (48 ≤ b.toNat ∧ b.toNat ≤ 57) ∨ (65 ≤ b.toNat ∧ b.toNat ≤ 70) ∨
      (97 ≤ b.toNat ∧ b.toNat ≤ 102) := by
    simpa [Byte.isHex, Byte.isDigit, or_assoc] using hb
  wp_auto
  wp_if_destruct
  · have hd : hexDigit b = b.toNat - 48 := by
      unfold hexDigit; rw [ite_eq_left (by word)]
    rw [show W64 (uint.Z (b - W8 48)) = W64 (hexDigit b : Int) by rw [hd]; word]
    iapply HΦ; itrivial
  wp_if_destruct
  · have hd : hexDigit b = b.toNat - 55 := by
      unfold hexDigit; rw [ite_eq_right (by word), ite_eq_left (by word)]
    rw [show W64 (uint.Z (b - W8 65 + W8 10)) = W64 (hexDigit b : Int) by rw [hd]; word]
    iapply HΦ; itrivial
  · have hd : hexDigit b = b.toNat - 87 := by
      unfold hexDigit; rw [ite_eq_right (by word), ite_eq_right (by word)]
    rw [show W64 (uint.Z (b - W8 97 + W8 10)) = W64 (hexDigit b : Int) by rw [hd]; word]
    iapply HΦ; itrivial

theorem wp_chunkedEnd (body s : GoString) :
    {{ (True : IProp GF) }} (App (App (Val (@! chunkedEnd)) (Val #body)) (Val #s))
    {{ (verdict : w64) (data rest : GoString), RET (PairV (PairV #verdict #data) #rest);
        ⌜match Wandler.readEnd body s with
          | .more => verdict = W64 0
          | .bad => verdict = W64 1
          | .done data' rest' => verdict = W64 2 ∧ data = data' ∧ rest = rest'⌝ }} := by
  wp_start
  unfold needMore refused complete
  wp_auto
  match s with
  | [] =>
    rw [decide_true_of rfl]
    wp_auto
    iapply HΦ
    ipureintro; rfl
  | [b] =>
    rw [decide_false_of (by simp)]
    wp_auto
    by_cases Hb : b = W8 13
    · rw [decide_true_of Hb]
      wp_auto
      wp_apply wp_string_len as %-
      rw [decide_true_of (by rfl)]
      wp_auto
      iapply HΦ
      ipureintro; subst Hb; rfl
    · rw [decide_false_of Hb]
      wp_auto
      iapply HΦ
      ipureintro
      show (match (if b = 13 then Parse.more else Parse.bad : Parse Bytes) with
        | .more => _ | .bad => _ | .done _ _ => _)
      rw [ite_eq_right (show ¬ b = 13 from Hb)]
  | b :: b' :: rest =>
    rw [decide_false_of (by simp)]
    wp_auto
    by_cases Hb : b = W8 13
    case neg =>
      rw [decide_false_of Hb]
      wp_auto
      iapply HΦ
      ipureintro
      show (match (if b = 13 ∧ b' = 10 then Parse.done body rest else Parse.bad : Parse Bytes) with
        | .more => _ | .bad => _ | .done _ _ => _)
      rw [ite_eq_right (show ¬ (b = 13 ∧ b' = 10) from fun h => Hb h.1)]
    rw [decide_true_of Hb]
    wp_auto
    wp_apply wp_string_len as %Hl
    rw [decide_false_of (by simp only [List.length_cons] at Hl ⊢; word)]
    wp_auto
    by_cases Hb' : b' = W8 10
    case neg =>
      rw [decide_false_of Hb']
      wp_auto
      iapply HΦ
      ipureintro
      show (match (if b = 13 ∧ b' = 10 then Parse.done body rest else Parse.bad : Parse Bytes) with
        | .more => _ | .bad => _ | .done _ _ => _)
      rw [ite_eq_right (show ¬ (b = 13 ∧ b' = 10) from fun h => Hb' h.2)]
    rw [decide_true_of Hb']
    wp_auto
    wp_apply wp_string_len as %-
    rw [slice_from_two (r := rest) Hl (by simp) rfl]
    wp_auto
    iapply HΦ
    ipureintro
    subst Hb Hb'
    exact ⟨rfl, rfl, rfl⟩

theorem wp_chunkSize (s : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! chunkSize)) (Val #s))
    {{ (verdict n : w64) (rest : GoString), RET (PairV (PairV #verdict #n) #rest);
        ⌜match Wandler.readChunkSize s with
          | .more => verdict = W64 0
          | .bad => verdict = W64 1
          | .done size rest' =>
            verdict = W64 2 ∧ n = W64 (size : Int) ∧ size < 2 ^ 64 ∧ rest = rest'⌝ }} := by
  wp_start
  generalize Hres : Wandler.readChunkSize s = result
  unfold needMore refused complete
  wp_auto
  wp_apply wp_string_len as %Hl
  irename «end» => Hend
  ihave HI : (∃ (pre post : GoString), "i" ∷ i_ptr ↦ W64 (pre.length : Int) ∗
      "n" ∷ n_ptr ↦ W64 (hexadecimal pre : Int) ∗
      "%Hs" ∷ ⌜s = pre ++ post⌝ ∗
      "%Hpre" ∷ ⌜pre.all Byte.isHex = true ∧ pre.length ≤ 16⌝ : IProp GF) $$ [i n]
  · iexists [], s
    iframe
    ipureintro; simp
  wp_for HI
  subst Hs
  wp_join (v := #(post.head?.any Byte.isHex)) at (if: _ then _ else #false) with [i n s Hend]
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
  cases Hhex : post.head?.any Byte.isHex with
  | true =>
    obtain ⟨b, post, rfl⟩ : ∃ b rest, post = b :: rest := by
      cases post with
      | nil => cases Hhex
      | cons b post => exact ⟨b, post, rfl⟩
    have Hb : Byte.isHex b = true := by simpa using Hhex
    rw [loop_true]
    wp_auto
    by_cases H16 : pre.length = 16
    · rw [decide_true_of (by rw [H16]; rfl)]
      wp_auto
      wp_for_post
      iapply HΦ
      ipureintro
      rw [← Hres, readChunkSize_long Hpre.1 Hb H16]
    · rw [decide_false_of (by have := Hpre.2; word)]
      wp_auto
      rw [byte_at Hl]
      wp_auto
      wp_apply wp_hexValue b Hb
      wp_for_post
      iframe
      iexists pre ++ [b], post
      rw [next_index, show W64 (hexadecimal pre : Int) * W64 16 + W64 (hexDigit b : Int) =
        W64 (hexadecimal (pre ++ [b]) : Int) by rw [hexadecimal_snoc]; word]
      iframe
      ipureintro
      refine ⟨by simp, by simp [Hpre.1, Hb], ?_⟩
      have := Hpre.2
      simp only [List.length_append, List.length_singleton]
      omega
  | false =>
    rw [loop_false]
    rw [readChunkSize_eq Hpre.1 Hhex Hpre.2] at Hres
    have Hsize : hexadecimal pre < 2 ^ 64 :=
      Nat.lt_of_lt_of_le (hexadecimal_lt Hpre.1)
        (Nat.pow_le_pow_right (by decide) Hpre.2 : 16 ^ pre.length ≤ 16 ^ 16)
    wp_auto
    match post, Hl, Hres with
    | [], _, Hres =>
      rw [decide_true_of (by simp)]
      wp_auto
      iapply HΦ
      ipureintro; subst Hres; rfl
    | [b], Hl, Hres =>
      rw [decide_false_of (by
        simp only [List.length_append, List.length_cons, List.length_nil] at Hl ⊢; word)]
      wp_auto
      rw [byte_at Hl]
      wp_auto
      by_cases Hb : b = W8 13
      · rw [decide_true_of Hb]
        wp_auto
        rw [decide_true_of (by
          simp only [List.length_append, List.length_cons, List.length_nil] at Hl ⊢; word)]
        wp_auto
        iapply HΦ
        ipureintro; subst Hres
        show (match (if b = 13 then Parse.more else Parse.bad : Parse Nat) with
          | .more => _ | .bad => _ | .done _ _ => _)
        rw [ite_eq_left (show b = 13 from Hb)]
      · rw [decide_false_of Hb]
        wp_auto
        iapply HΦ
        ipureintro; subst Hres
        show (match (if b = 13 then Parse.more else Parse.bad : Parse Nat) with
          | .more => _ | .bad => _ | .done _ _ => _)
        rw [ite_eq_right (show ¬ b = 13 from Hb)]
    | b :: b' :: rest, Hl, Hres =>
      have Hlen : pre.length + rest.length + 2 < 2 ^ 63 := by
        simp only [List.length_append, List.length_cons] at Hl; omega
      have Hbad : ¬ (b = 13 ∧ b' = 10 ∧ pre ≠ []) → result = .bad := by
        intro h; rw [← Hres]; exact ite_eq_right h
      have Hgood : b = 13 ∧ b' = 10 ∧ pre ≠ [] → result = .done (hexadecimal pre) rest := by
        intro h; rw [← Hres]; exact ite_eq_left h
      rw [decide_false_of (by simp only [List.length_append, List.length_cons]; word)]
      wp_auto
      rw [byte_at Hl]
      wp_auto
      by_cases Hb : b = W8 13
      case neg =>
        rw [decide_false_of Hb]
        wp_auto
        iapply HΦ
        ipureintro; rw [Hbad fun h => Hb h.1]
      rw [decide_true_of Hb]
      wp_auto
      rw [decide_false_of (by simp only [List.length_append, List.length_cons]; word)]
      wp_auto
      rw [byte_at_word (k := pre.length + 1) (b := b') (by word) (by simp)]
      wp_auto
      by_cases Hb' : b' = W8 10
      case neg =>
        rw [decide_false_of Hb']
        wp_auto
        iapply HΦ
        ipureintro; rw [Hbad fun h => Hb' h.2.1]
      rw [decide_true_of Hb']
      wp_auto
      by_cases Hempty : pre = []
      · rw [decide_true_of (by rw [Hempty]; rfl)]
        wp_auto
        iapply HΦ
        ipureintro; rw [Hbad fun h => h.2.2 Hempty]
      · have Hpos : 0 < pre.length := List.length_pos_iff.2 Hempty
        rw [decide_false_of (by word)]
        wp_auto
        wp_apply wp_string_len as %-
        rw [slice_from_word (k := pre.length + 2) (r := rest) Hl (by word)
          (by simp only [List.length_append, List.length_cons]; omega) (by simp)]
        wp_auto
        iapply HΦ
        ipureintro; rw [Hgood ⟨Hb, Hb', Hempty⟩]
        exact ⟨rfl, rfl, Hsize, rfl⟩

end github_com.iasakura.wandler

end proof

end Perennial
