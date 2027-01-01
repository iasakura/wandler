/-
The Go functions that read the lines of a chunked body compute the Lean ones (`readChunkSize` and
`readEnd` in `Wandler/Http/Message.lean`).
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

theorem wp_chunkedEnd (s : GoSlice) (body buf : Bytes) :
    {{ (s ↦* buf : IProp GF) }} (App (Val (@! chunkedEnd)) (Val #s))
    {{ (verdict : w64), RET #verdict;
        s ↦* buf ∗ ⌜match Wandler.readEnd body buf with
          | .more => verdict = W64 0
          | .bad => verdict = W64 1
          | .done data rest => verdict = W64 2 ∧ data = body ∧ buf = crlf ++ rest⌝ }} := by
  wp_start as Hs
  icases ownSlice_len $$ Hs with %Hlen
  unfold needMore refused complete
  wp_auto
  match buf with
  | [] =>
    rw [decide_true_of (by simp only [List.length_nil] at Hlen; word)]
    wp_auto
    iapply HΦ
    iframe
    ipureintro; rfl
  | [b] =>
    simp only [List.length_cons, List.length_nil] at Hlen
    rw [decide_false_of (by word)]
    wp_auto
    rw [ite_eq_left (by word)]
    wp_apply wp_load_slice_index s _ _ _ b (by word) $$ [$Hs] as Hs
    · ipureintro; rfl
    by_cases Hb : b = W8 13
    · rw [decide_true_of Hb]
      wp_auto
      rw [decide_true_of (by word)]
      wp_auto
      iapply HΦ
      iframe
      ipureintro; subst Hb; rfl
    · rw [decide_false_of Hb]
      wp_auto
      iapply HΦ
      iframe
      ipureintro
      show (match (if b = 13 then Parse.more else Parse.bad : Parse Bytes) with
        | .more => _ | .bad => _ | .done _ _ => _)
      rw [ite_eq_right (show ¬ b = 13 from Hb)]
  | b :: b' :: rest =>
    simp only [List.length_cons] at Hlen
    rw [decide_false_of (by word)]
    wp_auto
    rw [ite_eq_left (by word)]
    wp_apply wp_load_slice_index s _ _ _ b (by word) $$ [$Hs] as Hs
    · ipureintro; rfl
    have Hbad : ¬ (b = 13 ∧ b' = 10) → Wandler.readEnd body (b :: b' :: rest) = .bad :=
      fun h => ite_eq_right h
    by_cases Hb : b = W8 13
    case neg =>
      rw [decide_false_of Hb]
      wp_auto
      iapply HΦ
      iframe
      ipureintro; rw [Hbad fun h => Hb h.1]
    rw [decide_true_of Hb]
    wp_auto
    rw [decide_false_of (by word)]
    wp_auto
    rw [ite_eq_left (by word)]
    wp_apply wp_load_slice_index s _ _ _ b' (by word) $$ [$Hs] as Hs
    · ipureintro; rfl
    by_cases Hb' : b' = W8 10
    case neg =>
      rw [decide_false_of Hb']
      wp_auto
      iapply HΦ
      iframe
      ipureintro; rw [Hbad fun h => Hb' h.2]
    rw [decide_true_of Hb']
    wp_auto
    iapply HΦ
    iframe
    ipureintro
    subst Hb Hb'
    exact ⟨rfl, rfl, rfl⟩

theorem wp_chunkSize (s : GoSlice) (buf : Bytes) :
    {{ (s ↦* buf : IProp GF) }} (App (Val (@! chunkSize)) (Val #s))
    {{ (verdict n start : w64), RET (PairV (PairV #verdict #n) #start);
        s ↦* buf ∗ ⌜match Wandler.readChunkSize buf with
          | .more => verdict = W64 0
          | .bad => verdict = W64 1
          | .done size rest => verdict = W64 2 ∧ n = W64 (size : Int) ∧ size < 2 ^ 64 ∧
              ∃ line, buf = line ++ rest ∧ start = W64 (line.length : Int)⌝ }} := by
  wp_start as Hs
  generalize Hres : Wandler.readChunkSize buf = result
  icases ownSlice_len $$ Hs with %Hlen
  unfold needMore refused complete
  wp_auto
  irename «end» => Hend
  ihave HI : (∃ (pre post : Bytes), "i" ∷ i_ptr ↦ W64 (pre.length : Int) ∗
      "n" ∷ n_ptr ↦ W64 (hexadecimal pre : Int) ∗ "Hs" ∷ s ↦* buf ∗
      "%Hbuf" ∷ ⌜buf = pre ++ post⌝ ∗
      "%Hpre" ∷ ⌜pre.all Byte.isHex = true ∧ pre.length ≤ 16⌝ : IProp GF) $$ [i n Hs]
  · iexists [], buf
    iframe
    ipureintro; simp
  wp_for HI
  subst Hbuf
  have Hat (k : Nat) : (pre ++ post)[pre.length + k]? = post[k]? := by
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  rw [List.length_append] at Hlen
  wp_join (v := #(post.head?.any Byte.isHex)) at (if: _ then _ else #false) with [i n buf Hend Hs]
  · cases post with
    | nil =>
      rw [decide_false_of (by simp only [List.length_nil] at Hlen; word)]
      wp_auto
      iframe; ipureintro; rfl
    | cons b post =>
      simp only [List.length_cons] at Hlen
      rw [decide_true_of (by word)]
      wp_auto
      rw [ite_eq_left (by word)]
      wp_apply wp_load_slice_index s _ _ _ b (by word) $$ [$Hs] as Hs
      · ipureintro
        rw [show (sint.Z (W64 (pre.length : Int))).toNat = pre.length + 0 by word, Hat]; rfl
      wp_apply wp_isHex
      iframe; ipureintro; rfl
  cases Hhex : post.head?.any Byte.isHex with
  | true =>
    obtain ⟨b, post, rfl⟩ : ∃ b rest, post = b :: rest := by
      cases post with
      | nil => cases Hhex
      | cons b post => exact ⟨b, post, rfl⟩
    have Hb : Byte.isHex b = true := by simpa using Hhex
    simp only [List.length_cons] at Hlen
    rw [loop_true]
    wp_auto
    by_cases H16 : pre.length = 16
    · rw [decide_true_of (by rw [H16]; rfl)]
      wp_auto
      wp_for_post
      iapply HΦ
      iframe
      ipureintro
      rw [← Hres, readChunkSize_long Hpre.1 Hb H16]
    · rw [decide_false_of (by have := Hpre.2; word)]
      wp_auto
      rw [ite_eq_left (by word)]
      wp_apply wp_load_slice_index s _ _ _ b (by word) $$ [$Hs] as Hs
      · ipureintro
        rw [show (sint.Z (W64 (pre.length : Int))).toNat = pre.length + 0 by word, Hat]; rfl
      wp_apply wp_hexValue b Hb
      wp_for_post
      iframe
      iexists pre ++ [b], post
      rw [next_index, show W64 (hexadecimal pre : Int) * W64 16 + W64 (Wandler.hexDigit b : Int) =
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
    match post, Hlen, Hres, Hat with
    | [], Hlen, Hres, _ =>
      rw [decide_true_of (by simp only [List.length_nil] at Hlen; word)]
      wp_auto
      iapply HΦ
      iframe
      ipureintro; subst Hres; rfl
    | [b], Hlen, Hres, Hat =>
      simp only [List.length_cons, List.length_nil] at Hlen
      rw [decide_false_of (by word)]
      wp_auto
      rw [ite_eq_left (by word)]
      wp_apply wp_load_slice_index s _ _ _ b (by word) $$ [$Hs] as Hs
      · ipureintro
        rw [show (sint.Z (W64 (pre.length : Int))).toNat = pre.length + 0 by word, Hat]; rfl
      by_cases Hb : b = W8 13
      · rw [decide_true_of Hb]
        wp_auto
        rw [decide_true_of (by word)]
        wp_auto
        iapply HΦ
        iframe
        ipureintro; subst Hres
        show (match (if b = 13 then Parse.more else Parse.bad : Parse Nat) with
          | .more => _ | .bad => _ | .done _ _ => _)
        rw [ite_eq_left (show b = 13 from Hb)]
      · rw [decide_false_of Hb]
        wp_auto
        iapply HΦ
        iframe
        ipureintro; subst Hres
        show (match (if b = 13 then Parse.more else Parse.bad : Parse Nat) with
          | .more => _ | .bad => _ | .done _ _ => _)
        rw [ite_eq_right (show ¬ b = 13 from Hb)]
    | b :: b' :: rest, Hlen, Hres, Hat =>
      simp only [List.length_cons] at Hlen
      have Hbad : ¬ (b = 13 ∧ b' = 10 ∧ pre ≠ []) → result = .bad := by
        intro h; rw [← Hres]; exact ite_eq_right h
      have Hgood : b = 13 ∧ b' = 10 ∧ pre ≠ [] → result = .done (hexadecimal pre) rest := by
        intro h; rw [← Hres]; exact ite_eq_left h
      rw [decide_false_of (by word)]
      wp_auto
      rw [ite_eq_left (by word)]
      wp_apply wp_load_slice_index s _ _ _ b (by word) $$ [$Hs] as Hs
      · ipureintro
        rw [show (sint.Z (W64 (pre.length : Int))).toNat = pre.length + 0 by word, Hat]; rfl
      by_cases Hb : b = W8 13
      case neg =>
        rw [decide_false_of Hb]
        wp_auto
        iapply HΦ
        iframe
        ipureintro; rw [Hbad fun h => Hb h.1]
      rw [decide_true_of Hb]
      wp_auto
      rw [decide_false_of (by word)]
      wp_auto
      rw [ite_eq_left (by word)]
      wp_apply wp_load_slice_index s _ _ _ b' (by word) $$ [$Hs] as Hs
      · ipureintro
        rw [show (sint.Z (W64 (pre.length : Int) + W64 1)).toNat = pre.length + 1 by word, Hat]
        rfl
      by_cases Hb' : b' = W8 10
      case neg =>
        rw [decide_false_of Hb']
        wp_auto
        iapply HΦ
        iframe
        ipureintro; rw [Hbad fun h => Hb' h.2.1]
      rw [decide_true_of Hb']
      wp_auto
      by_cases Hempty : pre = []
      · rw [decide_true_of (by rw [Hempty]; rfl)]
        wp_auto
        iapply HΦ
        iframe
        ipureintro; rw [Hbad fun h => h.2.2 Hempty]
      · have Hpos : 0 < pre.length := List.length_pos_iff.2 Hempty
        rw [decide_false_of (by word)]
        wp_auto
        iapply HΦ
        iframe
        ipureintro; rw [Hgood ⟨Hb, Hb', Hempty⟩]
        refine ⟨rfl, rfl, Hsize, pre ++ [b, b'], by simp, ?_⟩
        simp only [List.length_append, List.length_cons, List.length_nil]; word

end github_com.iasakura.wandler

end proof

end Perennial
