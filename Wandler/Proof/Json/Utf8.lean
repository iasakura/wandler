/-
UTF-8 in the Go package `json`: `characterSize` and `appendCharacter` compute
`Rfc3629.characterSize` and `Rfc3629.utf8`.
-/
module

public import Wandler.Json.Utf8
public import Wandler.Proof.Json.Value
public import Wandler.Proof.Url

@[expose] public section

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.json.Assumptions]

namespace github_com.iasakura.wandler.json

open github_com.mit_pdos.perennial.goose.model.strings (wp_string_len)

open Rfc3629

theorem wp_isTail (b : w8) :
    {{ (True : IProp GF) }} (App (Val (@! isTail)) (Val #b))
    {{ RET #(decide (IsTail b)); (True : IProp GF) }} := by
  wp_start
  generalize h : decide (IsTail b) = r
  wp_auto
  wp_if_destruct
  · obtain rfl : decide (uint.Z b < uint.Z (W8 192)) = r := by
      rw [← h, decide_eq_decide]
      have h192 : uint.Z (W8 192) = 192 := rfl
      have h128 : uint.Z (W8 128) = 128 := rfl
      have hb : uint.Z b = (b.toNat : Int) := rfl
      omega
    iapply HΦ; itrivial
  · obtain rfl : false = r := by
      have h128 : uint.Z (W8 128) = 128 := rfl
      have hb : uint.Z b = (b.toNat : Int) := rfl
      rw [← h]; exact (decide_false_of (by omega)).symm
    iapply HΦ; itrivial

theorem wp_tail (n : w64) :
    {{ (True : IProp GF) }} (App (Val (@! tail)) (Val #n))
    {{ RET #(octet 0b10_000000 6 (uint.nat n)); (True : IProp GF) }} := by
  wp_start
  wp_auto
  rw [show octet 0b10_000000 6 (uint.nat n) = W8 128 + W8 (uint.Z (n % W64 64)) from
    octet_eq (by decide) (by word)]
  iapply HΦ; itrivial

section pure
omit [GooseExts] [GooseSemantics] [GooseInterp] go_gctx

/-! The comparisons of two bytes, of which one is often a constant. -/

theorem byte_lt (b k : w8) (h : b.toNat < k.toNat) : decide (uint.Z b < uint.Z k) = true :=
  decide_true_of (Int.ofNat_lt.2 h)

theorem byte_not_lt (b k : w8) (h : ¬ b.toNat < k.toNat) : decide (uint.Z b < uint.Z k) = false :=
  decide_false_of fun h' => h (Int.ofNat_lt.1 h')

theorem byte_le (b k : w8) (h : b.toNat ≤ k.toNat) : decide (uint.Z b ≤ uint.Z k) = true :=
  decide_true_of (Int.ofNat_le.2 h)

theorem byte_not_le (b k : w8) (h : ¬ b.toNat ≤ k.toNat) : decide (uint.Z b ≤ uint.Z k) = false :=
  decide_false_of fun h' => h (Int.ofNat_le.1 h')

theorem byte_eq (b k : w8) (h : b.toNat = k.toNat) : decide (b = k) = true :=
  decide_true_of (BitVec.eq_of_toNat_eq h)

theorem byte_ne (b k : w8) (h : ¬ b.toNat = k.toNat) : decide (b = k) = false :=
  decide_false_of fun h' => h (by rw [h'])

/-- The value of `[]byte{a, b}`, as a composite literal makes it. -/
theorem literal_two (a b z : w8) : [a, z].set (sint.nat (W64 (0 + 1))) b = [a, b] := rfl

/-- The value of `[]byte{a, b, c}`. -/
theorem literal_three (a b c z : w8) :
    ([a, z, z].set (sint.nat (W64 (0 + 1))) b).set (sint.nat (W64 (0 + 1 + 1))) c = [a, b, c] := rfl

/-- The value of `[]byte{a, b, c, d}`. -/
theorem literal_four (a b c d z : w8) :
    (([a, z, z, z].set (sint.nat (W64 (0 + 1))) b).set (sint.nat (W64 (0 + 1 + 1))) c).set
      (sint.nat (W64 (0 + 1 + 1 + 1))) d = [a, b, c, d] := rfl

end pure

/-- `appendCharacter(b, character)` appends the character in UTF-8. -/
theorem wp_appendCharacter (b : GoSlice) (text : Bytes) (character : w64)
    (h : uint.nat character < 0x200000) :
    {{ (b ↦* text ∗ ownSliceCap w8 b (DFrac.own 1) : IProp GF) }}
      (App (App (Val (@! appendCharacter)) (Val #b)) (Val #character))
    {{ (b' : GoSlice), RET #b';
        b' ↦* (text ++ utf8 (uint.nat character)) ∗ ownSliceCap w8 b' (DFrac.own 1) }} := by
  wp_start as ⟨Hb, Hcap⟩
  wp_auto
  by_cases h1 : uint.nat character ≤ 0x7F
  · rw [decide_true_of (by word)]
    wp_auto
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %sl ⟨Hsl, -⟩
    wp_auto
    wp_apply wp_slice_append $$ [$Hb $Hcap $Hsl] as %b' ⟨Hb, Hcap, -⟩
    iapply HΦ
    iframe Hcap
    rw [utf8, ite_eq_left h1, show octet 0b0_0000000 7 (uint.nat character) = W8 (uint.Z character) from
      octet_eq (by decide) (by word)]
    iexact Hb
  rw [decide_false_of (by word)]
  wp_auto
  by_cases h2 : uint.nat character ≤ 0x7FF
  · rw [decide_true_of (by word)]
    wp_auto
    wp_apply wp_tail
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %sl ⟨Hsl, -⟩
    wp_auto
    wp_apply wp_slice_append $$ [$Hb $Hcap $Hsl] as %b' ⟨Hb, Hcap, -⟩
    iapply HΦ
    iframe Hcap
    rw [literal_two, utf8, ite_eq_right h1, ite_eq_left h2,
      show octet 0b110_00000 5 (uint.nat character / 2 ^ 6) =
        W8 192 + W8 (uint.Z (character / W64 64)) from octet_eq (by decide) (by word)]
    iexact Hb
  rw [decide_false_of (by word)]
  wp_auto
  by_cases h3 : uint.nat character ≤ 0xFFFF
  · rw [decide_true_of (by word)]
    wp_auto
    wp_apply wp_tail
    wp_apply wp_tail
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %sl ⟨Hsl, -⟩
    wp_auto
    wp_apply wp_slice_append $$ [$Hb $Hcap $Hsl] as %b' ⟨Hb, Hcap, -⟩
    iapply HΦ
    iframe Hcap
    rw [literal_three, utf8, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3,
      show octet 0b1110_0000 4 (uint.nat character / 2 ^ 12) =
        W8 224 + W8 (uint.Z (character / W64 4096)) from octet_eq (by decide) (by word),
      show uint.nat character / 2 ^ 6 = uint.nat (character / W64 64) by word]
    iexact Hb
  rw [decide_false_of (by word)]
  wp_auto
  wp_apply wp_tail
  wp_apply wp_tail
  wp_apply wp_tail
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %sl ⟨Hsl, -⟩
  wp_auto
  wp_apply wp_slice_append $$ [$Hb $Hcap $Hsl] as %b' ⟨Hb, Hcap, -⟩
  iapply HΦ
  iframe Hcap
  rw [literal_four, utf8, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3,
    show octet 0b11110_000 3 (uint.nat character / 2 ^ 18) =
      W8 240 + W8 (uint.Z (character / W64 262144)) from octet_eq (by decide) (by word),
    show uint.nat character / 2 ^ 12 = uint.nat (character / W64 4096) by word,
    show uint.nat character / 2 ^ 6 = uint.nat (character / W64 64) by word]
  iexact Hb

theorem wp_characterSize (s : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! characterSize)) (Val #s))
    {{ RET #(W64 (Rfc3629.characterSize s : Int)); (True : IProp GF) }} := by
  wp_start
  generalize hsize : Rfc3629.characterSize s = size
  wp_auto
  wp_apply wp_string_len as %Hl
  cases s with
  | nil =>
    wp_auto
    subst hsize
    rw [Rfc3629.characterSize]
    iapply HΦ; itrivial
  | cons a rest =>
  rw [decide_false_of (by clear hsize; simp only [List.length_cons] at Hl ⊢; word)]
  wp_auto
  rw [Rfc3629.characterSize.eq_def] at hsize
  dsimp only at hsize
  by_cases h1 : a.toNat < 0x80
  · rw [ite_eq_left h1] at hsize
    subst hsize
    rw [byte_lt _ _ h1]
    wp_auto
    iapply HΦ; itrivial
  rw [ite_eq_right h1] at hsize
  rw [byte_not_lt _ _ h1]
  wp_auto
  by_cases h2 : a.toNat < 0xC2 ∨ 0xF4 < a.toNat
  · rw [ite_eq_left h2] at hsize
    subst hsize
    by_cases h3 : a.toNat < 0xC2
    · rw [byte_lt _ _ h3]
      wp_auto
      iapply HΦ; itrivial
    · rw [byte_not_lt _ _ h3]
      wp_auto
      rw [byte_lt (W8 244) a (h2.resolve_left h3)]
      wp_auto
      iapply HΦ; itrivial
  rw [ite_eq_right h2] at hsize
  rw [byte_not_lt _ _ fun h => h2 (.inl h)]
  wp_auto
  rw [byte_not_lt (W8 244) a fun h => h2 (.inr h)]
  wp_auto
  by_cases h3 : a.toNat < 0xE0
  · rw [ite_eq_left h3] at hsize
    rw [byte_lt _ _ h3]
    wp_auto
    cases rest with
    | nil =>
      subst hsize
      rw [decide_false_of (by show ¬ (2 : Int) ≤ 1; decide)]
      wp_auto
      iapply HΦ; itrivial
    | cons b rest =>
      dsimp only at hsize
      rw [decide_true_of (by clear hsize; simp only [List.length_cons] at Hl ⊢; word)]
      wp_auto
      wp_apply wp_isTail
      by_cases hb : IsTail b
      · rw [ite_eq_left hb] at hsize
        subst hsize
        rw [decide_true_of hb]
        wp_auto
        iapply HΦ; itrivial
      · rw [ite_eq_right hb] at hsize
        subst hsize
        rw [decide_false_of hb]
        wp_auto
        iapply HΦ; itrivial
  rw [ite_eq_right h3] at hsize
  rw [byte_not_lt _ _ h3]
  wp_auto
  rcases rest with _ | ⟨b, _ | ⟨c, rest⟩⟩
  · subst hsize
    rw [decide_true_of (by show (1 : Int) < 3; decide)]
    wp_auto
    iapply HΦ; itrivial
  · subst hsize
    rw [decide_true_of (by show (2 : Int) < 3; decide)]
    wp_auto
    iapply HΦ; itrivial
  dsimp only at hsize
  rw [decide_false_of (by clear hsize; simp only [List.length_cons] at Hl ⊢; word)]
  wp_auto
  wp_apply wp_isTail
  by_cases hb : IsTail b
  rotate_left
  · rw [ite_eq_left fun h => hb h.1] at hsize
    subst hsize
    rw [decide_false_of hb]
    wp_auto
    iapply HΦ; itrivial
  rw [decide_true_of hb]
  wp_auto
  wp_apply wp_isTail
  by_cases hc : IsTail c
  rotate_left
  · rw [ite_eq_left fun h => hc h.2] at hsize
    subst hsize
    rw [decide_false_of hc]
    wp_auto
    iapply HΦ; itrivial
  rw [decide_true_of hc]
  wp_auto
  rw [ite_eq_right (not_not_intro ⟨hb, hc⟩)] at hsize
  by_cases h4 : a.toNat < 0xF0
  · rw [ite_eq_left h4] at hsize
    rw [byte_lt _ _ h4]
    wp_auto
    by_cases h5 : a.toNat = 0xE0
    · rw [byte_eq _ _ h5]
      wp_auto
      by_cases h6 : b.toNat < 0xA0
      · rw [ite_eq_left (.inl ⟨h5, h6⟩)] at hsize
        subst hsize
        rw [byte_lt _ _ h6]
        wp_auto
        iapply HΦ; itrivial
      · rw [ite_eq_right (by omega)] at hsize
        subst hsize
        rw [byte_not_lt _ _ h6]
        wp_auto
        rw [byte_ne _ _ (show ¬ a.toNat = 0xED by omega)]
        wp_auto
        iapply HΦ; itrivial
    · rw [byte_ne _ _ h5]
      wp_auto
      by_cases h6 : a.toNat = 0xED
      · rw [byte_eq _ _ h6]
        wp_auto
        by_cases h7 : 0xA0 ≤ b.toNat
        · rw [ite_eq_left (.inr ⟨h6, h7⟩)] at hsize
          subst hsize
          rw [byte_le (W8 160) b h7]
          wp_auto
          iapply HΦ; itrivial
        · rw [ite_eq_right (by omega)] at hsize
          subst hsize
          rw [byte_not_le (W8 160) b h7]
          wp_auto
          iapply HΦ; itrivial
      · rw [ite_eq_right (by omega)] at hsize
        subst hsize
        rw [byte_ne _ _ h6]
        wp_auto
        iapply HΦ; itrivial
  rw [ite_eq_right h4] at hsize
  rw [byte_not_lt _ _ h4]
  wp_auto
  rcases rest with _ | ⟨d, rest⟩
  · subst hsize
    rw [decide_true_of (by show (3 : Int) < 4; decide)]
    wp_auto
    iapply HΦ; itrivial
  dsimp only at hsize
  rw [decide_false_of (by clear hsize; simp only [List.length_cons] at Hl ⊢; word)]
  wp_auto
  wp_apply wp_isTail
  by_cases hd : IsTail d
  rotate_left
  · rw [ite_eq_left (.inl hd)] at hsize
    subst hsize
    rw [decide_false_of hd]
    wp_auto
    iapply HΦ; itrivial
  rw [decide_true_of hd]
  wp_auto
  have hd' : ¬ ¬ IsTail d := not_not_intro hd
  by_cases h5 : a.toNat = 0xF0
  · rw [byte_eq _ _ h5]
    wp_auto
    by_cases h6 : b.toNat < 0x90
    · rw [ite_eq_left (.inr (.inl ⟨h5, h6⟩))] at hsize
      subst hsize
      rw [byte_lt _ _ h6]
      wp_auto
      iapply HΦ; itrivial
    · rw [ite_eq_right (by rintro (h | h | h) <;> first | exact hd' h | omega)] at hsize
      subst hsize
      rw [byte_not_lt _ _ h6]
      wp_auto
      rw [byte_ne _ _ (show ¬ a.toNat = 0xF4 by omega)]
      wp_auto
      iapply HΦ; itrivial
  rw [byte_ne _ _ h5]
  wp_auto
  by_cases h6 : a.toNat = 0xF4
  · rw [byte_eq _ _ h6]
    wp_auto
    by_cases h7 : 0x90 ≤ b.toNat
    · rw [ite_eq_left (.inr (.inr ⟨h6, h7⟩))] at hsize
      subst hsize
      rw [byte_le (W8 144) b h7]
      wp_auto
      iapply HΦ; itrivial
    · rw [ite_eq_right (by rintro (h | h | h) <;> first | exact hd' h | omega)] at hsize
      subst hsize
      rw [byte_not_le (W8 144) b h7]
      wp_auto
      iapply HΦ; itrivial
  · rw [ite_eq_right (by rintro (h | h | h) <;> first | exact hd' h | omega)] at hsize
    subst hsize
    rw [byte_ne _ _ h6]
    wp_auto
    iapply HΦ; itrivial

end github_com.iasakura.wandler.json

end proof

end Perennial
