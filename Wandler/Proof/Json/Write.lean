/-
The Go functions that write strings compute `Json.quote` (`Wandler/Json/Encode.lean`).
-/
module

public import Wandler.Json.WriteSteps
public import Wandler.Proof.Json.Utf8
public import Wandler.Proof.Json.Access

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

theorem wp_lowerHexDigit (n : w8) (h : n.toNat < 16) :
    {{ (True : IProp GF) }} (App (Val (@! lowerHexDigit)) (Val #n))
    {{ RET #(Json.hexDigitOf n.toNat); (True : IProp GF) }} := by
  wp_start
  wp_auto
  have hsmall : ∀ n : Byte, n.toNat < 10 → Json.hexDigitOf n.toNat = W8 48 + n := by decide +kernel
  have hlarge : ∀ n : Byte, n.toNat < 16 → ¬ n.toNat < 10 →
      Json.hexDigitOf n.toNat = W8 97 + (n - W8 10) := by decide +kernel
  by_cases h' : n.toNat < 10
  · rw [byte_lt n (W8 10) h', hsmall n h']
    wp_auto
    iapply HΦ; itrivial
  · rw [byte_not_lt n (W8 10) h', hlarge n h h']
    wp_auto
    iapply HΦ; itrivial

omit [GooseExts] [GooseSemantics] [GooseInterp] go_gctx in
/-- The value of `[]byte{a, b, c, d, e, f}`, as a composite literal makes it. -/
theorem literal_six (a b c d e f z : w8) :
    (((([a, z, z, z, z, z].set (sint.nat (W64 (0 + 1))) b).set (sint.nat (W64 (0 + 1 + 1))) c).set
      (sint.nat (W64 (0 + 1 + 1 + 1))) d).set (sint.nat (W64 (0 + 1 + 1 + 1 + 1))) e).set
      (sint.nat (W64 (0 + 1 + 1 + 1 + 1 + 1))) f = [a, b, c, d, e, f] := rfl

theorem wp_appendEscape (b : GoSlice) (text : Bytes) (character : w8)
    (h : character = W8 34 ∨ character = W8 92 ∨ character.toNat < 0x20) :
    {{ (b ↦* text ∗ ownSliceCap w8 b (DFrac.own 1) : IProp GF) }}
      (App (App (Val (@! appendEscape)) (Val #b)) (Val #character))
    {{ (b' : GoSlice), RET #b';
        b' ↦* (text ++ Json.escapeOctet character) ∗ ownSliceCap w8 b' (DFrac.own 1) }} := by
  wp_start as ⟨Hb, Hcap⟩
  wp_auto
  by_cases h₁ : character = W8 34 ∨ character = W8 92
  · wp_join (v := #true) at (if: _ then #true else _) with [character]
    · rcases h₁ with h₁ | h₁
      · rw [decide_true_of h₁]
        wp_auto
        iframe; ipureintro; rfl
      · rw [decide_false_of (by rw [h₁]; decide)]
        wp_auto
        iframe; ipureintro
        exact congrArg _ (decide_true_of h₁)
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %sl ⟨Hsl, -⟩
    wp_auto
    wp_apply wp_slice_append $$ [$Hb $Hcap $Hsl] as %b' ⟨Hb, Hcap, -⟩
    iapply HΦ
    iframe Hcap
    rw [literal_two, show Json.escapeOctet character = [W8 92, character] from ite_eq_left h₁]
    iframe
  rw [decide_false_of fun h => h₁ (.inl h)]
  wp_auto
  rw [decide_false_of fun h => h₁ (.inr h)]
  wp_auto
  by_cases h₂ : character = W8 10
  · subst h₂
    rw [decide_true_of rfl]
    wp_auto
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %sl ⟨Hsl, -⟩
    wp_auto
    wp_apply wp_slice_append $$ [$Hb $Hcap $Hsl] as %b' ⟨Hb, Hcap, -⟩
    iapply HΦ
    iframe Hcap
    rw [literal_two, show Json.escapeOctet (W8 10) = [W8 92, W8 110] from by decide +kernel]
    iframe
  rw [decide_false_of h₂]
  wp_auto
  by_cases h₃ : character = W8 13
  · subst h₃
    rw [decide_true_of rfl]
    wp_auto
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %sl ⟨Hsl, -⟩
    wp_auto
    wp_apply wp_slice_append $$ [$Hb $Hcap $Hsl] as %b' ⟨Hb, Hcap, -⟩
    iapply HΦ
    iframe Hcap
    rw [literal_two, show Json.escapeOctet (W8 13) = [W8 92, W8 114] from by decide +kernel]
    iframe
  rw [decide_false_of h₃]
  wp_auto
  by_cases h₄ : character = W8 9
  · subst h₄
    rw [decide_true_of rfl]
    wp_auto
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %sl ⟨Hsl, -⟩
    wp_auto
    wp_apply wp_slice_append $$ [$Hb $Hcap $Hsl] as %b' ⟨Hb, Hcap, -⟩
    iapply HΦ
    iframe Hcap
    rw [literal_two, show Json.escapeOctet (W8 9) = [W8 92, W8 116] from by decide +kernel]
    iframe
  rw [decide_false_of h₄]
  wp_auto
  have hsmall : character.toNat < 0x20 := by
    rcases h with h | h | h
    · exact absurd (.inl h) h₁
    · exact absurd (.inr h) h₁
    · exact h
  have hescape : ∀ c : Byte, c.toNat < 0x20 → c ≠ W8 10 → c ≠ W8 13 → c ≠ W8 9 →
      Json.escapeOctet c = [W8 92, W8 117, W8 48, W8 48, W8 48 + c / W8 16,
        Json.hexDigitOf (c % W8 16).toNat] := by decide +kernel
  wp_apply wp_lowerHexDigit _ (show (character % W8 16).toNat < 16 by
    rw [BitVec.toNat_umod]; exact Nat.mod_lt _ (by decide))
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %sl ⟨Hsl, -⟩
  wp_auto
  wp_apply wp_slice_append $$ [$Hb $Hcap $Hsl] as %b' ⟨Hb, Hcap, -⟩
  iapply HΦ
  iframe Hcap
  rw [literal_six, hescape character hsmall h₂ h₃ h₄]
  iframe

/-- `appendString` writes a string as `Json.quote` does. -/
theorem wp_appendString (b : GoSlice) (text : Bytes) (s : GoString) :
    {{ (b ↦* text ∗ ownSliceCap w8 b (DFrac.own 1) : IProp GF) }}
      (App (App (Val (@! appendString)) (Val #b)) (Val #s))
    {{ (b' : GoSlice), RET #b';
        b' ↦* (text ++ Json.quote s) ∗ ownSliceCap w8 b' (DFrac.own 1) }} := by
  wp_start as ⟨Hb, Hcap⟩
  wp_auto
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %sl ⟨Hsl, -⟩
  wp_auto
  wp_apply wp_slice_append $$ [$Hb $Hcap $Hsl] as %b₀ ⟨Hb, Hcap, -⟩
  wp_apply wp_string_len as %Hl
  ihave HI : (∃ (pre mid post done : GoString) (out : GoSlice),
      "start" ∷ start_ptr ↦ W64 (pre.length : Int) ∗
      "i" ∷ i_ptr ↦ W64 ((pre ++ mid).length : Int) ∗ "b" ∷ b_ptr ↦ out ∗
      "Hb" ∷ out ↦* (text ++ [W8 34] ++ done) ∗ "Hcap" ∷ ownSliceCap w8 out (DFrac.own 1) ∗
      "%Hsplit" ∷ ⌜s = pre ++ mid ++ post⌝ ∗
      "%Hdone" ∷ ⌜Json.escapeFrom 0 s = done ++ mid ++ Json.escapeFrom 0 post⌝ : IProp GF)
      $$ [start i b Hb Hcap]
  · iexists [], [], s, [], b₀
    iframe
    rw [List.append_nil]
    iframe
    ipureintro; exact ⟨rfl, rfl⟩
  wp_for HI
  subst Hsplit
  cases post with
  | nil =>
    rw [loop_off (not_index_lt (pre ++ mid))]
    wp_auto
    wp_apply wp_string_len as -
    rw [List.append_nil] at *
    rw [slice_from Hl]
    wp_apply wp_string_to_bytes as %last ⟨Hlast, -⟩
    wp_apply wp_slice_append $$ [$Hb $Hcap $Hlast] as %b₁ ⟨Hb, Hcap, -⟩
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %sl ⟨Hsl, -⟩
    wp_auto
    wp_apply wp_slice_append $$ [$Hb $Hcap $Hsl] as %b₂ ⟨Hb, Hcap, -⟩
    iapply HΦ
    iframe Hcap
    rw [Json.quote, Hdone, show ascii "\"" = [W8 34] from rfl]
    simp only [Json.escapeFrom, List.append_nil, List.append_assoc]
    iframe
  | cons character post =>
  rw [loop_on (index_lt Hl)]
  wp_auto
  rw [byte_at Hl]
  wp_auto
  wp_join (v := #(decide (IsPlain character))) at
    (if: _ then (GoUnOp GoNot go.bool) _ else #false) with [character]
  · by_cases h₁ : 0x20 ≤ character.toNat
    rotate_left
    · rw [byte_not_le (W8 32) character h₁]
      wp_auto
      iframe; ipureintro
      exact congrArg _ (decide_false_of fun h => h₁ h.1).symm
    rw [byte_le (W8 32) character h₁]
    wp_auto
    by_cases h₂ : character.toNat < 0x80
    rotate_left
    · rw [byte_not_lt character (W8 128) h₂]
      wp_auto
      iframe; ipureintro
      exact congrArg _ (decide_false_of fun h => h₂ h.2.1).symm
    rw [byte_lt character (W8 128) h₂]
    wp_auto
    by_cases h₃ : character = W8 34
    · rw [decide_true_of h₃]
      wp_auto
      iframe; ipureintro
      exact congrArg _ (decide_false_of fun h => h.2.2.1 h₃).symm
    rw [decide_false_of h₃]
    wp_auto
    by_cases h₄ : character = W8 92
    · rw [decide_true_of h₄]
      iframe; ipureintro
      exact congrArg _ (decide_false_of fun h => h.2.2.2 h₄).symm
    rw [decide_false_of h₄]
    iframe; ipureintro
    exact congrArg _ (decide_true_of ⟨h₁, h₂, h₃, h₄⟩).symm
  by_cases hplain : IsPlain character
  · rw [decide_true_of hplain]
    wp_auto
    rw [next_index (pre ++ mid) character, List.append_assoc pre mid [character]]
    wp_for_post
    iframe
    iexists pre, mid ++ [character], post, done, out
    iframe
    ipureintro
    refine ⟨by simp, ?_⟩
    rw [Hdone, escapeFrom_plain hplain]; simp
  rw [decide_false_of hplain]
  wp_auto
  wp_apply wp_string_len as -
  rw [slice_from Hl]
  wp_auto
  wp_apply wp_characterSize
  have Hsize := Rfc8259.characterSize_le (character :: post)
  have Hone := escapeFrom_one (b := character) (rest := post)
  have Hinvalid := Rfc8259.escapeFrom_invalid (b := character) (rest := post)
  have Hseveral (first rest : GoString) (h : character :: post = first ++ rest) :
      Rfc3629.characterSize (character :: post) = first.length → 1 < first.length →
      Json.escapeFrom 0 (character :: post) = first ++ Json.escapeFrom 0 rest := by
    rw [h]; exact escapeFrom_several
  have Hascii := characterSize_one (b := character) (rest := post)
  generalize Rfc3629.characterSize (character :: post) = size at *
  by_cases hseveral : 1 < size
  · rw [decide_true_of (by clear Hdone Hl Hone Hinvalid Hseveral; word)]
    wp_auto
    obtain ⟨first, rest, hsplit, hlength⟩ : ∃ first rest : GoString,
        character :: post = first ++ rest ∧ size = first.length :=
      ⟨(character :: post).take size, (character :: post).drop size, by simp,
        by rw [List.length_take]; omega⟩
    have Hindex : W64 ((pre ++ mid).length : Int) + W64 (size : Int) =
        W64 ((pre ++ (mid ++ first)).length : Int) := by
      rw [hlength]
      simp only [List.length_append]
      clear Hdone Hl Hone Hinvalid Hseveral
      word
    rw [Hindex]
    wp_for_post
    iframe
    iexists pre, mid ++ first, rest, done, out
    iframe
    ipureintro
    refine ⟨by rw [hsplit]; simp, ?_⟩
    rw [Hdone, Hseveral first rest hsplit hlength (by omega)]; simp
  rw [decide_false_of (by clear Hdone Hl Hone Hinvalid Hseveral; word)]
  wp_auto
  have Hassoc : pre ++ mid ++ character :: post = pre ++ (mid ++ character :: post) :=
    List.append_assoc ..
  rw [Hassoc, slice_eq (by rw [← Hassoc]; exact Hl), ← Hassoc]
  wp_apply wp_string_to_bytes as %last ⟨Hlast, -⟩
  wp_apply wp_slice_append $$ [$Hb $Hcap $Hlast] as %b₁ ⟨Hb, Hcap, -⟩
  have Hnext (written : Bytes)
      (h : Json.escapeFrom 0 (character :: post) = written ++ Json.escapeFrom 0 post) :
      pre ++ mid ++ character :: post = (pre ++ mid ++ [character]) ++ [] ++ post ∧
      Json.escapeFrom 0 (pre ++ mid ++ character :: post) =
        (done ++ mid ++ written) ++ [] ++ Json.escapeFrom 0 post := by
    refine ⟨by simp, ?_⟩
    rw [Hdone, h]; simp
  by_cases hzero : size = 0
  · subst hzero
    rw [decide_true_of (show W64 ((0 : Nat) : Int) = W64 0 from rfl)]
    wp_auto
    wp_apply wp_string_to_bytes as %more ⟨Hmore, -⟩
    wp_apply wp_slice_append $$ [$Hb $Hcap $Hmore] as %b₂ ⟨Hb, Hcap, -⟩
    rw [next_index (pre ++ mid) character]
    wp_for_post
    iframe
    iexists pre ++ mid ++ [character], [], post, done ++ mid ++ ascii "\\ufffd", b₂
    rw [List.append_nil (pre ++ mid ++ [character])]
    iframe
    simp only [← List.append_assoc]
    iframe
    ipureintro
    simpa only [← List.append_assoc, List.append_nil] using Hnext _ (Hinvalid rfl)
  · rw [decide_false_of (by clear Hdone Hl Hone Hinvalid Hseveral Hnext; word)]
    wp_auto
    obtain rfl : size = 1 := by omega
    have hspecial : character = W8 34 ∨ character = W8 92 ∨ character.toNat < 0x20 := by
      have := Hascii rfl
      by_cases h₁ : character = W8 34
      · exact .inl h₁
      by_cases h₂ : character = W8 92
      · exact .inr (.inl h₂)
      by_cases h₃ : character.toNat < 0x20
      · exact .inr (.inr h₃)
      exact absurd ⟨by omega, this, h₁, h₂⟩ hplain
    wp_apply wp_appendEscape _ _ _ hspecial $$ [$Hb $Hcap] as %b₂ ⟨Hb, Hcap⟩
    rw [next_index (pre ++ mid) character]
    wp_for_post
    iframe
    iexists pre ++ mid ++ [character], [], post, done ++ mid ++ Json.escapeOctet character, b₂
    rw [List.append_nil (pre ++ mid ++ [character])]
    iframe
    simp only [← List.append_assoc]
    iframe
    ipureintro
    simpa only [← List.append_assoc, List.append_nil] using Hnext _ (Hone rfl)

end github_com.iasakura.wandler.json

end proof

end Perennial
