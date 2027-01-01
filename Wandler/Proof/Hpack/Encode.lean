/-
The Go encoder writes the block of the Lean one (`Wandler/Http/Hpack/Encode.lean`), which says the
given fields to every client (`encode_ok`).
-/
module

public import Wandler.Http.Hpack.Encode
public import Wandler.Proof.Hpack.Static
public import Wandler.Proof.Hpack.Words

@[expose] public section

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.hpack.Assumptions]

namespace github_com.iasakura.wandler.hpack

open github_com.mit_pdos.perennial.goose.model.strings (wp_string_len)

/-- `appendString` adds `encodeString s` to a block. -/
theorem wp_appendString (sl : GoSlice) (block s : GoString) :
    {{ (sl ↦* block ∗ ownSliceCap w8 sl (DFrac.own 1) : IProp GF) }}
      (App (App (Val (@! appendString)) (Val #sl)) (Val #s))
    {{ (sl' : GoSlice), RET #sl';
        sl' ↦* (block ++ Hpack.encodeString s) ∗ ownSliceCap w8 sl' (DFrac.own 1) }} := by
  wp_start as ⟨Hs, Hcap⟩
  wp_auto
  wp_apply wp_string_len as %Hl
  irename block => Hblock
  wp_join iprop(∃ (sl' : GoSlice), "Hblock" ∷ block_ptr ↦ sl' ∗
      "Hs" ∷ sl' ↦* (block ++ (if s.length < 127 then [BitVec.ofNat 8 s.length]
        else 127 :: Hpack.encodeIntegerTail (s.length - 127))) ∗
      "Hcap" ∷ ownSliceCap w8 sl' (DFrac.own 1)) with [Hblock Hs Hcap length]
      as ⟨%sl', Hblock, Hs, Hcap⟩
  · have Hshort : s.length < 127 := by word
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %sl₁ ⟨Hs₁, -⟩
    wp_auto
    wp_apply wp_slice_append $$ [$Hs $Hcap $Hs₁] as %sl' ⟨Hs, Hcap, -⟩
    isplitr
    · ipureintro; rfl
    iexists sl'
    rw [ite_eq_left Hshort, show BitVec.ofNat 8 s.length =
      W8 (uint.Z (W64 (s.length : Int))) by word]
    iframe
  · have Hlong : ¬ s.length < 127 := by word
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %sl₁ ⟨Hs₁, -⟩
    wp_auto
    wp_apply wp_slice_append $$ [$Hs $Hcap $Hs₁] as %sl' ⟨Hs, Hcap, -⟩
    rw [ite_eq_right Hlong]
    ihave HI : (∃ (sl' : GoSlice) (front : GoString) (n : Nat), "Hblock" ∷ block_ptr ↦ sl' ∗
        "Hs" ∷ sl' ↦* (block ++ 127 :: front) ∗ "Hcap" ∷ ownSliceCap w8 sl' (DFrac.own 1) ∗
        "length" ∷ length_ptr ↦ W64 (n : Int) ∗
        "%Hn" ∷ ⌜n < 2 ^ 63 ∧ Hpack.encodeIntegerTail (s.length - 127) =
          front ++ Hpack.encodeIntegerTail n⌝ : IProp GF) $$ [Hblock Hs Hcap length]
    · iexists sl', [], s.length - 127
      rw [show W64 (s.length : Int) - W64 127 = W64 ((s.length - 127 : Nat) : Int) by word]
      iframe
      ipureintro
      exact ⟨by omega, rfl⟩
    wp_for HI
    obtain ⟨Hn, Htail⟩ := Hn
    by_cases Hmore : 128 ≤ n
    · rw [loop_on (by clear Htail; word)]
      wp_auto
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %sl₁ ⟨Hs₁, -⟩
      wp_auto
      wp_apply wp_slice_append $$ [$Hs $Hcap $Hs₁] as %sl' ⟨Hs, Hcap, -⟩
      wp_for_post
      iexists sl', front ++ [BitVec.ofNat 8 (n % 128 + 128)], n / 128
      rw [show W64 (n : Int) / W64 128 = W64 ((n / 128 : Nat) : Int) by clear Htail; word,
        show W8 (uint.Z (W64 (n : Int) % W64 128 + W64 128)) = BitVec.ofNat 8 (n % 128 + 128) by
          clear Htail; word,
        show block ++ 127 :: (front ++ [BitVec.ofNat 8 (n % 128 + 128)]) =
          block ++ 127 :: front ++ [BitVec.ofNat 8 (n % 128 + 128)] by simp]
      iframe
      ipureintro
      refine ⟨by omega, ?_⟩
      rw [Htail]
      conv => lhs; rw [Hpack.encodeIntegerTail, ite_eq_right (by omega)]
      simp
    · rw [loop_off (by clear Htail; word)]
      wp_auto
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %sl₁ ⟨Hs₁, -⟩
      wp_auto
      wp_apply wp_slice_append $$ [$Hs $Hcap $Hs₁] as %sl' ⟨Hs, Hcap, -⟩
      isplitr
      · ipureintro; rfl
      iexists sl'
      rw [Htail, Hpack.encodeIntegerTail, ite_eq_left (by omega),
        show W8 (uint.Z (W64 (n : Int))) = BitVec.ofNat 8 n by clear Htail; word,
        show block ++ 127 :: (front ++ [BitVec.ofNat 8 n]) =
          block ++ 127 :: front ++ [BitVec.ofNat 8 n] by simp]
      iframe
  wp_apply wp_string_to_bytes as %sl₁ ⟨Hs₁, -⟩
  wp_apply wp_slice_append $$ [$Hs $Hcap $Hs₁] as %sl'' ⟨Hs, Hcap, -⟩
  iapply HΦ
  rw [Hpack.encodeString, ← List.append_assoc]
  iframe

/-- `Encode` writes the block that `encode_ok` is about. -/
theorem wp_Encode (sl : GoSlice) (fields : List Wandler.Field) (dq : DFrac) :
    {{ (sl ↦*{dq} fields.map Wandler.Field.toHpack : IProp GF) }}
      (App (Val (@! Encode)) (Val #sl))
    {{ RET #(Hpack.encode fields); sl ↦*{dq} fields.map Wandler.Field.toHpack }} := by
  wp_start as Hs
  wp_auto
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %sl₁ ⟨Hblock, Hcap⟩
  wp_auto
  ihave %Hlen := ownSlice_len $$ Hs
  have Hlen' : fields.length = sint.nat sl.len ∧ fields.length < 2 ^ 63 := by
    simp only [List.length_map] at Hlen; constructor <;> word
  clear Hlen
  ihave HI : (∃ (before after : List Wandler.Field) (f : Field) (sl' : GoSlice),
      "i" ∷ i_ptr ↦ W64 (before.length : Int) ∗ "field" ∷ field_ptr ↦ f ∗
      "block" ∷ block_ptr ↦ sl' ∗ "Hblock" ∷ sl' ↦* Hpack.encode before ∗
      "Hcap" ∷ ownSliceCap w8 sl' (DFrac.own 1) ∗
      "%Hsplit" ∷ ⌜fields = before ++ after⌝ : IProp GF) $$ [i field block Hblock Hcap]
  · iexists [], fields, _, _
    rw [show Hpack.encode [] = [W8 32] from rfl]
    iframe
    ipureintro; rfl
  wp_for HI
  cases after with
  | nil =>
    rw [List.append_nil] at Hsplit
    subst Hsplit
    rw [loop_off (by word)]
    wp_auto
    wp_apply wp_bytes_to_string $$ Hblock as -
    iapply HΦ $$ Hs
  | cons field after =>
    have Hlt : before.length + after.length + 1 = fields.length := by simp [Hsplit]; omega
    rw [loop_on (by word)]
    wp_auto
    have Hi : sint.Z (W64 (before.length : Int)) = (before.length : Int) := by word
    rw [ite_eq_left (by word)]
    wp_apply wp_load_slice_index sl _ _ _ field.toHpack (by omega) $$ [Hs] as Hs
    · iframe Hs
      ipureintro
      rw [Hi, Hsplit]; simp
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %sl₂ ⟨Hs₂, -⟩
    wp_auto
    wp_apply wp_slice_append $$ [$Hblock $Hcap $Hs₂] as %sl₃ ⟨Hblock, Hcap, -⟩
    wp_apply wp_appendString $$ [$Hblock $Hcap] as %sl₄ ⟨Hblock, Hcap⟩
    wp_apply wp_appendString $$ [$Hblock $Hcap] as %sl₅ ⟨Hblock, Hcap⟩
    wp_for_post
    iframe
    iexists before ++ [field], after, field.toHpack, sl₅
    rw [show W64 (before.length : Int) + W64 1 = W64 ((before ++ [field]).length : Int) by
      simp only [List.length_append, List.length_singleton]; word,
      show Hpack.encode (before ++ [field]) = Hpack.encode before ++ [W8 0] ++
          Hpack.encodeString field.toHpack.Name' ++ Hpack.encodeString field.toHpack.Value' by
        simp [Hpack.encode, Hpack.encodeField, Wandler.Field.toHpack]]
    iframe
    ipureintro; simp [Hsplit]

end github_com.iasakura.wandler.hpack

end proof

end Perennial
