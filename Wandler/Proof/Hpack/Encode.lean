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
    trace_state
    sorry
  trace_state
  sorry

theorem wp_Encode (sl : GoSlice) (fields : List Wandler.Field) (dq : DFrac) :
    {{ (sl ↦*{dq} fields.map Wandler.Field.toHpack : IProp GF) }}
      (App (Val (@! Encode)) (Val #sl))
    {{ RET #(Hpack.encode fields); sl ↦*{dq} fields.map Wandler.Field.toHpack }} := by
  wp_start as Hs
  wp_auto
  trace_state
  sorry

end github_com.iasakura.wandler.hpack

end proof

end Perennial
