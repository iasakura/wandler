/-
The Go package `hpack` does what the specification of HPACK says (`Wandler/Http/Hpack/Spec.lean`).

To review it, read `ownDecoder` and the statements of `wp_NewDecoder`, `wp_Decoder_Decode` and
`wp_Encode`.
-/
module

public import Wandler.Proof.Hpack.Decode
public import Wandler.Proof.Hpack.Encode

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

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.github_com.iasakura.wandler.hpack :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.github_com.iasakura.wandler.hpack :=
  build_get_is_pkg_init_wf

omit package_sem in
theorem wp_initialize' (get_is_pkg_init : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.github_com.iasakura.wandler.hpack get_is_pkg_init) :
    {{ ownInitializing get_is_pkg_init }}
      (App (Val initialize') (Val #()))
    {{ RET #(); ownInitializing get_is_pkg_init ∗
        isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.hpack }} := by
  wp_start as Hown
  iapply wp_package_init (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  iframe Hown
  is_pkg_init_finish

/-- `d` is the decoder of a connection, and `table` is its dynamic table. -/
def ownDecoder (d : Loc) (table : Hpack.Table) : IProp GF :=
  iprop(ownTable d table ∗ ⌜table.Fits⌝)

/-- The table of a new connection is empty, and has the largest size. -/
theorem wp_NewDecoder :
    {{ (True : IProp GF) }} (App (Val (@! NewDecoder)) (Val #()))
    {{ (d : Loc), RET #d; ownDecoder d ⟨[], Hpack.maxTable⟩ }} := by
  wp_start
  wp_auto
  iapply HΦ
  unfold ownDecoder ownTable
  isplitl
  · iexists slice.nil
    rw [List.reverse_nil, List.map_nil]
    iframe
    isplitr
    · iapply ownSlice_nil
    · iapply ownSliceCap_empty _ rfl (by decide)
  · ipureintro
    exact ⟨Nat.zero_le _, Nat.le_refl _⟩

/-- `Decode` accepts a block exactly if it is a field block. Then the decoder has the table for the next
block, also if the fields are larger than `maxList`, and it returns the fields if they are not. -/
theorem wp_Decoder_Decode (d : Loc) (before : Hpack.Table) (block : GoString) (maxList : w64) :
    {{ (ownDecoder d before : IProp GF) }}
      (App (App (Val (d @!! go.GoType.PointerType Decoder.ty @!! go!"Decode")) (Val #block))
        (Val #maxList))
    {{ (sl : GoSlice) (long ok : Bool), RET (PairV (PairV #sl #long) #ok);
        if ok then ∃ fields after, ownDecoder d after ∗
            sl ↦* (if long then [] else fields).map Wandler.Field.toHpack ∗
            ⌜Hpack.IsFieldBlock Hpack.maxTable before block fields after ∧
              long = decide (uint.nat maxList < Hpack.listSize fields)⌝
          else ⌜¬ ∃ fields after,
            Hpack.IsFieldBlock Hpack.maxTable before block fields after⌝ }} := by
  wp_start as Hd
  unfold ownDecoder
  icases Hd with ⟨Hd, %Hfits⟩
  wp_auto
  wp_apply wp_Decoder_readResizes d before block Hfits $$ Hd as %rest %ok Hd
  have Hrefuse : Hpack.decode Hpack.maxTable before block = none →
      ¬ ∃ fields after, Hpack.IsFieldBlock Hpack.maxTable before block fields after := by
    rintro none ⟨fields, after, h⟩
    rw [Hpack.decode_iff.2 h] at none
    cases none
  cases ok with
  | false =>
    rw [ite_eq_right (by decide)]
    icases Hd with %Hnone
    wp_auto
    iapply HΦ
    rw [ite_eq_right (by decide)]
    ipureintro
    exact Hrefuse Hnone
  | true =>
  rw [ite_eq_left rfl]
  icases Hd with ⟨%table, Hd, %Htable⟩
  obtain ⟨Htable, Hdecode⟩ := Htable
  wp_auto
  ihave HI : (∃ (table : Hpack.Table) (rest : GoString) (done : List Wandler.Field) (sl : GoSlice)
      (left : w64) (long : Bool),
      "rest" ∷ rest_ptr ↦ rest ∗ "Hd" ∷ ownTable d table ∗ "fields" ∷ fields_ptr ↦ sl ∗
      "Hs" ∷ sl ↦* (if long then [] else done).map Wandler.Field.toHpack ∗
      "Hcap" ∷ ownSliceCap Field sl (DFrac.own 1) ∗ "left" ∷ left_ptr ↦ left ∗
      "long" ∷ long_ptr ↦ long ∗
      "%Hread" ∷ ⌜table.Fits ∧ long = decide (uint.nat maxList < Hpack.listSize done) ∧
        (long = false → uint.nat left = uint.nat maxList - Hpack.listSize done) ∧
        Hpack.decode Hpack.maxTable before block = (Hpack.readFields table rest).map
          fun (fields, after) => (done ++ fields, after)⌝ : IProp GF)
      $$ [rest Hd fields left long]
  · iexists table, rest, [], slice.nil, maxList, false
    rw [ite_eq_right (by decide), List.map_nil, show (zero_val GoSlice) = slice.nil from rfl]
    iframe
    isplitr
    · iapply ownSlice_nil
    isplitr
    · iapply ownSliceCap_empty _ rfl (by decide)
    ipureintro
    exact ⟨Htable, rfl, fun _ => rfl, by rw [Hdecode]; simp⟩
  clear Htable Hdecode
  wp_for HI
  obtain ⟨Htable, Hlong, Hleft, Hdecode⟩ := Hread
  cases rest with
  | nil =>
    rw [decide_true_of rfl, Bool.not_true, loop_false]
    wp_auto
    iapply HΦ
    rw [ite_eq_left rfl]
    iexists done, table
    iframe
    ipureintro
    refine ⟨Htable, Hpack.decode_iff.1 ?_, Hlong⟩
    rw [Hdecode, Hpack.readFields, ite_eq_left rfl]
    simp
  | cons octet tail =>
    rw [_root_.decide_eq_false (show ¬ (octet :: tail : GoString) = [] by simp), Bool.not_false,
      loop_true]
    wp_auto
    wp_apply wp_Decoder_readField d table octet tail Htable $$ Hd as %field %rest' %ok Hd
    cases ok with
    | false =>
      rw [ite_eq_right (show ¬ false = true by decide)]
      icases Hd with %Hfield
      wp_auto
      wp_for_post
      iapply HΦ
      rw [ite_eq_right (show ¬ false = true by decide)]
      ipureintro
      exact Hrefuse (by rw [Hdecode, readFields_none Hfield]; rfl)
    | true =>
    rw [ite_eq_left rfl]
    icases Hd with ⟨%table', Hd, %Hfield⟩
    obtain ⟨Htable', Hfield⟩ := Hfield
    have Hnext : Hpack.decode Hpack.maxTable before block = (Hpack.readFields table' rest').map
        fun (fields, after) => ((done ++ [field]) ++ fields, after) := by
      rw [Hdecode, readFields_step Hfield, Option.map_map]
      congr 1; funext x; simp
    have Hsum : Hpack.listSize (done ++ [field]) =
        Hpack.listSize done + Hpack.entrySize field := by
      rw [listSize_append, listSize_singleton]
    wp_auto
    cases long with
    | true =>
      have Hlong := of_decide_eq_true Hlong.symm
      wp_auto
      wp_for_post
      iframe
      iexists table', rest', done ++ [field], sl, left, true
      iframe
      ipureintro
      exact ⟨Htable', (decide_true_of (by omega)).symm, (fun h => by cases h), Hnext⟩
    | false =>
    have Hshort := of_decide_eq_false Hlong.symm
    have Hleft := Hleft rfl
    wp_auto
    wp_apply wp_fits field left
    by_cases Htotal : Hpack.entrySize field ≤ uint.nat left
    · rw [decide_true_of Htotal]
      wp_auto
      wp_apply wp_entrySize as -
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %sl₁ ⟨Hs₁, -⟩
      wp_auto
      wp_apply wp_slice_append $$ [$Hs $Hcap $Hs₁] as %sl' ⟨Hs, Hcap, -⟩
      wp_for_post
      iframe
      iexists table', rest', done ++ [field], sl', _, false
      rw [ite_eq_right (show ¬ false = true by decide), List.map_append]
      iframe
      ipureintro
      exact ⟨Htable', (decide_false_of (by omega)).symm, fun _ => by word, Hnext⟩
    · rw [decide_false_of Htotal]
      wp_auto
      wp_for_post
      iframe
      iexists table', rest', done ++ [field], slice.nil, left, true
      rw [ite_eq_left rfl, List.map_nil]
      iframe
      isplitr
      · iapply ownSlice_nil
      isplitr
      · iapply ownSliceCap_empty _ rfl (by decide)
      ipureintro
      exact ⟨Htable', (decide_true_of (by omega)).symm, (fun h => by cases h), Hnext⟩

end github_com.iasakura.wandler.hpack

end proof

end Perennial
