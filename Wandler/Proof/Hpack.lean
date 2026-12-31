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

/-- `Decode` accepts a block exactly if the specification does. Then it returns what the block says,
and the decoder has the table for the next block. -/
theorem wp_Decoder_Decode (d : Loc) (before : Hpack.Table) (block : GoString) :
    {{ (ownDecoder d before : IProp GF) }}
      (App (Val (d @!! go.GoType.PointerType Decoder.ty @!! go!"Decode")) (Val #block))
    {{ (sl : GoSlice) (ok : Bool), RET (PairV #sl #ok);
        if ok then ∃ fields after, sl ↦* fields.map Wandler.Field.toHpack ∗ ownDecoder d after ∗
            ⌜Hpack.Accepts before block fields after⌝
          else ⌜¬ ∃ fields after, Hpack.Accepts before block fields after⌝ }} := by
  wp_start as Hd
  unfold ownDecoder
  icases Hd with ⟨Hd, %Hfits⟩
  wp_auto
  wp_apply wp_Decoder_readResizes d before block Hfits $$ Hd as %rest %ok Hd
  cases ok with
  | false =>
    rw [ite_eq_right (by decide)]
    icases Hd with %Hnone
    wp_auto
    iapply HΦ
    rw [ite_eq_right (by decide)]
    ipureintro
    rintro ⟨fields, after, h, -⟩
    rw [Hpack.decode_iff.2 h] at Hnone
    cases Hnone
  | true =>
  rw [ite_eq_left rfl]
  icases Hd with ⟨%table, Hd, %Htable⟩
  obtain ⟨Htable, Hdecode⟩ := Htable
  wp_auto
  ihave HI : (∃ (table : Hpack.Table) (rest : GoString) (done : List Wandler.Field) (sl : GoSlice),
      "rest" ∷ rest_ptr ↦ rest ∗ "Hd" ∷ ownTable d table ∗ "fields" ∷ fields_ptr ↦ sl ∗
      "Hs" ∷ sl ↦* done.map Wandler.Field.toHpack ∗ "Hcap" ∷ ownSliceCap Field sl (DFrac.own 1) ∗
      "total" ∷ total_ptr ↦ W64 (Hpack.listSize done : Int) ∗
      "%Hread" ∷ ⌜table.Fits ∧ Hpack.listSize done ≤ Hpack.maxList ∧
        Hpack.decode Hpack.maxTable before block = (Hpack.readFields table rest).map
          fun (fields, after) => (done ++ fields, after)⌝ : IProp GF) $$ [rest Hd fields total]
  · iexists table, rest, [], slice.nil
    rw [List.map_nil, show (zero_val GoSlice) = slice.nil from rfl]
    iframe
    isplitr
    · iapply ownSlice_nil
    isplitr
    · iapply ownSliceCap_empty _ rfl (by decide)
    ipureintro
    exact ⟨Htable, Nat.zero_le _, by rw [Hdecode]; simp⟩
  clear Htable Hdecode
  wp_for HI
  obtain ⟨Htable, Hdone, Hdecode⟩ := Hread
  -- A field that is too large, alone or together with those before it, makes the block too large.
  have Hrefuse : ∀ fields after, Hpack.Accepts before block fields after →
      ∃ fields', fields = done ++ fields' ∧
        Hpack.readFields table rest = some (fields', after) := by
    intro fields after h
    have h' := Hpack.decode_iff.2 h.1
    rw [Hdecode] at h'
    obtain ⟨⟨fields', _⟩, h', e⟩ := Option.map_eq_some_iff.1 h'
    cases e
    exact ⟨fields', rfl, h'⟩
  cases rest with
  | nil =>
    rw [decide_true_of rfl, Bool.not_true, loop_false]
    wp_auto
    iapply HΦ
    rw [ite_eq_left rfl]
    iexists done, table
    iframe
    ipureintro
    refine ⟨Htable, Hpack.decode_iff.1 ?_, Hdone⟩
    rw [Hdecode, Hpack.readFields, ite_eq_left rfl]
    simp
  | cons octet tail =>
    rw [_root_.decide_eq_false (show ¬ (octet :: tail : GoString) = [] by simp), Bool.not_false,
      loop_true]
    wp_auto
    wp_apply wp_Decoder_readField d table octet tail Htable $$ Hd as %field %rest' %ok Hd
    have Hlarge : ∀ field table' rest',
        Hpack.readField table (octet :: tail) = some (field, table', rest') →
        Hpack.maxList < Hpack.listSize done + Hpack.entrySize field →
        ¬ ∃ fields after, Hpack.Accepts before block fields after := by
      rintro field table' rest' hfield hlarge ⟨fields, after, h⟩
      obtain ⟨fields', rfl, h'⟩ := Hrefuse _ _ h
      obtain ⟨field', table'', rest'', fields', h'', rfl⟩ := readFields_cons h'
      rw [hfield] at h''
      cases h''
      have := h.2
      rw [listSize_append] at this
      have := entrySize_le_listSize (List.mem_cons_self (a := field) (l := fields'))
      omega
    cases ok with
    | false =>
      rw [ite_eq_right (by decide)]
      icases Hd with %Hfield
      wp_auto
      wp_for_post
      iapply HΦ
      rw [ite_eq_right (by decide)]
      ipureintro
      rintro ⟨fields, after, h⟩
      obtain ⟨_, _, h'⟩ := Hrefuse _ _ h
      obtain ⟨field', table'', rest'', _, h'', _⟩ := readFields_cons h'
      exact Hlarge _ _ _ h'' (by have := Hfield _ _ _ h''; omega) ⟨fields, after, h⟩
    | true =>
    rw [ite_eq_left rfl]
    icases Hd with ⟨%table', Hd, %Hfield⟩
    obtain ⟨Htable', Hfield, Hsize⟩ := Hfield
    wp_auto
    wp_apply wp_entrySize as -
    rw [Hpack.maxList] at Hdone Hsize
    rw [word_add]
    by_cases Htotal : Hpack.maxList < Hpack.listSize done + Hpack.entrySize field
    · rw [decide_true_of (by rw [Hpack.maxList] at Htotal; word)]
      wp_auto
      wp_for_post
      iapply HΦ
      rw [ite_eq_right (by decide)]
      ipureintro
      exact Hlarge _ _ _ Hfield Htotal
    rw [decide_false_of (by rw [Hpack.maxList] at Htotal; word)]
    wp_auto
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %sl₁ ⟨Hs₁, -⟩
    wp_auto
    wp_apply wp_slice_append $$ [$Hs $Hcap $Hs₁] as %sl' ⟨Hs, Hcap, -⟩
    wp_for_post
    iframe
    iexists table', rest', done ++ [field], sl'
    rw [List.map_append, listSize_append, listSize_singleton]
    iframe
    ipureintro
    refine ⟨Htable', Nat.le_of_not_lt Htotal, ?_⟩
    rw [Hdecode, readFields_step Hfield, Option.map_map]
    congr 1; funext x; simp

end github_com.iasakura.wandler.hpack

end proof

end Perennial
