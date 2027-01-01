/-
The Go methods on the dynamic table do what the definitions in `Wandler/Http/Hpack/Spec.lean` say.
-/
module

public import Wandler.Http.Hpack.Encode
public import Wandler.Proof.Hpack.Static
public import Wandler.Proof.Hpack.Words

@[expose] public section

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

/-! ## Indices -/

theorem staticTable_length : Hpack.staticTable.length = 61 := by
  rw [Hpack.staticTable, List.length_map]; rfl

theorem lookup_static {table : Hpack.Table} {index : Nat} (h : index ≤ 61) :
    table.lookup index = if index = 0 then none else Hpack.staticTable[index - 1]? := by
  rw [Hpack.Table.lookup]
  split
  · rfl
  · rw [List.getElem?_append_left (by rw [staticTable_length]; omega)]

theorem lookup_dynamic {table : Hpack.Table} {index : Nat} (h : 61 < index) :
    table.lookup index = table.entries[index - 62]? := by
  rw [Hpack.Table.lookup, ite_eq_right (by omega),
    List.getElem?_append_right (by rw [staticTable_length]; omega), staticTable_length]
  rfl

/-! ## Eviction -/

theorem listSize_append (a b : List Wandler.Field) :
    Hpack.listSize (a ++ b) = Hpack.listSize a + Hpack.listSize b := by
  simp [Hpack.listSize]

theorem listSize_singleton (field : Wandler.Field) :
    Hpack.listSize [field] = Hpack.entrySize field := by simp [Hpack.listSize]

theorem evict_of_le {size : Nat} {entries : List Wandler.Field}
    (h : Hpack.listSize entries ≤ size) :
    Hpack.evict size entries = entries := by
  rw [Hpack.evict, ite_eq_left h]

theorem evict_of_lt {size : Nat} {entries : List Wandler.Field} {last : Wandler.Field}
    (h : size < Hpack.listSize (entries ++ [last])) :
    Hpack.evict size (entries ++ [last]) = Hpack.evict size entries := by
  rw [Hpack.evict, ite_eq_right (by omega), List.dropLast_concat]

theorem listSize_evict_le (size : Nat) (entries : List Wandler.Field) :
    Hpack.listSize (Hpack.evict size entries) ≤ size := by
  fun_induction Hpack.evict size entries with
  | case1 _ h => exact h
  | case2 _ _ ih => exact ih

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.hpack.Assumptions]

namespace github_com.iasakura.wandler.hpack

open github_com.mit_pdos.perennial.goose.model.strings (wp_string_len)

/-- `d` has the dynamic table `table`. The Go code has the oldest entry first. -/
def ownTable (d : Loc) (table : Hpack.Table) : IProp GF := iprop(∃ entries : GoSlice,
  "Hd" ∷ d ↦ Decoder.mk entries (W64 (Hpack.listSize table.entries : Int))
    (W64 (table.maxSize : Int)) ∗
  "Hs" ∷ entries ↦* table.entries.reverse.map Wandler.Field.toHpack ∗
  "Hcap" ∷ ownSliceCap Field entries (DFrac.own 1))

/-- For opening one `ownTable` only. -/
theorem ownTable_eq (d : Loc) (table : Hpack.Table) :
    ownTable (GF := GF) d table = iprop(∃ entries : GoSlice,
      "Hd" ∷ d ↦ Decoder.mk entries (W64 (Hpack.listSize table.entries : Int))
        (W64 (table.maxSize : Int)) ∗
      "Hs" ∷ entries ↦* table.entries.reverse.map Wandler.Field.toHpack ∗
      "Hcap" ∷ ownSliceCap Field entries (DFrac.own 1)) := rfl

theorem wp_entrySize (field : Wandler.Field) :
    {{ (True : IProp GF) }} (App (Val (@! entrySize)) (Val #field.toHpack))
    {{ RET #(W64 (Hpack.entrySize field : Int));
        ⌜field.name.length < 2 ^ 63 ∧ field.value.length < 2 ^ 63⌝ }} := by
  wp_start
  wp_auto
  wp_apply wp_string_len as %Hname
  wp_apply wp_string_len as %Hvalue
  rw [show W64 (field.name.length : Int) + W64 (field.value.length : Int) + W64 32 =
    W64 (Hpack.entrySize field : Int) by unfold Hpack.entrySize; word]
  iapply HΦ
  ipureintro
  exact ⟨Hname, Hvalue⟩

theorem wp_fits (field : Wandler.Field) (limit : w64) :
    {{ (True : IProp GF) }} (App (App (Val (@! fits)) (Val #field.toHpack)) (Val #limit))
    {{ RET #(decide (Hpack.entrySize field ≤ uint.nat limit)); True }} := by
  wp_start
  wp_auto
  wp_apply wp_string_len as %Hname
  wp_apply wp_string_len as %Hvalue
  -- The result is out of the way, so that `decide` stands for a comparison of the program only.
  obtain ⟨fit, Hfit⟩ : ∃ fit, fit = decide (Hpack.entrySize field ≤ uint.nat limit) := ⟨_, rfl⟩
  rw [← Hfit]
  unfold Hpack.entrySize at Hfit
  by_cases h₁ : field.name.length ≤ uint.nat limit
  case neg =>
    rw [decide_false_of (by omega)] at Hfit
    rw [decide_false_of (by word), Hfit]
    wp_auto
    iapply HΦ; itrivial
  rw [decide_true_of (by word)]
  wp_auto
  by_cases h₂ : field.value.length ≤ uint.nat limit - field.name.length
  case neg =>
    rw [decide_false_of (by omega)] at Hfit
    rw [decide_false_of (by word), Hfit]
    wp_auto
    iapply HΦ; itrivial
  rw [decide_true_of (by word)]
  wp_auto
  rw [show decide (uint.Z (W64 32) ≤ uint.Z (limit - W64 (field.name.length : Int) -
      W64 (field.value.length : Int))) = fit by
    rw [Hfit]; exact decide_eq_decide.2 (by constructor <;> intro <;> word)]
  iapply HΦ; itrivial

theorem wp_Decoder_evict (d : Loc) (table : Hpack.Table) (size : w64)
    (hsize : Hpack.listSize table.entries ≤ Hpack.maxTable) :
    {{ (ownTable d table : IProp GF) }}
      (App (Val (d @!! go.GoType.PointerType Decoder.ty @!! go!"evict")) (Val #size))
    {{ RET #();
        ownTable d { table with entries := Hpack.evict (uint.nat size) table.entries } }} := by
  wp_start as Hd
  unfold ownTable
  icases Hd with ⟨%entries, Hd, Hs, Hcap⟩
  wp_auto
  ihave HI : (∃ (kept : List Wandler.Field) (dropped : Nat),
      "Hd" ∷ d ↦ Decoder.mk entries (W64 (Hpack.listSize kept : Int)) (W64 (table.maxSize : Int)) ∗
      "Hs" ∷ entries ↦* (List.replicate dropped (zero_val Field) ++
        kept.reverse.map Wandler.Field.toHpack) ∗
      "dropped" ∷ dropped_ptr ↦ W64 (dropped : Int) ∗
      "%Hkept" ∷ ⌜Hpack.listSize kept ≤ Hpack.maxTable ∧
        Hpack.evict (uint.nat size) table.entries = Hpack.evict (uint.nat size) kept⌝ : IProp GF)
      $$ [Hd Hs dropped]
  · iexists table.entries, 0
    rw [List.replicate_zero, List.nil_append]
    iframe
    ipureintro
    exact ⟨hsize, rfl⟩
  wp_for HI
  obtain ⟨Hsmall, Hevict⟩ := Hkept
  rw [Hpack.maxTable] at Hsmall
  ihave %Hlen := ownSlice_len _ _ _ $$ Hs
  simp only [List.length_append, List.length_replicate, List.length_map,
    List.length_reverse] at Hlen
  by_cases Hlarge : uint.nat size < Hpack.listSize kept
  · have Hcond : uint.Z size < uint.Z (W64 (Hpack.listSize kept : Int)) := by clear Hevict; word
    rw [loop_on Hcond]
    rcases List.eq_nil_or_concat kept with rfl | ⟨kept, last, rfl⟩
    · simp [Hpack.listSize] at Hlarge
    rw [List.concat_eq_append] at *
    rw [listSize_append, listSize_singleton] at Hsmall Hlarge
    simp only [List.length_append, List.length_cons, List.length_nil] at Hlen
    have Hdropped : sint.Z (W64 (dropped : Int)) = dropped := by clear Hevict Hcond; word
    wp_auto
    rw [ite_eq_left (by clear Hevict Hcond; word)]
    wp_apply wp_load_slice_index entries _ _ _ last.toHpack (by omega) $$ [Hs] as Hs
    · iframe Hs
      ipureintro
      rw [Hdropped]; simp
    wp_apply wp_entrySize as -
    rw [ite_eq_left (by clear Hevict Hcond; word)]
    wp_apply wp_store_slice_index entries _ _ (zero_val Field) $$ [Hs] as Hs
    · iframe Hs
      ipureintro
      rw [Hdropped]; simp; omega
    wp_for_post
    iframe
    iexists kept, dropped + 1
    rw [show W64 (Hpack.listSize (kept ++ [last]) : Int) - W64 (Hpack.entrySize last : Int) =
        W64 (Hpack.listSize kept : Int) by
      rw [listSize_append, listSize_singleton]; clear Hevict Hcond; word,
      show W64 (dropped : Int) + W64 1 = W64 ((dropped + 1 : Nat) : Int) by
        clear Hevict Hcond; word,
      show (List.replicate dropped (zero_val Field) ++
          List.map Wandler.Field.toHpack (kept ++ [last]).reverse).set
            (sint.Z (W64 (dropped : Int))).toNat (zero_val Field) =
          List.replicate (dropped + 1) (zero_val Field) ++
            kept.reverse.map Wandler.Field.toHpack by
        rw [Hdropped]; simp [List.replicate_succ']]
    iframe
    ipureintro
    exact ⟨by rw [Hpack.maxTable]; omega, by
      rw [Hevict, evict_of_lt (by rw [listSize_append, listSize_singleton]; exact Hlarge)]⟩
  · have Hcond : ¬ uint.Z size < uint.Z (W64 (Hpack.listSize kept : Int)) := by clear Hevict; word
    rw [loop_off Hcond]
    wp_auto
    ihave %Hcap := ownSliceCap_wf _ _ $$ Hcap
    have Hdropped : sint.nat (W64 (dropped : Int)) = dropped := by clear Hevict; word
    rw [ite_eq_left (by clear Hevict; word)]
    wp_auto
    icases (ownSlice_split_all (W64 (dropped : Int)) entries _ _ (by clear Hevict; word)).1 $$ Hs
      with ⟨-, Hs⟩
    ihave Hcap := (ownSliceCap_slice entries (W64 (dropped : Int)) _
      (by clear Hevict; word)).1 $$ Hcap
    rw [Hdropped, List.drop_left' (by simp)]
    iapply HΦ
    iexists _
    rw [Hevict, evict_of_le (by omega)]
    iframe

/-! ## The other methods -/

theorem wp_Decoder_lookup (d : Loc) (table : Hpack.Table) (index : w64) :
    {{ (ownTable d table : IProp GF) }}
      (App (Val (d @!! go.GoType.PointerType Decoder.ty @!! go!"lookup")) (Val #index))
    {{ (field : Wandler.Field) (ok : Bool), RET (PairV #field.toHpack #ok);
        ownTable d table ∗
        ⌜table.lookup (uint.nat index) = if ok then some field else none⌝ }} := by
  wp_start as Hd
  unfold ownTable
  icases Hd with ⟨%entries, Hd, Hs, Hcap⟩
  wp_auto
  by_cases Hstatic : uint.nat index ≤ 61
  · rw [decide_true_of (by word)]
    wp_auto
    wp_apply wp_staticField as %field %ok %Hfield
    rw [show field = Wandler.Field.toHpack ⟨field.Name', field.Value'⟩ from rfl]
    iapply HΦ
    rw [lookup_static Hstatic, Hfield]
    iframe
    ipureintro; trivial
  rw [decide_false_of (by word)]
  wp_auto
  ihave %Hlen := ownSlice_len _ _ _ $$ Hs
  simp only [List.length_map, List.length_reverse] at Hlen
  have Hnewer : uint.nat (index - W64 61 - W64 1) = uint.nat index - 62 := by word
  have Hcount : uint.nat entries.len = table.entries.length := by word
  generalize index - W64 61 - W64 1 = newer at Hnewer ⊢
  by_cases Hold : table.entries.length ≤ uint.nat newer
  · rw [decide_true_of (by word)]
    wp_auto
    rw [show (zero_val Field) = Wandler.Field.toHpack ⟨[], []⟩ from rfl]
    iapply HΦ
    rw [lookup_dynamic (by omega), List.getElem?_eq_none (by omega)]
    iframe
    ipureintro; trivial
  rw [decide_false_of (by word)]
  wp_auto
  have Hi : sint.Z (entries.len - W64 1 - newer) =
      ((table.entries.length - 1 - uint.nat newer : Nat) : Int) := by word
  obtain ⟨field, Hfield⟩ : ∃ field, table.entries[uint.nat newer]? = some field :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  rw [ite_eq_left (by word)]
  wp_apply wp_load_slice_index entries _ _ _ field.toHpack (by omega) $$ [Hs] as Hs
  · iframe Hs
    ipureintro
    rw [Hi, Int.toNat_natCast, List.getElem?_map, List.getElem?_reverse (by omega),
      show table.entries.length - 1 - (table.entries.length - 1 - uint.nat newer) = uint.nat newer
        by omega, Hfield]
    rfl
  iapply HΦ
  rw [lookup_dynamic (by omega), ← Hnewer, Hfield]
  iframe
  ipureintro; trivial

theorem wp_Decoder_insert (d : Loc) (table : Hpack.Table) (field : Wandler.Field)
    (hsize : Hpack.listSize table.entries ≤ table.maxSize) (hmax : table.maxSize ≤ Hpack.maxTable) :
    {{ (ownTable d table : IProp GF) }}
      (App (Val (d @!! go.GoType.PointerType Decoder.ty @!! go!"insert")) (Val #field.toHpack))
    {{ RET #(); ownTable d (table.insert field) }} := by
  wp_start as Hd
  unfold ownTable
  icases Hd with ⟨%entries, Hd, Hs, Hcap⟩
  wp_auto
  wp_apply wp_fits field (W64 (table.maxSize : Int))
  rw [Hpack.maxTable] at hmax
  rw [show uint.nat (W64 (table.maxSize : Int)) = table.maxSize by word]
  by_cases Hlarge : table.maxSize < Hpack.entrySize field
  · rw [decide_false_of (by omega)]
    wp_auto
    ihave Hd : (ownTable d table : IProp GF) $$ [Hd Hs Hcap]
    · unfold ownTable; iexists entries; iframe
    wp_apply wp_Decoder_evict d table (W64 0) (by rw [Hpack.maxTable]; omega) $$ Hd as Hd
    rw [Hpack.evict_zero]
    unfold ownTable
    iapply HΦ
    rw [Hpack.Table.insert, ite_eq_right (by omega)]
    iexact Hd
  rw [decide_true_of (by omega)]
  wp_auto
  wp_apply wp_entrySize as -
  ihave Hd : (ownTable d table : IProp GF) $$ [Hd Hs Hcap]
  · unfold ownTable; iexists entries; iframe
  wp_apply wp_Decoder_evict d table _ (by rw [Hpack.maxTable]; omega) $$ Hd as Hd
  rw [show uint.nat (W64 (table.maxSize : Int) - W64 (Hpack.entrySize field : Int)) =
    table.maxSize - Hpack.entrySize field by word]
  have Hkept := listSize_evict_le (table.maxSize - Hpack.entrySize field) table.entries
  have Hinsert : table.insert field = Hpack.Table.mk
      (field :: Hpack.evict (table.maxSize - Hpack.entrySize field) table.entries)
      table.maxSize := by
    rw [Hpack.Table.insert, ite_eq_left (by omega)]
  rw [Hinsert]
  generalize Hpack.evict (table.maxSize - Hpack.entrySize field) table.entries = kept at Hkept ⊢
  clear entries
  unfold ownTable
  icases Hd with ⟨%entries, Hd, Hs, Hcap⟩
  wp_auto
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %sl₁ ⟨Hs₁, -⟩
  wp_auto
  wp_apply wp_slice_append $$ [$Hs $Hcap $Hs₁] as %sl' ⟨Hs, Hcap, -⟩
  iapply HΦ
  iexists sl'
  rw [word_add, show Hpack.listSize kept + Hpack.entrySize field = Hpack.listSize (field :: kept) by
      simp [Hpack.listSize, Nat.add_comm],
    show (field :: kept).reverse.map Wandler.Field.toHpack =
      kept.reverse.map Wandler.Field.toHpack ++ [Field.mk field.name field.value] by
        simp [Wandler.Field.toHpack]]
  iframe

end github_com.iasakura.wandler.hpack

end proof

end Perennial
