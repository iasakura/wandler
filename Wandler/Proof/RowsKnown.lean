/-
`Insert` and `Remove` of package kv/rows do what `Wandler/Kv/RowsKnown.lean` says: the transaction after them is one
that `Table.Inserts` and `Table.Removes` are true of. Neither reads, so their rules need nothing of the database.
-/
module

public import Wandler.Kv.RowsKnown
public import Wandler.Proof.Rows

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.iasakura.wandler.kv.rows

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt kvExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.kv.rows.Assumptions]

/-- `Insert` writes the row to the table and to its indexes, and reads nothing. -/
theorem wp_Insert (t : w64) (tl : Loc) (table : Rows.Table) (slice : GoSlice) (row : Rows.Row) (dq : DFrac)
    (fits : table.Fits row) (txn : KvTxn) :
    {{ isTable (GF := GF) tl table ∗ slice ↦*{dq} row.map goValue ∗ kvTxn t txn }}
      (App (App (App (Val (@! Insert)) (Val #t)) (Val #tl)) (Val #slice))
    {{ (after : KvTxn), RET #(); slice ↦*{dq} row.map goValue ∗ kvTxn t after ∗
        ⌜table.Inserts row txn after⌝ }} := by
  wp_start as ⟨#Htable, Hrow, Ht⟩
  ihave ⟨%columns, %indexes, #Htl, #Hcolumns, #Hindexes, %Hvalid⟩ := isTable_open tl table $$ Htable
  iStructNamed Htl
  ihave %indexesLen := ownSlice_len $$ Hindexes
  ihave %columnsLen := ownSlice_len $$ Hcolumns
  ihave %rowLen := ownSlice_len $$ Hrow
  simp only [List.length_map] at indexesLen columnsLen rowLen
  have sameLen : row.length = table.columns.length := by
    have := List.Forall₂.length_eq fits; rwa [List.length_map] at this
  obtain ⟨key, rest, isRow⟩ := fits_keyed Hvalid fits
  have isKey : row.key = key := by rw [isRow]; rfl
  wp_auto
  rw [ite_eq_left (by rw [isRow] at rowLen; simp only [List.length_cons] at rowLen; word)]
  wp_apply wp_load_slice_index slice _ _ _ (goValue (.text key)) (by decide) $$ [$Hrow] as Hrow
  · ipureintro; rw [isRow]; rfl
  wp_apply wp_fields tl table slice row dq fits $$ [$Htable $Hrow] as Hrow
  ihave HI : (∃ done : Nat, "i" ∷ i_ptr ↦ W64 (done : Int) ∗
      "Ht" ∷ kvTxn t ((table.indexes.take done).foldl
        (fun txn column => txn.write (table.indexName column (row.plainAt column), row.key) (some (Rows.fields row)))
        txn) ∗
      "Hrow" ∷ slice ↦*{dq} row.map goValue ∗
      "%Hdone" ∷ ⌜done ≤ table.indexes.length⌝ : IProp GF) $$ [i Ht Hrow]
  · iexists 0
    iframe
    ipureintro; exact Nat.zero_le _
  wp_for HI
  by_cases more : done < table.indexes.length
  · rw [_root_.decide_eq_true (show uint.Z (W64 (done : Int)) < uint.Z indexes.len by word), ite_eq_left rfl]
    obtain ⟨c, isIndex⟩ : ∃ c, table.indexes[done]? = some c := ⟨_, List.getElem?_eq_getElem more⟩
    have indexed := Hvalid.indexed c (List.mem_of_getElem? isIndex)
    obtain ⟨column, isColumn⟩ : ∃ column, table.columns[c]? = some column :=
      ⟨_, List.getElem?_eq_getElem indexed.2⟩
    obtain ⟨value, isValue⟩ : ∃ value, row[c]? = some value :=
      ⟨_, List.getElem?_eq_getElem (by rw [sameLen]; exact indexed.2)⟩
    have position : (sint.Z (W64 (done : Int))).toNat = done := by word
    have position' : (sint.Z (W64 (c : Int))).toNat = c := by word
    wp_auto
    rw [ite_eq_left (by word)]
    wp_apply wp_load_slice_index indexes _ _ _ (W64 (c : Int)) (by word) $$ [$Hindexes] as -
    · ipureintro; rw [List.getElem?_map, position, isIndex]; rfl
    rw [ite_eq_left (by word)]
    wp_apply wp_load_slice_index slice _ _ _ (goValue value) (by word) $$ [$Hrow] as Hrow
    · ipureintro; rw [List.getElem?_map, position', isValue]; rfl
    wp_apply wp_indexOf tl table c value isColumn
      (fits_at fits isValue (by rw [List.getElem?_map, isColumn]; rfl)) $$ [$Htable]
    wp_apply kv.wp_Put $$ [$Ht] as Ht
    wp_for_post
    iframe
    iexists done + 1
    rw [show W64 (done : Int) + W64 1 = W64 ((done + 1 : Nat) : Int) by word, List.take_add_one, isIndex,
      List.foldl_append]
    simp only [Option.toList_some, List.foldl_cons, List.foldl_nil]
    rw [show row.plainAt c = value.plain by unfold Rows.Row.plainAt; rw [isValue]; rfl, isKey]
    iframe
    ipureintro; exact more
  · have last : done = table.indexes.length := by omega
    rw [_root_.decide_eq_false (show ¬ uint.Z (W64 (done : Int)) < uint.Z indexes.len by word),
      ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
    wp_auto
    wp_apply kv.wp_Put $$ [$Ht] as Ht
    iapply HΦ $$ %(table.insert row txn)
    iframe Hrow
    isplitl
    · unfold Rows.Table.insert
      rw [List.take_of_length_le (by omega), isKey]
      iexact Ht
    · ipureintro; exact Rows.Table.insert_inserts Hvalid fits txn

/-- `Remove` removes the row from the table and from its indexes, and reads nothing. -/
theorem wp_Remove (t : w64) (tl : Loc) (table : Rows.Table) (slice : GoSlice) (old : Rows.Row) (dq : DFrac)
    (fits : table.Fits old) (txn : KvTxn) :
    {{ isTable (GF := GF) tl table ∗ slice ↦*{dq} old.map goValue ∗ kvTxn t txn }}
      (App (App (App (Val (@! Remove)) (Val #t)) (Val #tl)) (Val #slice))
    {{ (after : KvTxn), RET #(); slice ↦*{dq} old.map goValue ∗ kvTxn t after ∗
        ⌜table.Removes old txn after⌝ }} := by
  wp_start as ⟨#Htable, Hold, Ht⟩
  ihave ⟨%columns, %indexes, #Htl, #Hcolumns, #Hindexes, %Hvalid⟩ := isTable_open tl table $$ Htable
  iStructNamed Htl
  ihave %indexesLen := ownSlice_len $$ Hindexes
  ihave %columnsLen := ownSlice_len $$ Hcolumns
  ihave %oldLen := ownSlice_len $$ Hold
  simp only [List.length_map] at indexesLen columnsLen oldLen
  have sameLen : old.length = table.columns.length := by
    have := List.Forall₂.length_eq fits; rwa [List.length_map] at this
  obtain ⟨key, rest, isRow⟩ := fits_keyed Hvalid fits
  have isKey : old.key = key := by rw [isRow]; rfl
  wp_auto
  rw [ite_eq_left (by rw [isRow] at oldLen; simp only [List.length_cons] at oldLen; word)]
  wp_apply wp_load_slice_index slice _ _ _ (goValue (.text key)) (by decide) $$ [$Hold] as Hold
  · ipureintro; rw [isRow]; rfl
  ihave HI : (∃ done : Nat, "i" ∷ i_ptr ↦ W64 (done : Int) ∗
      "Ht" ∷ kvTxn t ((table.indexes.take done).foldl
        (fun txn column => txn.write (table.indexName column (old.plainAt column), old.key) none) txn) ∗
      "Hold" ∷ slice ↦*{dq} old.map goValue ∗
      "%Hdone" ∷ ⌜done ≤ table.indexes.length⌝ : IProp GF) $$ [i Ht Hold]
  · iexists 0
    iframe
    ipureintro; exact Nat.zero_le _
  wp_for HI
  by_cases more : done < table.indexes.length
  · rw [_root_.decide_eq_true (show uint.Z (W64 (done : Int)) < uint.Z indexes.len by word), ite_eq_left rfl]
    obtain ⟨c, isIndex⟩ : ∃ c, table.indexes[done]? = some c := ⟨_, List.getElem?_eq_getElem more⟩
    have indexed := Hvalid.indexed c (List.mem_of_getElem? isIndex)
    obtain ⟨column, isColumn⟩ : ∃ column, table.columns[c]? = some column :=
      ⟨_, List.getElem?_eq_getElem indexed.2⟩
    obtain ⟨value, isValue⟩ : ∃ value, old[c]? = some value :=
      ⟨_, List.getElem?_eq_getElem (by rw [sameLen]; exact indexed.2)⟩
    have position : (sint.Z (W64 (done : Int))).toNat = done := by word
    have position' : (sint.Z (W64 (c : Int))).toNat = c := by word
    wp_auto
    rw [ite_eq_left (by word)]
    wp_apply wp_load_slice_index indexes _ _ _ (W64 (c : Int)) (by word) $$ [$Hindexes] as -
    · ipureintro; rw [List.getElem?_map, position, isIndex]; rfl
    rw [ite_eq_left (by word)]
    wp_apply wp_load_slice_index slice _ _ _ (goValue value) (by word) $$ [$Hold] as Hold
    · ipureintro; rw [List.getElem?_map, position', isValue]; rfl
    wp_apply wp_indexOf tl table c value isColumn
      (fits_at fits isValue (by rw [List.getElem?_map, isColumn]; rfl)) $$ [$Htable]
    wp_apply kv.wp_Delete $$ [$Ht] as Ht
    wp_for_post
    iframe
    iexists done + 1
    rw [show W64 (done : Int) + W64 1 = W64 ((done + 1 : Nat) : Int) by word, List.take_add_one, isIndex,
      List.foldl_append]
    simp only [Option.toList_some, List.foldl_cons, List.foldl_nil]
    rw [show old.plainAt c = value.plain by unfold Rows.Row.plainAt; rw [isValue]; rfl, isKey]
    iframe
    ipureintro; exact more
  · have last : done = table.indexes.length := by omega
    rw [_root_.decide_eq_false (show ¬ uint.Z (W64 (done : Int)) < uint.Z indexes.len by word),
      ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
    wp_auto
    wp_apply kv.wp_Delete $$ [$Ht] as Ht
    iapply HΦ $$ %(table.remove old txn)
    iframe Hold
    isplitl
    · unfold Rows.Table.remove
      rw [List.take_of_length_le (by omega), isKey]
      iexact Ht
    · ipureintro; exact Rows.Table.remove_removes Hvalid old txn

end proof

end github_com.iasakura.wandler.kv.rows

end Perennial
