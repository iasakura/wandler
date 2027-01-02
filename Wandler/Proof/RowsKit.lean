/-
Rules of package kv/rows for the proofs of an application, beside `Wandler/Proof/Rows.lean`.

* `wp_row_text`, `wp_row_number`: what the Go code reads of a row with `row[i].Text` and `row[i].Number`, which are
  `Rows.textAt row i` and `Rows.numberAt row i`.
* `wp_Get_stored` and the rules beside it: the rules that read the database, for an application that answers each
  request after one action (`StoredApp`). They ask for `S.inDatabase names`, as the rules of `Wandler/App/Stored.lean`
  do. `Insert` and `Remove` do not read, so `wp_Insert` and `wp_Remove` are for such an application as they are.
-/
module

public import Wandler.App.Stored
public import Wandler.Kv.RowsKit
public import Wandler.Proof.RowsKnown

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

/-! ## The values of a row -/

/-- `row[column].Text` -/
theorem wp_row_text (slice : GoSlice) (column : Nat) (row : Rows.Row) (dq : DFrac) (inside : column < row.length) :
    {{ (slice ↦*{dq} row.map goValue : IProp GF) }}
      (App (Val (GoInstruction (GoLoad go.string)))
        (Val #(structFieldRef Value go!"Text" (sliceIndexRef Value (sint.Z (W64 (column : Int))) slice))))
    {{ RET #(Rows.textAt row column : GoString); slice ↦*{dq} row.map goValue }} := by
  iintro %Φ Hrow HΦ
  ihave %rowLen := ownSlice_len $$ Hrow
  simp only [List.length_map] at rowLen
  have position : (sint.Z (W64 (column : Int))).toNat = column := by word
  obtain ⟨value, isValue⟩ : ∃ value, row[column]? = some value := ⟨_, List.getElem?_eq_getElem inside⟩
  have here : (row.map goValue)[(sint.Z (W64 (column : Int))).toNat]? = some (goValue value) := by
    rw [position, List.getElem?_map, isValue]; rfl
  icases ownSlice_elem_acc _ (goValue value) slice dq (row.map goValue) (by word) here $$ Hrow with ⟨Hvalue, Hrow⟩
  have load := (Value.Value_access_load_Text (GF := GF)
    (sliceIndexRef Value (sint.Z (W64 (column : Int))) slice) (goValue value) dq).access_strict
  icases load $$ Hvalue with ⟨Hfield, Hvalue⟩
  wp_apply IntoValTyped.wp_load (t := go.string) _ _ _ $$ Hfield as Hfield
  rw [show (goValue value).Text' = Rows.textAt row column by
    unfold Rows.textAt; rw [isValue]; cases value <;> rfl]
  ihave Hrow := Hrow $$ [Hvalue Hfield]
  · iapply Hvalue $$ Hfield
  rw [list_set_lookup_self _ _ (goValue value) here]
  iapply HΦ $$ Hrow

/-- `row[column].Number` -/
theorem wp_row_number (slice : GoSlice) (column : Nat) (row : Rows.Row) (dq : DFrac)
    (inside : column < row.length) :
    {{ (slice ↦*{dq} row.map goValue : IProp GF) }}
      (App (Val (GoInstruction (GoLoad go.uint64)))
        (Val #(structFieldRef Value go!"Number" (sliceIndexRef Value (sint.Z (W64 (column : Int))) slice))))
    {{ RET #(W64 (Rows.numberAt row column : Int)); slice ↦*{dq} row.map goValue }} := by
  iintro %Φ Hrow HΦ
  ihave %rowLen := ownSlice_len $$ Hrow
  simp only [List.length_map] at rowLen
  have position : (sint.Z (W64 (column : Int))).toNat = column := by word
  obtain ⟨value, isValue⟩ : ∃ value, row[column]? = some value := ⟨_, List.getElem?_eq_getElem inside⟩
  have here : (row.map goValue)[(sint.Z (W64 (column : Int))).toNat]? = some (goValue value) := by
    rw [position, List.getElem?_map, isValue]; rfl
  icases ownSlice_elem_acc _ (goValue value) slice dq (row.map goValue) (by word) here $$ Hrow with ⟨Hvalue, Hrow⟩
  have load := (Value.Value_access_load_Number (GF := GF)
    (sliceIndexRef Value (sint.Z (W64 (column : Int))) slice) (goValue value) dq).access_strict
  icases load $$ Hvalue with ⟨Hfield, Hvalue⟩
  wp_apply IntoValTyped.wp_load (t := go.uint64) _ _ _ $$ Hfield as Hfield
  rw [show (goValue value).Number' = W64 (Rows.numberAt row column : Int) by
    unfold Rows.numberAt; rw [isValue]; cases value <;> rfl]
  ihave Hrow := Hrow $$ [Hvalue Hfield]
  · iapply Hvalue $$ Hfield
  rw [list_set_lookup_self _ _ (goValue value) here]
  iapply HΦ $$ Hrow

/-! ## For an application that answers each request after one action -/

variable (S : StoredApp) [Pos.Countable S.app.State] [Pos.Countable S.app.Result] (names : AppNames)

/-- `Get`, as `wp_Get`. -/
theorem wp_Get_stored (t : w64) (tl : Loc) (table : Rows.Table) (key : GoString) (txn : KvTxn) :
    {{ S.inDatabase (GF := GF) names ∗ isTable tl table ∗ kvTxn t txn }}
      (App (App (App (Val (@! Get)) (Val #t)) (Val #tl)) (Val #key))
    {{ (seen : Option (Option GoString)) (slice : GoSlice), RET (PairV #slice #seen.join.isSome);
        slice ↦* (table.rowOf key (seen.join.getD [])).map goValue ∗
        kvTxn t (txn.read (table.name, key) seen) }} := by
  iintro %Φ ⟨#Hdb, #Htable, Ht⟩ HΦ
  unfold StoredApp.inDatabase
  icases Hdb with ⟨#Happ, #Hdb⟩
  iapply wp_Get S.app names S.Stores t tl table key txn $$ [$Hdb $Happ $Htable $Ht] HΦ

/-- `GetForUpdate`, as `wp_GetForUpdate`. -/
theorem wp_GetForUpdate_stored (t : w64) (tl : Loc) (table : Rows.Table) (key : GoString) (txn : KvTxn) :
    {{ S.inDatabase (GF := GF) names ∗ isTable tl table ∗ kvTxn t txn }}
      (App (App (App (Val (@! GetForUpdate)) (Val #t)) (Val #tl)) (Val #key))
    {{ (seen : Option (Option GoString)) (slice : GoSlice), RET (PairV #slice #seen.join.isSome);
        slice ↦* (table.rowOf key (seen.join.getD [])).map goValue ∗
        kvTxn t (txn.read (table.name, key) seen) }} := by
  iintro %Φ ⟨#Hdb, #Htable, Ht⟩ HΦ
  unfold StoredApp.inDatabase
  icases Hdb with ⟨#Happ, #Hdb⟩
  iapply wp_GetForUpdate S.app names S.Stores t tl table key txn $$ [$Hdb $Happ $Htable $Ht] HΦ

/-- `Put`, as `wp_Put`. -/
theorem wp_Put_stored (t : w64) (tl : Loc) (table : Rows.Table) (slice : GoSlice) (row : Rows.Row) (dq : DFrac)
    (fits : table.Fits row) (txn : KvTxn) :
    {{ S.inDatabase (GF := GF) names ∗ isTable tl table ∗ slice ↦*{dq} row.map goValue ∗ kvTxn t txn }}
      (App (App (App (Val (@! Put)) (Val #t)) (Val #tl)) (Val #slice))
    {{ (after : KvTxn), RET #(); slice ↦*{dq} row.map goValue ∗ kvTxn t after ∗
        ⌜table.Puts row txn after⌝ }} := by
  iintro %Φ ⟨#Hdb, #Htable, Hrow, Ht⟩ HΦ
  unfold StoredApp.inDatabase
  icases Hdb with ⟨#Happ, #Hdb⟩
  iapply wp_Put S.app names S.Stores t tl table slice row dq fits txn $$ [$Hdb $Happ $Htable $Hrow $Ht] HΦ

/-- `Delete`, as `wp_Delete`. -/
theorem wp_Delete_stored (t : w64) (tl : Loc) (table : Rows.Table) (key : GoString) (txn : KvTxn) :
    {{ S.inDatabase (GF := GF) names ∗ isTable tl table ∗ kvTxn t txn }}
      (App (App (App (Val (@! Delete)) (Val #t)) (Val #tl)) (Val #key))
    {{ (after : KvTxn), RET #(); kvTxn t after ∗ ⌜table.Deletes key txn after⌝ }} := by
  iintro %Φ ⟨#Hdb, #Htable, Ht⟩ HΦ
  unfold StoredApp.inDatabase
  icases Hdb with ⟨#Happ, #Hdb⟩
  iapply wp_Delete S.app names S.Stores t tl table key txn $$ [$Hdb $Happ $Htable $Ht] HΦ

/-- `List`, as `wp_List`. -/
theorem wp_List_stored (t : w64) (tl : Loc) (table : Rows.Table) (after : GoString) (limit : w64) (txn : KvTxn) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.kv.rows ∗ S.inDatabase names ∗
        isTable tl table ∗ kvTxn t txn }}
      (App (App (App (App (Val (@! List')) (Val #t)) (Val #tl)) (Val #after)) (Val #limit))
    {{ (seen : Option (List KvRow)) (rows : GoSlice), RET #rows;
        ⌜(seen.getD []).length ≤ limit.toNat⌝ ∗ rows ↦* (seen.getD []).map KvRow.toGo ∗
        kvTxn t (txn.list ⟨table.name, after, limit.toNat⟩ seen) }} := by
  iintro %Φ ⟨#Hpkg, #Hdb, #Htable, Ht⟩ HΦ
  unfold StoredApp.inDatabase
  icases Hdb with ⟨#Happ, #Hdb⟩
  iapply wp_List S.app names S.Stores t tl table after limit txn $$ [$Hpkg $Hdb $Happ $Htable $Ht] HΦ

/-- `ListBy`, as `wp_ListBy`. -/
theorem wp_ListBy_stored (t : w64) (tl : Loc) (table : Rows.Table) (column : Nat) (value : Rows.Value)
    {c : Rows.Column} (isColumn : table.columns[column]? = some c) (fits : value.Fits c.kind) (after : GoString)
    (limit : w64) (txn : KvTxn) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.kv.rows ∗ S.inDatabase names ∗
        isTable tl table ∗ kvTxn t txn }}
      (App (App (App (App (App (App (Val (@! ListBy)) (Val #t)) (Val #tl)) (Val #(W64 (column : Int))))
        (Val #(goValue value))) (Val #after)) (Val #limit))
    {{ (seen : Option (List KvRow)) (rows : GoSlice), RET #rows;
        ⌜(seen.getD []).length ≤ limit.toNat⌝ ∗ rows ↦* (seen.getD []).map KvRow.toGo ∗
        kvTxn t (txn.list ⟨table.indexName column value.plain, after, limit.toNat⟩ seen) }} := by
  iintro %Φ ⟨#Hpkg, #Hdb, #Htable, Ht⟩ HΦ
  unfold StoredApp.inDatabase
  icases Hdb with ⟨#Happ, #Hdb⟩
  iapply wp_ListBy S.app names S.Stores t tl table column value isColumn fits after limit txn
    $$ [$Hpkg $Hdb $Happ $Htable $Ht] HΦ

end proof

end github_com.iasakura.wandler.kv.rows

end Perennial
