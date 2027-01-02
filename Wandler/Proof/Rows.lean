/-
The functions of package kv/rows do what `Wandler/Kv/Rows.lean` says.

`isTable t table` says that the Go value at `t` is the table `table`. A row `row : Rows.Row` is the Go slice of
`row.map goValue`.

* `wp_Get`, `wp_GetForUpdate`: the row that is read is `table.rowOf key` of what the transaction has noted.
* `wp_Put`, `wp_Delete`: the transaction after them is one that `Table.Puts` and `Table.Deletes` are true of.
* `wp_List`, `wp_ListBy`: the page that package kv returns for the table, or for the index of a column and a value.
* `wp_GetIn`, `wp_ListIn`, `wp_ListByIn`: the same in a view.
* `wp_Read`: the row that a row of a page is.

What follows of what was read, for a database that holds the table, is in `Wandler/Kv/RowsFacts.lean`.
-/
module

public import Wandler.Kv.RowsWrites
public import Wandler.Proof.AppSteps
public import Wandler.Proof.Chars
public import Wandler.Proof.Init
public import Wandler.Proof.Kv
public import Wandler.Proof.KvView
public import Wandler.Proof.Number
public import Wandler.Proof.Program
public import Wandler.GeneratedProof.github_com.iasakura.wandler.kv.rows

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.perennial.goose.model.strings (wp_string_len)

namespace github_com.iasakura.wandler.kv.rows

/-- The Go value of a column. -/
def goColumn [GooseExts] [GoGlobalContext] (column : Rows.Column) : Column :=
  ⟨column.name, W64 (column.kind.code : Int)⟩

/-- The Go value of a value of a row. -/
def goValue [GooseExts] [GoGlobalContext] : Rows.Value → Value
  | .text bytes => ⟨bytes, W64 0⟩
  | .number n => ⟨go!"", W64 (n : Int)⟩

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt kvExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.kv.rows.Assumptions]

package_initialization pkg_id.github_com.iasakura.wandler.kv.rows

/-! ## The bytes of a row -/

theorem wp_numberOf (text : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! numberOf)) (Val #text))
    {{ RET #(W64 (Rows.numberOf text : Int)); True }} := by
  wp_start
  wp_auto
  wp_apply wp_ParseUint as %n %ok %parsed
  have limit : uint.nat (W64 18446744073709551615) = 2 ^ 64 - 1 := by decide
  rw [limit] at parsed
  have number : Rows.numberOf text = if ok then uint.nat n else 0 := by
    unfold Rows.numberOf
    cases ok with
    | true =>
      obtain ⟨notEmpty, digits, same, -⟩ := parsed
      rw [show Bytes.toNat? text = some (decimalOf text) from ite_eq_left ⟨notEmpty, digits⟩, ← same]
      simp [Option.filter, show uint.nat n < 2 ^ 64 by word]
    | false =>
      unfold Bytes.toNat?
      split
      · next isNumber =>
        rcases parsed with empty | other | large
        · exact absurd empty isNumber.1
        · rw [isNumber.2] at other; cases other
        · rw [show text.foldl _ 0 = decimalOf text from rfl]
          simp [Option.filter, show ¬ decimalOf text < 2 ^ 64 by omega]
      · rfl
  cases ok with
  | false =>
    wp_auto
    rw [show (W64 0 : w64) = W64 (Rows.numberOf text : Int) by rw [number]; rfl]
    iapply HΦ; itrivial
  | true =>
    wp_auto
    rw [show n = W64 (Rows.numberOf text : Int) by rw [number]; simp]
    iapply HΦ; itrivial

/-- Where the length of a field is no number, or more than what follows, the field is all that follows. -/
theorem cutField_all {size after : Bytes}
    (none : size = [] ∨ size.all Byte.isDigit = false ∨ after.length < decimalOf size) :
    after.length ≤ (Bytes.toNat? size).getD after.length := by
  unfold Bytes.toNat?
  split
  · next isNumber =>
    rcases none with empty | other | large
    · exact absurd empty isNumber.1
    · rw [isNumber.2] at other; cases other
    · exact Nat.le_of_lt large
  · exact Nat.le_refl _

/-- `s[:j]`, where `j` is the number `b`. -/
theorem slice_to_number {s : GoString} {j : w64} {b : Nat} {e : Expr} (hj : sint.Z j = (b : Int))
    (inside : b ≤ s.length) :
    (if 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z j ∧ sint.Z j ≤ (s.length : Int) then
      Val #((s.drop 0).take (sint.nat j - 0)) else e) = Val #(s.take b) := by
  have zero : sint.Z (W64 0) = 0 := by decide
  rw [ite_eq_left (by omega), show sint.nat j = b by word, List.drop_zero, Nat.sub_zero]

theorem wp_cut (text : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! cut)) (Val #text))
    {{ RET (PairV #(Rows.cutField text).1 #(Rows.cutField text).2); True }} := by
  wp_start
  wp_auto
  wp_apply wp_Cut as %size %after %found %isCut
  unfold Rows.cutField
  cases found with
  | false =>
    rw [show Wandler.cutByte Rows.colon text = none from isCut]
    wp_auto
    iapply HΦ; itrivial
  | true =>
    rw [show Wandler.cutByte Rows.colon text = some (size, after) from isCut]
    dsimp only
    wp_auto
    wp_apply wp_string_len as %short
    wp_apply wp_ParseUint as %n %ok %parsed
    have length : uint.nat (W64 (after.length : Int)) = after.length := by word
    rw [length] at parsed
    cases ok with
    | false =>
      wp_auto
      have all := cutField_all parsed
      rw [List.take_of_length_le all, List.drop_eq_nil_of_le all]
      iapply HΦ; itrivial
    | true =>
      wp_auto
      obtain ⟨notEmpty, digits, isNumber, inside⟩ := parsed
      rw [show Bytes.toNat? size = some (uint.nat n) by
        rw [isNumber]; exact ite_eq_left ⟨notEmpty, digits⟩, Option.getD_some]
      rw [slice_to_number (b := uint.nat n) (by word) inside]
      wp_auto
      wp_apply wp_string_len as -
      rw [slice_from_word short (k := uint.nat n) (by word) inside rfl]
      wp_auto
      iapply HΦ; itrivial

/-- A value of a row that fits a table is of the kind of its column. -/
theorem fits_at {row : Rows.Row} {kinds : List Rows.Kind} (fits : List.Forall₂ Rows.Value.Fits row kinds)
    {position : Nat} {value : Rows.Value} {kind : Rows.Kind} (isValue : row[position]? = some value)
    (isKind : kinds[position]? = some kind) : value.Fits kind := by
  induction fits generalizing position with
  | nil => cases isValue
  | cons first _ ih =>
    cases position with
    | zero => cases isValue; cases isKind; exact first
    | succ position => exact ih isValue isKind

/-- A row that fits a table begins with its key. -/
theorem fits_keyed {table : Rows.Table} (valid : table.Valid) {row : Rows.Row} (fits : table.Fits row) :
    ∃ (key : Bytes) (rest : List Rows.Value), row = .text key :: rest := by
  have keyed := valid.keyed
  unfold Rows.Table.Fits at fits
  generalize table.columns.map Rows.Column.kind = kinds at fits keyed
  cases fits with
  | nil => cases keyed
  | @cons value kind rest kinds first _ =>
    cases keyed
    cases value with
    | text key => exact ⟨key, rest, rfl⟩
    | number n => exact absurd rfl first.1

theorem wp_plain (value : Rows.Value) (kind : Rows.Kind) (fits : value.Fits kind) :
    {{ (True : IProp GF) }}
      (App (App (Val (@! plain)) (Val #(goValue value))) (Val #(W64 (kind.code : Int))))
    {{ RET #(value.plain : GoString); True }} := by
  wp_start
  wp_auto
  cases value with
  | text bytes =>
    cases fits
    wp_auto
    rw [show (Rows.Value.text bytes).plain = bytes from rfl]
    iapply HΦ; itrivial
  | number n =>
    obtain ⟨other, small⟩ := fits
    have code : decide (W64 (kind.code : Int) = W64 0) = false := by
      cases kind <;> first | exact absurd rfl other | decide
    rw [code]
    wp_auto
    wp_apply wp_FormatUint
    rw [show uint.nat (W64 (n : Int)) = n by word, show (Rows.Value.number n).plain = Bytes.ofNat n from rfl]
    iapply HΦ; itrivial

/-! ## Tables -/

/-- The Go value at `t` is the table `table`, for good. -/
def isTable (t : Loc) (table : Rows.Table) : IProp GF :=
  iprop(∃ columns indexes : GoSlice,
    "#Ht" ∷ t ↦□ Table.mk table.name columns indexes ∗
    "#Hcolumns" ∷ columns ↦*□ table.columns.map goColumn ∗
    "#Hindexes" ∷ indexes ↦*□ table.indexes.map (fun column : Nat => W64 (column : Int)) ∗
    "%Hvalid" ∷ ⌜table.Valid⌝)

instance isTable_persistent (t : Loc) (table : Rows.Table) : Persistent (isTable (GF := GF) t table) := by
  unfold isTable named; infer_instance

/-- What `isTable` says, for a proof that keeps `isTable` too. -/
theorem isTable_open (t : Loc) (table : Rows.Table) :
    isTable (GF := GF) t table ⊢ ∃ columns indexes : GoSlice,
      t ↦□ Table.mk table.name columns indexes ∗ columns ↦*□ table.columns.map goColumn ∗
      indexes ↦*□ table.indexes.map (fun column : Nat => W64 (column : Int)) ∗ ⌜table.Valid⌝ := by
  unfold isTable
  iintro H
  iNamed H
  iexists columns, indexes
  iframe #
  ipureintro; exact Hvalid

theorem wp_fields (t : Loc) (table : Rows.Table) (slice : GoSlice) (row : Rows.Row) (dq : DFrac)
    (fits : table.Fits row) :
    {{ isTable (GF := GF) t table ∗ slice ↦*{dq} row.map goValue }}
      (App (App (Val (@! fields)) (Val #t)) (Val #slice))
    {{ RET #(Rows.fields row : GoString); slice ↦*{dq} row.map goValue }} := by
  wp_start as ⟨#Htable, Hrow⟩
  unfold isTable
  iNamed Htable
  iStructNamed Ht
  wp_auto
  ihave %columnsLen := ownSlice_len $$ Hcolumns
  ihave %rowLen := ownSlice_len $$ Hrow
  simp only [List.length_map] at columnsLen rowLen
  have sameLen : row.length = table.columns.length := by
    have := List.Forall₂.length_eq fits; rwa [List.length_map] at this
  have keyed : 0 < table.columns.length := by
    have := Hvalid.keyed
    cases hc : table.columns with
    | nil => rw [hc] at this; cases this
    | cons => exact Nat.succ_pos _
  ihave HI : (∃ done : Nat, "i" ∷ i_ptr ↦ W64 ((done + 1 : Nat) : Int) ∗
      "text" ∷ text_ptr ↦ ((row.tail.take done).map Rows.Value.field).flatten ∗
      "Hrow" ∷ slice ↦*{dq} row.map goValue ∗
      "%Hdone" ∷ ⌜done + 1 ≤ table.columns.length⌝ : IProp GF) $$ [i text Hrow]
  · iexists 0
    iframe
    ipureintro; exact keyed
  wp_for HI
  by_cases more : done + 1 < table.columns.length
  · rw [_root_.decide_eq_true (show uint.Z (W64 ((done + 1 : Nat) : Int)) < uint.Z columns.len by word),
      ite_eq_left rfl]
    obtain ⟨column, isColumn⟩ : ∃ column, table.columns[done + 1]? = some column :=
      ⟨_, List.getElem?_eq_getElem more⟩
    obtain ⟨value, isValue⟩ : ∃ value, row[done + 1]? = some value :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have position : (sint.Z (W64 ((done + 1 : Nat) : Int))).toNat = done + 1 := by word
    wp_auto
    rw [ite_eq_left (by word)]
    wp_apply wp_load_slice_index columns _ _ _ (goColumn column) (by word) $$ [$Hcolumns] as -
    · ipureintro; rw [List.getElem?_map, position, isColumn]; rfl
    rw [ite_eq_left (by word)]
    wp_apply wp_load_slice_index slice _ _ _ (goValue value) (by word) $$ [$Hrow] as Hrow
    · ipureintro; rw [List.getElem?_map, position, isValue]; rfl
    wp_apply wp_plain value column.kind (fits_at fits isValue (by rw [List.getElem?_map, isColumn]; rfl))
    wp_apply wp_string_len as %short
    wp_apply wp_FormatUint
    wp_for_post
    iframe
    iexists done + 1
    rw [show W64 ((done + 1 : Nat) : Int) + W64 1 = W64 ((done + 1 + 1 : Nat) : Int) by word,
      show ((row.tail.take (done + 1)).map Rows.Value.field).flatten =
        ((row.tail.take done).map Rows.Value.field).flatten ++
          Bytes.ofNat (uint.nat (W64 (value.plain.length : Int))) ++ [58#8] ++ value.plain by
        rw [List.take_add_one, show row.tail[done]? = some value by rw [List.getElem?_tail]; exact isValue,
          show uint.nat (W64 (value.plain.length : Int)) = value.plain.length by word]
        simp [Rows.Value.field, ascii]]
    iframe
    ipureintro; exact more
  · have last : done + 1 = table.columns.length := by omega
    rw [_root_.decide_eq_false (show ¬ uint.Z (W64 ((done + 1 : Nat) : Int)) < uint.Z columns.len by word),
      ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
    wp_auto
    rw [show ((row.tail.take done).map Rows.Value.field).flatten = Rows.fields row by
      unfold Rows.fields; rw [List.take_of_length_le (by rw [List.length_tail]; omega)]]
    iapply HΦ $$ Hrow

/-- What is left of a text after the fields of columns of these kinds. -/
def restOf : List Rows.Kind → Bytes → Bytes
  | [], text => text
  | _ :: kinds, text => restOf kinds (Rows.cutField text).2

theorem valuesOf_append (kinds more : List Rows.Kind) (text : Bytes) :
    Rows.valuesOf (kinds ++ more) text = Rows.valuesOf kinds text ++ Rows.valuesOf more (restOf kinds text) := by
  induction kinds generalizing text with
  | nil => rfl
  | cons kind kinds ih => simp [Rows.valuesOf, restOf, ih]

theorem restOf_append (kinds more : List Rows.Kind) (text : Bytes) :
    restOf (kinds ++ more) text = restOf more (restOf kinds text) := by
  induction kinds generalizing text with
  | nil => rfl
  | cons kind kinds ih => simp [restOf, ih]

/-- `rowOf` reads a row of the table off any bytes. -/
theorem wp_rowOf (t : Loc) (table : Rows.Table) (key text : GoString) :
    {{ isTable (GF := GF) t table }}
      (App (App (App (Val (@! rowOf)) (Val #t)) (Val #key)) (Val #text))
    {{ (slice : GoSlice), RET #slice; slice ↦* (table.rowOf key text).map goValue }} := by
  wp_start as #Htable
  unfold isTable
  iNamed Htable
  iStructNamed Ht
  wp_auto
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %first ⟨Hs, Hcap⟩
  wp_auto
  ihave %columnsLen := ownSlice_len $$ Hcolumns
  simp only [List.length_map] at columnsLen
  have keyed : 0 < table.columns.length := by
    have := Hvalid.keyed
    cases hc : table.columns with
    | nil => rw [hc] at this; cases this
    | cons => exact Nat.succ_pos _
  have kindAt {done : Nat} {column : Rows.Column} (isColumn : table.columns[done + 1]? = some column) :
      (table.columns.tail.map Rows.Column.kind)[done]? = some column.kind := by
    rw [List.getElem?_map, List.getElem?_tail, isColumn]; rfl
  have kindsLen : (table.columns.tail.map Rows.Column.kind).length + 1 = table.columns.length := by
    rw [List.length_map, List.length_tail]; omega
  unfold Rows.Table.rowOf
  generalize table.columns.tail.map Rows.Column.kind = kinds at kindAt kindsLen
  ihave HI : (∃ (done : Nat) (sl : GoSlice), "i" ∷ i_ptr ↦ W64 ((done + 1 : Nat) : Int) ∗
      "row" ∷ row_ptr ↦ sl ∗ "rest" ∷ rest_ptr ↦ restOf (kinds.take done) text ∗
      "Hs" ∷ sl ↦* (Rows.Value.text key :: Rows.valuesOf (kinds.take done) text).map goValue ∗
      "Hcap" ∷ ownSliceCap Value sl (DFrac.own 1) ∗
      "%Hdone" ∷ ⌜done + 1 ≤ table.columns.length⌝ : IProp GF) $$ [i row rest Hs Hcap]
  · iexists 0, _
    rw [show restOf (kinds.take 0) text = text from rfl,
      show (Rows.Value.text key :: Rows.valuesOf (kinds.take 0) text).map goValue = [(⟨key, 0⟩ : Value)] from rfl]
    iframe
    ipureintro; exact keyed
  wp_for HI
  by_cases more : done + 1 < table.columns.length
  · rw [_root_.decide_eq_true (show uint.Z (W64 ((done + 1 : Nat) : Int)) < uint.Z columns.len by word),
      ite_eq_left rfl]
    obtain ⟨column, isColumn⟩ : ∃ column, table.columns[done + 1]? = some column :=
      ⟨_, List.getElem?_eq_getElem more⟩
    have position : (sint.Z (W64 ((done + 1 : Nat) : Int))).toNat = done + 1 := by word
    wp_auto
    wp_apply wp_cut
    rw [ite_eq_left (by word)]
    wp_apply wp_load_slice_index columns _ _ _ (goColumn column) (by word) $$ [$Hcolumns] as -
    · ipureintro; rw [List.getElem?_map, position, isColumn]; rfl
    have step : kinds.take (done + 1) = kinds.take done ++ [column.kind] := by
      rw [List.take_add_one, kindAt isColumn]; rfl
    have values : Rows.valuesOf (kinds.take (done + 1)) text = Rows.valuesOf (kinds.take done) text ++
        [Rows.Value.read column.kind (Rows.cutField (restOf (kinds.take done) text)).1] := by
      rw [step, valuesOf_append]; rfl
    have left : restOf (kinds.take (done + 1)) text = (Rows.cutField (restOf (kinds.take done) text)).2 := by
      rw [step, restOf_append]; rfl
    have next : W64 ((done + 1 : Nat) : Int) + W64 1 = W64 ((done + 1 + 1 : Nat) : Int) := by word
    by_cases isText : column.kind = .text
    · rw [decide_true_of (by rw [isText]; rfl)]
      wp_auto
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %one ⟨Hone, -⟩
      wp_auto
      wp_apply wp_slice_append $$ [$Hs $Hcap $Hone] as %sl' ⟨Hs, Hcap, -⟩
      wp_for_post
      iframe
      iexists done + 1, sl'
      rw [values, left, next, isText, ← List.cons_append, List.map_append,
        show [Rows.Value.read .text (Rows.cutField (restOf (kinds.take done) text)).1].map goValue =
          [(⟨(Rows.cutField (restOf (kinds.take done) text)).1, 0⟩ : Value)] from rfl]
      iframe
      ipureintro; exact more
    · rw [decide_false_of (by cases h : column.kind <;> first | exact absurd h isText | decide)]
      wp_auto
      wp_apply wp_numberOf
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %one ⟨Hone, -⟩
      wp_auto
      wp_apply wp_slice_append $$ [$Hs $Hcap $Hone] as %sl' ⟨Hs, Hcap, -⟩
      wp_for_post
      iframe
      iexists done + 1, sl'
      rw [values, left, next, ← List.cons_append, List.map_append,
        show [Rows.Value.read column.kind (Rows.cutField (restOf (kinds.take done) text)).1].map goValue =
          [(⟨[], W64 (Rows.numberOf (Rows.cutField (restOf (kinds.take done) text)).1 : Int)⟩ : Value)] by
            cases h : column.kind <;> first | exact absurd h isText | rfl]
      iframe
      ipureintro; exact more
  · have last : done + 1 = table.columns.length := by omega
    rw [_root_.decide_eq_false (show ¬ uint.Z (W64 ((done + 1 : Nat) : Int)) < uint.Z columns.len by word),
      ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
    wp_auto
    rw [List.take_of_length_le (by omega)]
    iapply HΦ $$ Hs

/-- `indexOf` is the name of the table of the database that has the rows with `value` in the column. -/
theorem wp_indexOf (t : Loc) (table : Rows.Table) (column : Nat) (value : Rows.Value) {c : Rows.Column}
    (isColumn : table.columns[column]? = some c) (fits : value.Fits c.kind) :
    {{ isTable (GF := GF) t table }}
      (App (App (App (Val (@! indexOf)) (Val #t)) (Val #(W64 (column : Int)))) (Val #(goValue value)))
    {{ RET #(table.indexName column value.plain : GoString); True }} := by
  wp_start as #Htable
  unfold isTable
  iNamed Htable
  iStructNamed Ht
  ihave %columnsLen := ownSlice_len $$ Hcolumns
  simp only [List.length_map] at columnsLen
  have inside : column < table.columns.length := (List.getElem?_eq_some_iff.1 isColumn).1
  have position : (sint.Z (W64 (column : Int))).toNat = column := by word
  wp_auto
  rw [ite_eq_left (by word)]
  wp_apply wp_load_slice_index columns _ _ _ (goColumn c) (by word) $$ [$Hcolumns] as -
  · ipureintro; rw [List.getElem?_map, position, isColumn]; rfl
  wp_apply wp_plain value c.kind fits
  rw [show table.name ++ [47#8] ++ c.name ++ [47#8] ++ value.plain = table.indexName column value.plain by
    unfold Rows.Table.indexName; rw [isColumn]; rfl]
  iapply HΦ; itrivial

/-- `Read` is the row that a row of a page is. -/
theorem wp_Read (t : Loc) (table : Rows.Table) (kept : KvRow) :
    {{ isTable (GF := GF) t table }}
      (App (App (Val (@! Read)) (Val #t)) (Val #kept.toGo))
    {{ (slice : GoSlice), RET #slice; slice ↦* (table.rowOf kept.1 kept.2).map goValue }} := by
  wp_start as #Htable
  wp_auto
  wp_apply wp_rowOf t table kept.1 kept.2 $$ [$Htable] as %slice Hslice
  iapply HΦ $$ Hslice

/-! ## One row in a transaction -/

variable (A : Wandler.App) [Pos.Countable A.State] [Pos.Countable A.Result] (names : AppNames)
  (Stores : KvStore → A.State → Prop)

/-- `Get` reads the row of a key: it returns `table.rowOf key` of what the transaction has noted, and whether there is
a row. What follows from it is said when the transaction commits (`Rows.Table.Holds.found`,
`Rows.Table.Holds.missing`). -/
theorem wp_Get (t : w64) (tl : Loc) (table : Rows.Table) (key : GoString) (txn : KvTxn) :
    {{ A.inDatabase (GF := GF) names Stores ∗ A.isApp names ∗ isTable tl table ∗ kvTxn t txn }}
      (App (App (App (Val (@! Get)) (Val #t)) (Val #tl)) (Val #key))
    {{ (seen : Option (Option GoString)) (slice : GoSlice), RET (PairV #slice #seen.join.isSome);
        slice ↦* (table.rowOf key (seen.join.getD [])).map goValue ∗
        kvTxn t (txn.read (table.name, key) seen) }} := by
  wp_start as ⟨#Hdb, #Happ, #Htable, Ht⟩
  ihave ⟨%columns, %indexes, #Htl, #Hcolumns, #Hindexes, %Hvalid⟩ := isTable_open tl table $$ Htable
  iStructNamed Htl
  wp_auto
  wp_apply kv.wp_Get A names Stores t table.name key txn $$ [$Hdb $Happ $Ht] as %seen Ht
  wp_apply wp_rowOf tl table key (seen.join.getD []) $$ [$Htable] as %slice Hslice
  iapply HΦ $$ %seen %slice
  iframe

/-- `GetForUpdate` has the specification of `Get`. -/
theorem wp_GetForUpdate (t : w64) (tl : Loc) (table : Rows.Table) (key : GoString) (txn : KvTxn) :
    {{ A.inDatabase (GF := GF) names Stores ∗ A.isApp names ∗ isTable tl table ∗ kvTxn t txn }}
      (App (App (App (Val (@! GetForUpdate)) (Val #t)) (Val #tl)) (Val #key))
    {{ (seen : Option (Option GoString)) (slice : GoSlice), RET (PairV #slice #seen.join.isSome);
        slice ↦* (table.rowOf key (seen.join.getD [])).map goValue ∗
        kvTxn t (txn.read (table.name, key) seen) }} := by
  wp_start as ⟨#Hdb, #Happ, #Htable, Ht⟩
  ihave ⟨%columns, %indexes, #Htl, #Hcolumns, #Hindexes, %Hvalid⟩ := isTable_open tl table $$ Htable
  iStructNamed Htl
  wp_auto
  wp_apply kv.wp_GetForUpdate A names Stores t table.name key txn $$ [$Hdb $Happ $Ht] as %seen Ht
  wp_apply wp_rowOf tl table key (seen.join.getD []) $$ [$Htable] as %slice Hslice
  iapply HΦ $$ %seen %slice
  iframe

/-- `forget` reads the row of the key, if the table has an index, and removes it from the indexes. -/
theorem wp_forget (t : w64) (tl : Loc) (table : Rows.Table) (key : GoString) (txn : KvTxn) :
    {{ A.inDatabase (GF := GF) names Stores ∗ A.isApp names ∗ isTable tl table ∗ kvTxn t txn }}
      (App (App (App (Val (@! forget)) (Val #t)) (Val #tl)) (Val #key))
    {{ (seen : Option (Option GoString)), RET #(); kvTxn t (table.forget key seen txn) }} := by
  wp_start as ⟨#Hdb, #Happ, #Htable, Ht⟩
  ihave ⟨%columns, %indexes, #Htl, #Hcolumns, #Hindexes, %Hvalid⟩ := isTable_open tl table $$ Htable
  iStructNamed Htl
  ihave %indexesLen := ownSlice_len $$ Hindexes
  ihave %columnsLen := ownSlice_len $$ Hcolumns
  simp only [List.length_map] at indexesLen columnsLen
  wp_auto
  by_cases noIndex : table.indexes = []
  · rw [decide_true_of (by rw [noIndex] at indexesLen; simp only [List.length_nil] at indexesLen; word)]
    wp_auto
    iapply HΦ $$ %none
    rw [show table.forget key none txn = txn by unfold Rows.Table.forget; exact ite_eq_left noIndex]
    iexact Ht
  rw [decide_false_of (show ¬ indexes.len = W64 0 by
    have pos := List.length_pos_iff.2 noIndex
    intro zero
    rw [zero, show sint.nat (W64 0) = 0 by decide] at indexesLen
    omega)]
  wp_auto
  wp_apply kv.wp_Get A names Stores t table.name key txn $$ [$Hdb $Happ $Ht] as %seen Ht
  cases isSeen : seen.join with
  | none =>
    simp only [Option.isSome_none, Bool.not_false]
    wp_auto
    iapply HΦ $$ %seen
    rw [show table.forget key seen txn = txn.read (table.name, key) seen by
      unfold Rows.Table.forget; rw [ite_eq_right noIndex, isSeen]]
    iexact Ht
  | some text =>
    simp only [Option.isSome_some, Bool.not_true, Option.getD_some]
    wp_auto
    wp_apply wp_rowOf tl table key text $$ [$Htable] as %old Hold
    ihave %oldLen := ownSlice_len $$ Hold
    rw [List.length_map, Rows.Table.rowOf_length Hvalid] at oldLen
    ihave HI : (∃ done : Nat, "i" ∷ i_ptr ↦ W64 (done : Int) ∗
        "Ht" ∷ kvTxn t ((table.indexes.take done).foldl
          (fun txn column => txn.write (table.indexName column ((table.rowOf key text).plainAt column), key) none)
          (txn.read (table.name, key) seen)) ∗
        "Hold" ∷ old ↦* (table.rowOf key text).map goValue ∗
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
      obtain ⟨value, isValue⟩ : ∃ value, (table.rowOf key text)[c]? = some value :=
        ⟨_, List.getElem?_eq_getElem (by rw [Rows.Table.rowOf_length Hvalid]; exact indexed.2)⟩
      have position : (sint.Z (W64 (done : Int))).toNat = done := by word
      have position' : (sint.Z (W64 (c : Int))).toNat = c := by word
      wp_auto
      rw [ite_eq_left (by word)]
      wp_apply wp_load_slice_index indexes _ _ _ (W64 (c : Int)) (by word) $$ [$Hindexes] as -
      · ipureintro; rw [List.getElem?_map, position, isIndex]; rfl
      rw [ite_eq_left (by word)]
      wp_apply wp_load_slice_index old _ _ _ (goValue value) (by word) $$ [$Hold] as Hold
      · ipureintro; rw [List.getElem?_map, position', isValue]; rfl
      wp_apply wp_indexOf tl table c value isColumn
        (fits_at (Rows.Table.rowOf_fits Hvalid key text) isValue (by rw [List.getElem?_map, isColumn]; rfl))
        $$ [$Htable]
      wp_apply kv.wp_Delete $$ [$Ht] as Ht
      wp_for_post
      iframe
      iexists done + 1
      rw [show W64 (done : Int) + W64 1 = W64 ((done + 1 : Nat) : Int) by word, List.take_add_one, isIndex,
        List.foldl_append]
      simp only [Option.toList_some, List.foldl_cons, List.foldl_nil]
      rw [show (table.rowOf key text).plainAt c = value.plain by unfold Rows.Row.plainAt; rw [isValue]; rfl]
      iframe
      ipureintro; exact more
    · have last : done = table.indexes.length := by omega
      rw [_root_.decide_eq_false (show ¬ uint.Z (W64 (done : Int)) < uint.Z indexes.len by word),
        ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
      wp_auto
      iapply HΦ $$ %seen
      rw [show table.forget key seen txn = (table.indexes.take done).foldl
          (fun txn column => txn.write (table.indexName column ((table.rowOf key text).plainAt column), key) none)
          (txn.read (table.name, key) seen) by
        unfold Rows.Table.forget; rw [ite_eq_right noIndex, isSeen, List.take_of_length_le (by omega)]]
      iexact Ht

/-- `Put` builds the transaction `table.put`, where `seen` is what it has read of the row that was there. -/
theorem wp_Put_exact (t : w64) (tl : Loc) (table : Rows.Table) (slice : GoSlice) (row : Rows.Row) (dq : DFrac)
    (fits : table.Fits row) (txn : KvTxn) :
    {{ A.inDatabase (GF := GF) names Stores ∗ A.isApp names ∗ isTable tl table ∗
        slice ↦*{dq} row.map goValue ∗ kvTxn t txn }}
      (App (App (App (Val (@! Put)) (Val #t)) (Val #tl)) (Val #slice))
    {{ (seen : Option (Option GoString)), RET #(); slice ↦*{dq} row.map goValue ∗
        kvTxn t (table.put row seen txn) ∗ ⌜table.Valid⌝ }} := by
  wp_start as ⟨#Hdb, #Happ, #Htable, Hrow, Ht⟩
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
  wp_apply wp_forget A names Stores t tl table key txn $$ [$Hdb $Happ $Htable $Ht] as %seen Ht
  wp_apply wp_fields tl table slice row dq fits $$ [$Htable $Hrow] as Hrow
  ihave HI : (∃ done : Nat, "i" ∷ i_ptr ↦ W64 (done : Int) ∗
      "Ht" ∷ kvTxn t ((table.indexes.take done).foldl
        (fun txn column => txn.write (table.indexName column (row.plainAt column), row.key) (some (Rows.fields row)))
        (table.forget row.key seen txn)) ∗
      "Hrow" ∷ slice ↦*{dq} row.map goValue ∗
      "%Hdone" ∷ ⌜done ≤ table.indexes.length⌝ : IProp GF) $$ [i Ht Hrow]
  · iexists 0
    rw [isKey]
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
    iapply HΦ $$ %seen
    iframe Hrow
    isplitl
    · unfold Rows.Table.put
      rw [List.take_of_length_le (by omega), isKey]
      iexact Ht
    · ipureintro; exact Hvalid

/-- `Put` writes the row to the table and to its indexes: the transaction after it is one that `Table.Puts` is true
of. -/
theorem wp_Put (t : w64) (tl : Loc) (table : Rows.Table) (slice : GoSlice) (row : Rows.Row) (dq : DFrac)
    (fits : table.Fits row) (txn : KvTxn) :
    {{ A.inDatabase (GF := GF) names Stores ∗ A.isApp names ∗ isTable tl table ∗
        slice ↦*{dq} row.map goValue ∗ kvTxn t txn }}
      (App (App (App (Val (@! Put)) (Val #t)) (Val #tl)) (Val #slice))
    {{ (after : KvTxn), RET #(); slice ↦*{dq} row.map goValue ∗ kvTxn t after ∗
        ⌜table.Puts row txn after⌝ }} := by
  iintro %Φ Hpre HΦ
  wp_apply wp_Put_exact A names Stores t tl table slice row dq fits txn $$ Hpre as %seen ⟨Hrow, Ht, %valid⟩
  iapply HΦ $$ %(table.put row seen txn)
  iframe
  ipureintro; exact Rows.Table.put_puts valid fits seen txn

/-- `Delete` builds the transaction `table.delete`, where `seen` is what it has read of the row that was there. -/
theorem wp_Delete_exact (t : w64) (tl : Loc) (table : Rows.Table) (key : GoString) (txn : KvTxn) :
    {{ A.inDatabase (GF := GF) names Stores ∗ A.isApp names ∗ isTable tl table ∗ kvTxn t txn }}
      (App (App (App (Val (@! Delete)) (Val #t)) (Val #tl)) (Val #key))
    {{ (seen : Option (Option GoString)), RET #(); kvTxn t (table.delete key seen txn) ∗ ⌜table.Valid⌝ }} := by
  wp_start as ⟨#Hdb, #Happ, #Htable, Ht⟩
  ihave ⟨%columns, %indexes, #Htl, #Hcolumns, #Hindexes, %Hvalid⟩ := isTable_open tl table $$ Htable
  iStructNamed Htl
  wp_auto
  wp_apply wp_forget A names Stores t tl table key txn $$ [$Hdb $Happ $Htable $Ht] as %seen Ht
  wp_apply kv.wp_Delete $$ [$Ht] as Ht
  iapply HΦ $$ %seen
  isplitl
  · unfold Rows.Table.delete
    iexact Ht
  · ipureintro; exact Hvalid

/-- `Delete` removes the row of a key from the table and from its indexes: the transaction after it is one that
`Table.Deletes` is true of. -/
theorem wp_Delete (t : w64) (tl : Loc) (table : Rows.Table) (key : GoString) (txn : KvTxn) :
    {{ A.inDatabase (GF := GF) names Stores ∗ A.isApp names ∗ isTable tl table ∗ kvTxn t txn }}
      (App (App (App (Val (@! Delete)) (Val #t)) (Val #tl)) (Val #key))
    {{ (after : KvTxn), RET #(); kvTxn t after ∗ ⌜table.Deletes key txn after⌝ }} := by
  iintro %Φ Hpre HΦ
  wp_apply wp_Delete_exact A names Stores t tl table key txn $$ Hpre as %seen ⟨Ht, %valid⟩
  iapply HΦ $$ %(table.delete key seen txn)
  iframe
  ipureintro; exact Rows.Table.delete_deletes valid key seen txn

/-! ## Pages in a transaction -/

/-- `List` reads a page of the table. It returns the rows `seen.getD []` of package kv, and the transaction notes
`seen`. When the transaction commits, they are the page of the rows of the table (`Rows.Table.Holds.page`). -/
theorem wp_List (t : w64) (tl : Loc) (table : Rows.Table) (after : GoString) (limit : w64) (txn : KvTxn) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.kv.rows ∗
        A.inDatabase (GF := GF) names Stores ∗ A.isApp names ∗ isTable tl table ∗ kvTxn t txn }}
      (App (App (App (App (Val (@! List')) (Val #t)) (Val #tl)) (Val #after)) (Val #limit))
    {{ (seen : Option (List KvRow)) (rows : GoSlice), RET #rows;
        ⌜(seen.getD []).length ≤ limit.toNat⌝ ∗ rows ↦* (seen.getD []).map KvRow.toGo ∗
        kvTxn t (txn.list ⟨table.name, after, limit.toNat⟩ seen) }} := by
  wp_start as ⟨#Hdb, #Happ, #Htable, Ht⟩
  ihave ⟨%columns, %indexes, #Htl, #Hcolumns, #Hindexes, %Hvalid⟩ := isTable_open tl table $$ Htable
  iStructNamed Htl
  wp_auto
  wp_apply kv.wp_List A names Stores t table.name after limit txn $$ [$Hdb $Happ $Ht] as %seen %rows Hrows
  iapply HΦ $$ %seen %rows Hrows

/-- `ListBy` reads a page of the rows that have `value` in a column. When the transaction commits, the rows that it
returns are the page of these rows, if the column has an index (`Rows.Table.Holds.pageBy`). -/
theorem wp_ListBy (t : w64) (tl : Loc) (table : Rows.Table) (column : Nat) (value : Rows.Value) {c : Rows.Column}
    (isColumn : table.columns[column]? = some c) (fits : value.Fits c.kind) (after : GoString) (limit : w64)
    (txn : KvTxn) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.kv.rows ∗
        A.inDatabase (GF := GF) names Stores ∗ A.isApp names ∗ isTable tl table ∗ kvTxn t txn }}
      (App (App (App (App (App (App (Val (@! ListBy)) (Val #t)) (Val #tl)) (Val #(W64 (column : Int))))
        (Val #(goValue value))) (Val #after)) (Val #limit))
    {{ (seen : Option (List KvRow)) (rows : GoSlice), RET #rows;
        ⌜(seen.getD []).length ≤ limit.toNat⌝ ∗ rows ↦* (seen.getD []).map KvRow.toGo ∗
        kvTxn t (txn.list ⟨table.indexName column value.plain, after, limit.toNat⟩ seen) }} := by
  wp_start as ⟨#Hdb, #Happ, #Htable, Ht⟩
  wp_auto
  wp_apply wp_indexOf tl table column value isColumn fits $$ [$Htable]
  wp_apply kv.wp_List A names Stores t (table.indexName column value.plain) after limit txn
    $$ [$Hdb $Happ $Ht] as %seen %rows Hrows
  iapply HΦ $$ %seen %rows Hrows

/-! ## In a view -/

/-- `GetIn` is `Get` in a view. -/
theorem wp_GetIn (v : kv.View) (sees : Option KvStore) (tl : Loc) (table : Rows.Table) (key : GoString) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.kv.rows ∗ isTable tl table ∗
        kv.ownView v sees }}
      (App (App (App (Val (@! GetIn)) (Val #v)) (Val #tl)) (Val #key))
    {{ (seen : Option GoString) (slice : GoSlice), RET (PairV #slice #seen.isSome);
        slice ↦* (table.rowOf key (seen.getD [])).map goValue ∗ kv.ownView v sees ∗
        ⌜∀ store, sees = some store → seen = store !! (table.name, key)⌝ }} := by
  wp_start as ⟨#Htable, Hv⟩
  ihave ⟨%columns, %indexes, #Htl, #Hcolumns, #Hindexes, %Hvalid⟩ := isTable_open tl table $$ Htable
  iStructNamed Htl
  wp_auto
  wp_apply kv.wp_View_Get $$ [$Hv] as %seen ⟨Hv, %isSeen⟩
  wp_apply wp_rowOf tl table key (seen.getD []) $$ [$Htable] as %slice Hslice
  iapply HΦ $$ %seen %slice
  iframe
  ipureintro; exact isSeen

/-- `ListIn` is `List` in a view. -/
theorem wp_ListIn (v : kv.View) (sees : Option KvStore) (tl : Loc) (table : Rows.Table) (after : GoString)
    (limit : w64) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.kv.rows ∗ isTable tl table ∗
        kv.ownView v sees }}
      (App (App (App (App (Val (@! ListIn)) (Val #v)) (Val #tl)) (Val #after)) (Val #limit))
    {{ (seen : List KvRow) (rows : GoSlice), RET #rows; rows ↦* seen.map KvRow.toGo ∗ kv.ownView v sees ∗
        ⌜seen.length ≤ limit.toNat⌝ ∗
        ⌜∀ store, sees = some store → store.IsPage ⟨table.name, after, limit.toNat⟩ seen⌝ }} := by
  wp_start as ⟨#Htable, Hv⟩
  ihave ⟨%columns, %indexes, #Htl, #Hcolumns, #Hindexes, %Hvalid⟩ := isTable_open tl table $$ Htable
  iStructNamed Htl
  wp_auto
  wp_apply kv.wp_View_List $$ [$Hv] as %seen %rows Hrows
  iapply HΦ $$ %seen %rows Hrows

/-- `ListByIn` is `ListBy` in a view. -/
theorem wp_ListByIn (v : kv.View) (sees : Option KvStore) (tl : Loc) (table : Rows.Table) (column : Nat)
    (value : Rows.Value) {c : Rows.Column} (isColumn : table.columns[column]? = some c)
    (fits : value.Fits c.kind) (after : GoString) (limit : w64) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.kv.rows ∗ isTable tl table ∗
        kv.ownView v sees }}
      (App (App (App (App (App (App (Val (@! ListByIn)) (Val #v)) (Val #tl)) (Val #(W64 (column : Int))))
        (Val #(goValue value))) (Val #after)) (Val #limit))
    {{ (seen : List KvRow) (rows : GoSlice), RET #rows; rows ↦* seen.map KvRow.toGo ∗ kv.ownView v sees ∗
        ⌜seen.length ≤ limit.toNat⌝ ∗
        ⌜∀ store, sees = some store →
          store.IsPage ⟨table.indexName column value.plain, after, limit.toNat⟩ seen⌝ }} := by
  wp_start as ⟨#Htable, Hv⟩
  wp_auto
  wp_apply wp_indexOf tl table column value isColumn fits $$ [$Htable]
  wp_apply kv.wp_View_List $$ [$Hv] as %seen %rows Hrows
  iapply HΦ $$ %seen %rows Hrows

/-! ## Making tables and values -/

theorem wp_declare (t : Loc) :
    {{ (True : IProp GF) }} (App (Val (@! declare)) (Val #t)) {{ RET #(); True }} := by
  wp_start
  iapply HΦ; itrivial

/-- `NewTable` makes the table `table`, if the slices have its columns and its indexes. -/
theorem wp_NewTable (table : Rows.Table) (columns indexes : GoSlice) (valid : table.Valid) :
    {{ (columns ↦* table.columns.map goColumn ∗
        indexes ↦* table.indexes.map (fun column : Nat => W64 (column : Int)) : IProp GF) }}
      (App (App (App (Val (@! NewTable)) (Val #table.name)) (Val #columns)) (Val #indexes))
    {{ (t : Loc), RET #t; isTable t table }} := by
  wp_start as ⟨Hcolumns, Hindexes⟩
  iapply wp_fupd
  wp_auto
  irename «$r0» => Ht
  wp_apply wp_declare
  ipersist Ht
  ipersist Hcolumns
  ipersist Hindexes
  imodintro
  iapply HΦ
  unfold isTable
  iexists columns, indexes
  iframe #
  ipureintro; exact valid

theorem wp_Text (text : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! Text)) (Val #text)) {{ RET #(goValue (.text text)); True }} := by
  wp_start
  wp_auto
  rw [show goValue (.text text) = (⟨text, 0⟩ : Value) from rfl]
  iapply HΦ; itrivial

theorem wp_Number (n : w64) :
    {{ (True : IProp GF) }} (App (Val (@! Number)) (Val #n))
    {{ RET #(goValue (.number (uint.nat n))); True }} := by
  wp_start
  wp_auto
  rw [show goValue (.number (uint.nat n)) = (⟨[], n⟩ : Value) by
    show (⟨[], W64 (uint.nat n : Int)⟩ : Value) = ⟨[], n⟩
    rw [show W64 (uint.nat n : Int) = n by word]]
  iapply HΦ; itrivial

theorem wp_Bool (b : Bool) :
    {{ (True : IProp GF) }} (App (Val (@! Bool')) (Val #b))
    {{ RET #(goValue (.number (if b then 1 else 0))); True }} := by
  wp_start
  cases b with
  | false =>
    wp_auto
    rw [show goValue (.number (if false = true then 1 else 0)) = (⟨[], W64 0⟩ : Value) from rfl]
    iapply HΦ; itrivial
  | true =>
    wp_auto
    rw [show goValue (.number (if true = true then 1 else 0)) = (⟨[], W64 1⟩ : Value) from rfl]
    iapply HΦ; itrivial

end proof

end github_com.iasakura.wandler.kv.rows

end Perennial
