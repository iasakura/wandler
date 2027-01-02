/-
What an application with tables of package `kv/rows` needs beside `Wandler/Kv/RowsFacts.lean`, and that is not about
one application. `examples/booktable` was written first, and these are the parts of its proofs that another one would
write again.

* What a row has in a column, as the Go code reads it with `row[i].Text` and `row[i].Number` (`textAt`, `numberAt`),
  and rows with one value changed (`fits_set`).
* Keys of two parts, `PARENT/CHILD`, for a table that has the rows of all parents (`pairKey`): the key says which
  parent and which child it is of, and the keys of one parent are in the order of the children.
* A page of an index as a page of the model (`Table.Holds.pageBy_items`): the model has a list of items in the order
  of a number, and the rows of the index are made of them.
-/
module

public import Wandler.Kv.NumberKeys
public import Wandler.Kv.RowsFacts

@[expose] public section

namespace Wandler

theorem IsName.no_slash {name : Bytes} (isName : IsName name) : Rows.slash ∉ name := fun mem => by
  have no : ¬ (Byte.isAlpha Rows.slash ∨ Byte.isDigit Rows.slash ∨ Rows.slash ∈ ascii "-_") := by decide
  exact no (isName.2.2 _ mem)

namespace Rows

open Perennial

/-! ## What a row has in a column -/

/-- The text that a row has in a column. It is empty if the row has a number there, or no such column. -/
def textAt (row : Row) (column : Nat) : Bytes :=
  match row[column]? with
  | some (.text bytes) => bytes
  | _ => []

/-- The number that a row has in a column. It is 0 if the row has a text there, or no such column. -/
def numberAt (row : Row) (column : Nat) : Nat :=
  match row[column]? with
  | some (.number n) => n
  | _ => 0

/-- A number of a row of a table is below `2 ^ 64`. -/
theorem numberAt_lt {table : Table} {row : Row} (fits : table.Fits row) (column : Nat) :
    numberAt row column < 2 ^ 64 := by
  unfold Table.Fits at fits
  generalize table.columns.map Column.kind = kinds at fits
  induction fits generalizing column with
  | nil => exact Nat.two_pow_pos 64
  | @cons value kind rest kinds first _ ih =>
    cases column with
    | zero =>
      cases value with
      | text bytes => exact Nat.two_pow_pos 64
      | number n => exact first.2
    | succ column => exact ih column

/-- A row of a table with another value in one column is a row of the table, if the value is of the kind of the
column. -/
theorem fits_set {table : Table} {row : Row} (fits : table.Fits row) {column : Nat} {value : Value}
    {kind : Kind} (isKind : (table.columns.map Column.kind)[column]? = some kind)
    (valueFits : value.Fits kind) : table.Fits (row.set column value) := by
  unfold Table.Fits at fits ⊢
  generalize table.columns.map Column.kind = kinds at fits isKind
  induction fits generalizing column with
  | nil => cases isKind
  | cons first rest ih =>
    cases column with
    | zero => cases isKind; exact .cons valueFits rest
    | succ column => exact .cons first (ih isKind)

/-! ## Keys of two parts -/

/-- The key of the child of a parent, in a table that has the children of all parents: `PARENT/CHILD`. -/
def pairKey (parent child : Bytes) : Bytes := parent ++ ascii "/" ++ child

/-- Two texts with a slash between them are the same two texts as two others with a slash between them, if the first
two have no slash. -/
theorem eq_of_slash {first second first' second' : Bytes} (none : slash ∉ first) (none' : slash ∉ second)
    (same : first ++ ascii "/" ++ second = first' ++ ascii "/" ++ second') : first = first' ∧ second = second' := by
  have parts (a b : Bytes) : a ++ ascii "/" ++ b = a ++ slash :: b := by
    rw [List.append_assoc]; rfl
  rw [parts, parts] at same
  induction first generalizing first' with
  | nil =>
    cases first' with
    | nil => exact ⟨rfl, (List.cons.inj same).2⟩
    | cons byte rest =>
      have tail := (List.cons.inj same).2
      exact absurd (by rw [tail]; simp) none'
  | cons byte rest ih =>
    cases first' with
    | nil => exact absurd (by rw [(List.cons.inj same).1]; simp) none
    | cons byte' rest' =>
      obtain ⟨sameByte, sameRest⟩ := List.cons.inj same
      obtain ⟨isRest, isSecond⟩ := ih (fun mem => none (List.mem_cons_of_mem _ mem)) sameRest
      exact ⟨by rw [sameByte, isRest], isSecond⟩

/-- A key of two parts is of one parent and one child, if neither has a slash. -/
theorem pairKey_injective {parent child parent' child' : Bytes} (none : slash ∉ parent) (none' : slash ∉ child)
    (same : pairKey parent child = pairKey parent' child') : parent = parent' ∧ child = child' :=
  eq_of_slash none none' same

/-- The keys of one parent are in the order of the children. -/
theorem pairKey_lt (parent : Bytes) {child child' : Bytes} :
    pairKey parent child < pairKey parent child' ↔ child < child' := by
  unfold pairKey
  rw [List.append_assoc, List.append_assoc, List.append_left_lt_iff, List.append_left_lt_iff]

/-- The key of a number has no slash. -/
theorem numberKey_no_slash (number : Nat) : slash ∉ numberKey number := fun mem => by
  have := Bytes.ofNat_digit mem
  revert this; decide

/-! ## A page of an index as a page of the model -/

variable {table : Table} {store : KvStore} {rows : List Row}

/-- The model has the items `items`, in the order of their numbers, and the rows with `plain` in a column that has an
index are the rows `row item` of these items. The key of such a row is `key` of the number of its item, and for numbers
up to `most` the order of the keys is that of the numbers. Then the page of the index that begins after the key of the
number `page.after` has the rows of the page of the items. -/
theorem Table.Holds.pageBy_items (holds : table.Holds store rows) {column : Nat} (indexed : column ∈ table.indexes)
    {plain : Bytes} {Item : Type} {items : List Item} {row : Item → Row} {number : Item → Nat} {key : Nat → Bytes}
    {most : Nat} {page : Page Nat} {found : List KvRow}
    (isPage : store.IsPage ⟨table.indexName column plain, key page.after, page.limit⟩ found)
    (isThose : ∀ other : Row, other ∈ items.map row ↔ other ∈ rows ∧ other.plainAt column = plain)
    (isKey : ∀ item ∈ items, (row item).key = key (number item))
    (keys : ∀ {n m : Nat}, n ≤ most → m ≤ most → (key n < key m ↔ n < m))
    (sorted : items.Pairwise fun item later => number item < number later)
    (few : ∀ item ∈ items, number item ≤ most) (begins : page.after ≤ most) :
    found = (page.of number items).map fun item => ((row item).key, fields (row item)) := by
  rw [holds.pageBy indexed (page := ⟨key page.after, page.limit⟩) isPage isThose ?_]
  · unfold Page.of
    rw [List.filter_map, ← List.map_take, List.map_map]
    congr 2
    exact List.filter_congr fun item mem => decide_eq_decide.2 (by
      show key page.after < (row item).key ↔ _
      rw [isKey item mem]; exact keys begins (few item mem))
  · rw [List.pairwise_map]
    exact sorted.imp_of_mem fun {item later} mem mem' less => by
      rw [isKey item mem, isKey later mem']; exact (keys (few item mem) (few later mem')).2 less

end Rows

end Wandler
