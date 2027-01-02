/-
Facts about the rows of `Wandler/Kv/Rows.lean`.

* A row is read as it was written (`Table.rowOf_fields`), and what is read of any bytes is a row of the table
  (`Table.rowOf_fits`).
* What a transaction reads of a table that the database holds: the row of a key (`Table.Holds.found`,
  `Table.Holds.missing`), a page of the table (`Table.Holds.page`), and a page of the rows with a value in a column that
  has an index (`Table.Holds.pageBy`).
* Which tables of the database a table has its rows in (`Table.has_name`, `Table.has_indexName`), and that the others do
  not matter (`Table.Holds.congr`).
-/
module

public import Wandler.Kv.Pages
public import Wandler.Kv.Rows

@[expose] public section

namespace Wandler.Rows

open Perennial

variable {table : Table} {store : KvStore} {rows : List Row}

/-! ## Rows as bytes -/

theorem numberOf_lt (digits : Bytes) : numberOf digits < 2 ^ 64 := by
  unfold numberOf
  cases h : (Bytes.toNat? digits).filter (· < 2 ^ 64) with
  | none => decide
  | some n => simpa using (Option.filter_eq_some_iff.1 h).2

theorem numberOf_ofNat {n : Nat} (small : n < 2 ^ 64) : numberOf (Bytes.ofNat n) = n := by
  rw [numberOf, Bytes.toNat?_ofNat, Option.filter_some, ite_eq_left (by simpa using small)]; rfl

theorem colon_not_digit (n : Nat) : colon ∉ Bytes.ofNat n := fun mem => by
  have := Bytes.ofNat_digit mem
  revert this; decide

/-- A field is cut off where it ends, whatever bytes it has and whatever follows. -/
theorem cutField_field (value : Value) (rest : Bytes) : cutField (value.field ++ rest) = (value.plain, rest) := by
  have split : value.field ++ rest = Bytes.ofNat value.plain.length ++ colon :: (value.plain ++ rest) := by
    simp [Value.field, show ascii ":" = [colon] from by decide]
  rw [cutField, split, cutByte_append (colon_not_digit _)]
  simp [Bytes.toNat?_ofNat]

theorem Value.read_plain {value : Value} {kind : Kind} (fits : value.Fits kind) :
    Value.read kind value.plain = value := by
  cases value with
  | text bytes => cases (show kind = .text from fits); rfl
  | number n =>
    obtain ⟨notText, small⟩ : kind ≠ .text ∧ n < 2 ^ 64 := fits
    cases kind with
    | text => exact absurd rfl notText
    | _ => exact congrArg Value.number (numberOf_ofNat small)

theorem Value.read_fits (kind : Kind) (bytes : Bytes) : (Value.read kind bytes).Fits kind := by
  cases kind with
  | text => rfl
  | _ => exact ⟨by decide, numberOf_lt bytes⟩

theorem valuesOf_fields {values : List Value} {kinds : List Kind} (fits : List.Forall₂ Value.Fits values kinds)
    (rest : Bytes) : valuesOf kinds ((values.map Value.field).flatten ++ rest) = values := by
  induction fits with
  | nil => rfl
  | cons fits _ ih =>
    rw [List.map_cons, List.flatten_cons, List.append_assoc, valuesOf, cutField_field, Value.read_plain fits, ih]

theorem valuesOf_length (kinds : List Kind) (text : Bytes) : (valuesOf kinds text).length = kinds.length := by
  induction kinds generalizing text with
  | nil => rfl
  | cons kind kinds ih => rw [valuesOf, List.length_cons, List.length_cons, ih]

theorem valuesOf_fits (kinds : List Kind) (text : Bytes) : List.Forall₂ Value.Fits (valuesOf kinds text) kinds := by
  induction kinds generalizing text with
  | nil => exact .nil
  | cons kind kinds ih => exact .cons (Value.read_fits kind _) (ih _)

/-- The first column of a table is of text. -/
theorem Table.Valid.kinds (valid : table.Valid) :
    table.columns.map Column.kind = .text :: table.columns.tail.map Column.kind := by
  obtain ⟨others, same⟩ := List.head?_eq_some_iff.1 valid.keyed
  rw [List.map_tail, same, List.tail_cons]

theorem Table.rowOf_key (table : Table) (key text : Bytes) : (table.rowOf key text).key = key := rfl

theorem Table.rowOf_length (valid : table.Valid) (key text : Bytes) :
    (table.rowOf key text).length = table.columns.length := by
  have := congrArg List.length valid.kinds
  rw [Table.rowOf, List.length_cons, valuesOf_length, ← List.length_cons (a := Kind.text), ← this, List.length_map]

/-- What is read of any bytes is a row of the table. -/
theorem Table.rowOf_fits (valid : table.Valid) (key text : Bytes) : table.Fits (table.rowOf key text) := by
  rw [Table.Fits, valid.kinds]
  exact .cons rfl (valuesOf_fits _ text)

/-- A row is read as it was written. -/
theorem Table.rowOf_fields (valid : table.Valid) {row : Row} (fits : table.Fits row) :
    table.rowOf row.key (fields row) = row := by
  rw [Table.Fits, valid.kinds] at fits
  cases fits with
  | @cons first _ rest _ isText fits =>
    cases first with
    | number n => exact absurd rfl isText.1
    | text key =>
      have := valuesOf_fields fits []
      rw [List.append_nil] at this
      exact congrArg (Value.text key :: ·) this

/-! ## The tables of the database that a table uses -/

/-- The first slash of a name that begins with the name of the table is after it. -/
theorem Table.Valid.takeWhile (valid : table.Valid) (rest : Bytes) :
    (table.name ++ rest).takeWhile (· ≠ slash) = table.name ++ rest.takeWhile (· ≠ slash) :=
  List.takeWhile_append_of_pos fun byte mem => by
    simpa using fun same : byte = slash => valid.named (same ▸ mem)

theorem Table.has_name (valid : table.Valid) : table.Has table.name := by
  simpa [Table.Has] using valid.takeWhile []

theorem Table.has_indexName (valid : table.Valid) (column : Nat) (plain : Bytes) :
    table.Has (table.indexName column plain) := by
  have parts : table.indexName column plain = table.name ++ slash ::
      (((table.columns[column]?).map Column.name).getD [] ++ ascii "/" ++ plain) := by
    simp [Table.indexName, show ascii "/" = [slash] from by decide]
  rw [Table.Has, parts, valid.takeWhile]
  simp

/-- Two tables with different names use different tables of the database. -/
theorem Table.Has.same {other : Table} {kvTable : Bytes} (has : table.Has kvTable) (has' : other.Has kvTable) :
    table.name = other.name := has.symm.trans has'

/-- Tables of the database that are none of the table do not matter. -/
theorem Table.Holds.congr (holds : table.Holds store rows) (valid : table.Valid) {store' : KvStore}
    (same : ∀ kvTable key : Bytes, table.Has kvTable → store' !! (kvTable, key) = store !! (kvTable, key)) :
    table.Holds store' rows := by
  refine ⟨holds.fits, fun key text => ?_, fun column indexed plain key text => ?_⟩
  · rw [same _ _ (table.has_name valid)]; exact holds.main key text
  · rw [same _ _ (table.has_indexName valid column plain)]; exact holds.index column indexed plain key text

/-- A database in which the tables of the table are empty holds no rows. -/
theorem Table.Holds.empty (valid : table.Valid)
    (empty : ∀ kvTable key : Bytes, table.Has kvTable → store !! (kvTable, key) = none) : table.Holds store [] := by
  refine ⟨fun _ mem => (nomatch mem), fun key text => ?_, fun column _ plain key text => ?_⟩
  · simp [empty _ key (table.has_name valid)]
  · simp [empty _ key (table.has_indexName valid column plain)]

/-- Only the rows matter, not their order or how often the list has them. -/
theorem Table.Holds.of_mem (holds : table.Holds store rows) {others : List Row}
    (same : ∀ row : Row, row ∈ others ↔ row ∈ rows) : table.Holds store others := by
  refine ⟨fun row mem => holds.fits row ((same row).1 mem), fun key text => ?_,
    fun column indexed plain key text => ?_⟩
  · simpa only [same] using holds.main key text
  · simpa only [same] using holds.index column indexed plain key text

/-! ## What a transaction reads -/

/-- A row of the table is in the database under its key. -/
theorem Table.Holds.has (holds : table.Holds store rows) {row : Row} (mem : row ∈ rows) :
    store !! (table.name, row.key) = some (fields row) :=
  (holds.main _ _).2 ⟨row, mem, rfl, rfl⟩

/-- A table has one row for a key. -/
theorem Table.Holds.unique (holds : table.Holds store rows) (valid : table.Valid) {row other : Row}
    (mem : row ∈ rows) (mem' : other ∈ rows) (same : row.key = other.key) : row = other := by
  have sameFields : fields row = fields other :=
    Option.some.inj ((holds.has mem).symm.trans (same ▸ holds.has mem'))
  rw [← Table.rowOf_fields valid (holds.fits row mem), ← Table.rowOf_fields valid (holds.fits other mem'), same,
    sameFields]

/-- What a transaction has read under a key is the row of the table with this key. -/
theorem Table.Holds.found (holds : table.Holds store rows) (valid : table.Valid) {key text : Bytes}
    (read : store !! (table.name, key) = some text) : table.rowOf key text ∈ rows := by
  obtain ⟨row, mem, rfl, rfl⟩ := (holds.main _ _).1 read
  rw [Table.rowOf_fields valid (holds.fits row mem)]; exact mem

/-- If there is nothing under a key, the table has no row with this key. -/
theorem Table.Holds.missing (holds : table.Holds store rows) {key : Bytes}
    (read : store !! (table.name, key) = none) : ∀ row ∈ rows, row.key ≠ key := by
  rintro row mem rfl
  exact nomatch read.symm.trans (holds.has mem)

/-- If the table `kvTable` of the database has the rows `rows` and nothing else, and `rows` has them in the order of
their keys, then a page of `kvTable` is the page of the rows. -/
theorem page_of_sorted {kvTable : Bytes} {page : Page Bytes} {found : List KvRow}
    (isPage : store.IsPage ⟨kvTable, page.after, page.limit⟩ found)
    (here : ∀ key text : Bytes, store !! (kvTable, key) = some text ↔ ∃ row ∈ rows, row.key = key ∧ fields row = text)
    (sorted : rows.Pairwise fun row later => row.key < later.key) :
    found = (page.of Row.key rows).map fun row => (row.key, fields row) := by
  refine isPage.unique ?_
  have rest : (rows.filter fun row => page.after < row.key).Pairwise fun row later => row.key < later.key :=
    sorted.sublist List.filter_sublist
  refine ⟨fun key text mem => ?_, ?_, ?_, fun key text found isAfter => ?_⟩
  · obtain ⟨row, onPage, same⟩ := List.mem_map.1 mem
    cases same
    obtain ⟨mem, isAfter⟩ := Page.mem_of onPage
    exact ⟨(here _ _).2 ⟨row, mem, rfl, rfl⟩, isAfter⟩
  · rw [List.pairwise_map]
    exact rest.sublist (List.take_sublist _ _)
  · rw [List.length_map]; exact List.length_take_le _ _
  · obtain ⟨row, mem, rfl, rfl⟩ := (here _ _).1 found
    have mem' : row ∈ rows.filter fun row => page.after < row.key :=
      List.mem_filter.2 ⟨mem, by simpa using isAfter⟩
    rw [← List.take_append_drop page.limit (rows.filter fun row => page.after < row.key)] at mem' rest
    rcases List.mem_append.1 mem' with first | later
    · exact .inl (List.mem_map.2 ⟨row, first, rfl⟩)
    · have more := List.length_pos_of_mem later
      rw [List.length_drop] at more
      refine .inr ⟨?_, fun before onPage => ?_⟩
      · rw [List.length_map, Page.of, List.length_take]; dsimp only; omega
      · obtain ⟨earlier, first, rfl⟩ := List.mem_map.1 onPage
        exact (List.pairwise_append.1 rest).2.2 earlier first row later

/-- A page of the table is the page of its rows, where `all` has them in the order of their keys. Each row of the page
is its key and its fields, which `Table.rowOf` reads as the row (`Table.rowOf_fields`). -/
theorem Table.Holds.page (holds : table.Holds store rows) {page : Page Bytes} {found : List KvRow}
    (isPage : store.IsPage ⟨table.name, page.after, page.limit⟩ found) {all : List Row}
    (isAll : ∀ row : Row, row ∈ all ↔ row ∈ rows)
    (sorted : all.Pairwise fun row later => row.key < later.key) :
    found = (page.of Row.key all).map fun row => (row.key, fields row) := by
  refine page_of_sorted isPage (fun key text => ?_) sorted
  rw [holds.main key text]
  simp only [isAll]

/-- A page of the index of a column for a value is the page of the rows that have this value in the column, where
`those` has these rows in the order of their keys. -/
theorem Table.Holds.pageBy (holds : table.Holds store rows) {column : Nat} (indexed : column ∈ table.indexes)
    {plain : Bytes} {page : Page Bytes} {found : List KvRow}
    (isPage : store.IsPage ⟨table.indexName column plain, page.after, page.limit⟩ found) {those : List Row}
    (isThose : ∀ row : Row, row ∈ those ↔ row ∈ rows ∧ row.plainAt column = plain)
    (sorted : those.Pairwise fun row later => row.key < later.key) :
    found = (page.of Row.key those).map fun row => (row.key, fields row) := by
  refine page_of_sorted isPage (fun key text => ?_) sorted
  rw [holds.index column indexed plain key text]
  simp only [isThose, and_assoc]

end Wandler.Rows
