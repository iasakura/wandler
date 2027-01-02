/-
`Put` and `Delete` of package `kv/rows` keep the table and its indexes together: the transactions that the Go code
builds (`Table.put`, `Table.delete` in `Wandler/Kv/Rows.lean`) are what `Table.Puts` and `Table.Deletes` say.

Both begin with `Table.forget`. After it the indexes have the rows with the other keys only (`Table.forget_index`), and
the table is as it was (`Table.forget_elsewhere`). Then `Put` writes the new row to the indexes and to the table, and
`Delete` removes the old one from the table.
-/
module

public import Wandler.Kv.App
public import Wandler.Kv.RowsFacts

@[expose] public section

namespace Wandler

open Perennial

namespace KvTxn

/-- What a key has after one more write. -/
theorem lookup_write (txn : KvTxn) (key : KvKey) (value : Option GoString) (store : KvStore) (key' : KvKey) :
    (txn.write key value).apply store !! key' = if key = key' then value else txn.apply store !! key' := by
  cases value
  · rw [apply_delete, GMap.lookup_delete_iff]
  · rw [apply_put, GMap.lookup_insert_eq_iff]

/-- What a key has after writes of one value to the keys that `place` gives for `columns`. -/
theorem lookup_writes (place : Nat → KvKey) (value : Option GoString) (store : KvStore) (key : KvKey)
    (columns : List Nat) (txn : KvTxn) :
    (columns.foldl (fun txn column => txn.write (place column) value) txn).apply store !! key =
      if key ∈ columns.map place then value else txn.apply store !! key := by
  induction columns generalizing txn with
  | nil => simp
  | cons column columns ih =>
    rw [List.foldl_cons, ih, lookup_write]
    grind

/-- Writes do not change what the transaction has read. -/
theorem current_writes (place : Nat → KvKey) (value : Option GoString) (store : KvStore) (columns : List Nat)
    (txn : KvTxn) :
    (columns.foldl (fun txn column => txn.write (place column) value) txn).Current store ↔ txn.Current store := by
  induction columns generalizing txn with
  | nil => rfl
  | cons column columns ih => rw [List.foldl_cons, ih, current_write]

end KvTxn

namespace Rows

variable {table : Table} {store : KvStore} {rows : List Row}

/-! ## The names of the indexes -/

/-- Where the first slash is, and so what is before and after it, follows from the whole. -/
theorem append_slash_inj {before before' after after' : Bytes} (none : slash ∉ before) (none' : slash ∉ before')
    (same : before ++ slash :: after = before' ++ slash :: after') : before = before' ∧ after = after' := by
  induction before generalizing before' with
  | nil =>
    cases before' with
    | nil => exact ⟨rfl, (List.cons.inj same).2⟩
    | cons byte' before' => exact absurd (List.mem_cons.2 (.inl (List.cons.inj same).1)) none'
  | cons byte before ih =>
    cases before' with
    | nil => exact absurd (List.mem_cons.2 (.inl (List.cons.inj same).1.symm)) none
    | cons byte' before' =>
      simp only [List.mem_cons, not_or, List.cons_append, List.cons.injEq] at none none' same
      have := ih none.2 none'.2 same.2
      exact ⟨by rw [same.1, this.1], this.2⟩

/-- The name of an index is not the name of the table. -/
theorem Table.indexName_ne (table : Table) (column : Nat) (plain : Bytes) :
    table.indexName column plain ≠ table.name := by
  intro same
  have := congrArg List.length same
  simp [Table.indexName, ascii] at this

/-- The name of an index says which column and which bytes it is for. -/
theorem Table.indexName_inj (valid : table.Valid) {column other : Nat} (indexed : column ∈ table.indexes)
    (indexed' : other ∈ table.indexes) {plain plain' : Bytes}
    (same : table.indexName column plain = table.indexName other plain') : column = other ∧ plain = plain' := by
  have here := List.getElem?_eq_getElem (valid.indexed column indexed).2
  have there := List.getElem?_eq_getElem (valid.indexed other indexed').2
  have slashes : ascii "/" = [slash] := by decide
  simp only [Table.indexName, slashes, here, there, Option.map_some, Option.getD_some, List.append_assoc,
    List.append_cancel_left_eq, List.singleton_append] at same
  have := append_slash_inj (valid.columnsNamed _ (List.getElem_mem _)) (valid.columnsNamed _ (List.getElem_mem _))
    (List.cons.inj same).2
  exact ⟨valid.distinct column indexed other indexed' (by simp [here, there, this.1]), this.2⟩

/-- A write to the indexes for a row is seen in the index of a column for the bytes that the row has there. -/
theorem Table.mem_places (valid : table.Valid) (row : Row) (key key' : Bytes) {column : Nat}
    (indexed : column ∈ table.indexes) (plain : Bytes) :
    ((table.indexName column plain, key') : KvKey) ∈
        table.indexes.map (fun column => ((table.indexName column (row.plainAt column), key) : KvKey)) ↔
      row.plainAt column = plain ∧ key = key' := by
  rw [List.mem_map]
  constructor
  · rintro ⟨other, indexed', same⟩
    obtain ⟨sameName, rfl⟩ := Prod.mk.inj same
    obtain ⟨rfl, sameBytes⟩ := Table.indexName_inj valid indexed' indexed sameName
    exact ⟨sameBytes, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨column, indexed, rfl⟩

/-- Writes to the indexes are not seen in a table of the database that is none of them. -/
theorem Table.not_mem_places {kvTable : Bytes} (other : ∀ column plain, table.indexName column plain ≠ kvTable)
    (row : Row) (key key' : Bytes) :
    ((kvTable, key') : KvKey) ∉
      table.indexes.map (fun column => ((table.indexName column (row.plainAt column), key) : KvKey)) := by
  rw [List.mem_map]
  rintro ⟨column, -, same⟩
  exact other _ _ (Prod.mk.inj same).1

/-! ## `forget` -/

/-- What holds of a database in which the transaction after `forget` finds what it read. -/
theorem Table.forget_current {key : Bytes} {seen : Option (Option GoString)} {txn : KvTxn}
    (current : (table.forget key seen txn).Current store) :
    txn.Current store ∧ (table.indexes ≠ [] → seen = some (store !! ((table.name, key) : KvKey))) := by
  unfold Table.forget at current
  split at current
  · exact ⟨current, fun hasIndex => absurd ‹_› hasIndex⟩
  · split at current
    · rw [KvTxn.current_read] at current
      exact ⟨current.1, fun _ => current.2⟩
    · rw [KvTxn.current_writes, KvTxn.current_read] at current
      exact ⟨current.1, fun _ => current.2⟩

/-- `forget` writes to the indexes only. -/
theorem Table.forget_elsewhere {kvTable : Bytes} (other : ∀ column plain, table.indexName column plain ≠ kvTable)
    (key key' : Bytes) (seen : Option (Option GoString)) (txn : KvTxn) (store : KvStore) :
    (table.forget key seen txn).apply store !! ((kvTable, key') : KvKey) = txn.apply store !! (kvTable, key') := by
  unfold Table.forget
  split
  · rfl
  · split
    · rfl
    · rw [KvTxn.lookup_writes, ite_eq_right (Table.not_mem_places other _ _ _), KvTxn.apply_read]

/-- After `forget` the indexes have the rows with the other keys, and nothing else. -/
theorem Table.forget_index (valid : table.Valid) {key : Bytes} {seen : Option (Option GoString)} {txn : KvTxn}
    (current : (table.forget key seen txn).Current store) (holds : table.Holds (txn.apply store) rows)
    (unwritten : txn.apply store !! ((table.name, key) : KvKey) = store !! (table.name, key))
    {column : Nat} (indexed : column ∈ table.indexes) (plain key' text : Bytes) :
    (table.forget key seen txn).apply store !! ((table.indexName column plain, key') : KvKey) = some text ↔
      ∃ row ∈ Rows.delete key rows, row.plainAt column = plain ∧ row.key = key' ∧ fields row = text := by
  have hasIndex : table.indexes ≠ [] := List.ne_nil_of_mem indexed
  have read := (Table.forget_current current).2 hasIndex
  rw [← unwritten] at read
  have before := holds.index column indexed plain key' text
  simp only [Rows.delete, List.mem_filter, decide_eq_true_eq]
  unfold Table.forget
  rw [ite_eq_right hasIndex]
  split
  · rename_i nothing
    have missing := holds.missing (key := key) (by simpa [read] using nothing)
    rw [KvTxn.apply_read, before]
    exact exists_congr fun row => and_congr_left fun _ => ⟨fun mem => ⟨mem, missing row mem⟩, And.left⟩
  · rename_i old something
    have found := holds.found valid (key := key) (text := old) (by simpa [read] using something)
    rw [KvTxn.lookup_writes, KvTxn.apply_read]
    simp only [Table.mem_places valid _ _ _ indexed]
    split
    · rename_i hit
      exact ⟨nofun, fun ⟨row, ⟨_, otherKey⟩, _, isKey, _⟩ => absurd (isKey.trans hit.2.symm) otherKey⟩
    · rename_i miss
      rw [before]
      refine exists_congr fun row => ⟨fun ⟨mem, same, isKey, isText⟩ => ?_, fun ⟨mem, same⟩ => ⟨mem.1, same⟩⟩
      refine ⟨⟨mem, fun isOld => miss ?_⟩, same, isKey, isText⟩
      rw [← holds.unique valid mem found isOld]
      exact ⟨same, isOld.symm.trans isKey⟩

/-! ## `Put` and `Delete` -/

/-- A table of the database that is none of the table has another name. -/
theorem Table.name_ne_of_not_has (valid : table.Valid) {kvTable : Bytes} (other : ¬ table.Has kvTable) :
    table.name ≠ kvTable :=
  fun same => other (same ▸ Table.has_name valid)

/-- A table of the database that is none of the table is none of its indexes. -/
theorem Table.indexName_ne_of_not_has (valid : table.Valid) {kvTable : Bytes} (other : ¬ table.Has kvTable)
    (column : Nat) (plain : Bytes) : table.indexName column plain ≠ kvTable :=
  fun same => other (same ▸ Table.has_indexName valid column plain)

/-- The transaction after `Put` is what `Table.Puts` says. -/
theorem Table.put_puts (valid : table.Valid) {row : Row} (fits : table.Fits row)
    (seen : Option (Option GoString)) (txn : KvTxn) : table.Puts row txn (table.put row seen txn) := by
  have forgotten {store : KvStore} (current : (table.put row seen txn).Current store) :
      (table.forget row.key seen txn).Current store := by
    rwa [Table.put, KvTxn.current_write, KvTxn.current_writes] at current
  refine ⟨fun store current => (Table.forget_current (forgotten current)).1, ?_, ?_⟩
  · intro store rows current holds unwritten
    refine ⟨?_, ?_, ?_⟩
    · intro other mem
      rcases List.mem_cons.1 mem with rfl | mem
      · exact fits
      · exact holds.fits other (List.mem_filter.1 mem).1
    · intro key text
      have before := holds.main key text
      rw [Table.put, KvTxn.lookup_write, KvTxn.lookup_writes,
        ite_eq_right (Table.not_mem_places (table.indexName_ne · ·) _ _ _),
        Table.forget_elsewhere (table.indexName_ne · ·)]
      simp only [Rows.put, List.mem_cons, List.mem_filter, decide_eq_true_eq, Prod.mk.injEq, true_and]
      grind
    · intro column indexed plain key text
      have before := Table.forget_index valid (forgotten current) holds unwritten indexed plain key text
      rw [Table.put, KvTxn.lookup_write, ite_eq_right fun same => table.indexName_ne _ _ (Prod.mk.inj same).1.symm,
        KvTxn.lookup_writes]
      simp only [Table.mem_places valid _ _ _ indexed]
      simp only [Rows.put, Rows.delete, List.mem_cons, List.mem_filter, decide_eq_true_eq] at before ⊢
      grind
  · intro store kvTable key other
    rw [Table.put, KvTxn.lookup_write,
      ite_eq_right fun same => Table.name_ne_of_not_has valid other (Prod.mk.inj same).1, KvTxn.lookup_writes,
      ite_eq_right (Table.not_mem_places (Table.indexName_ne_of_not_has valid other) _ _ _),
      Table.forget_elsewhere (Table.indexName_ne_of_not_has valid other)]

/-- The transaction after `Delete` is what `Table.Deletes` says. -/
theorem Table.delete_deletes (valid : table.Valid) (key : Bytes) (seen : Option (Option GoString)) (txn : KvTxn) :
    table.Deletes key txn (table.delete key seen txn) := by
  refine ⟨fun store current => (Table.forget_current current).1, ?_, ?_⟩
  · intro store rows current holds unwritten
    refine ⟨fun row mem => holds.fits row (List.mem_filter.1 mem).1, ?_, ?_⟩
    · intro key' text
      have before := holds.main key' text
      rw [Table.delete, KvTxn.lookup_write, Table.forget_elsewhere (table.indexName_ne · ·)]
      simp only [Rows.delete, List.mem_filter, decide_eq_true_eq, Prod.mk.injEq, true_and]
      grind
    · intro column indexed plain key' text
      rw [Table.delete, KvTxn.lookup_write, ite_eq_right fun same => table.indexName_ne _ _ (Prod.mk.inj same).1.symm]
      exact Table.forget_index valid current holds unwritten indexed plain key' text
  · intro store kvTable key' other
    rw [Table.delete, KvTxn.lookup_write,
      ite_eq_right fun same => Table.name_ne_of_not_has valid other (Prod.mk.inj same).1,
      Table.forget_elsewhere (Table.indexName_ne_of_not_has valid other)]

end Rows

end Wandler
