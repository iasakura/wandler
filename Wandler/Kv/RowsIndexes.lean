/-
A table with more indexes, for a service in which a new version of the program adds an index while the old version
still runs.

`table.withIndexes few` is `table` with the indexes `few` only. The old version is proved for a database that holds it
(`Table.Holds`), and it writes no index but those of `few`. The new version declares `table`, so its `Put` and `Delete`
also write the new indexes. `Table.put_puts_fewer` and `Table.delete_deletes_fewer` say that these keep `Holds` of the
table with the indexes `few`. So the new version can be proved for the `Stores` of the old one, as long as it does not
read the new indexes, and the two may run together (`docs/rows.md`).

That the database holds the new indexes too, once every row has been put again by the new version, is not proved
here.
-/
module

public import Wandler.Kv.RowsWrites

@[expose] public section

namespace Wandler.Rows

open Perennial

variable {table : Table} {store : KvStore} {rows : List Row}

/-- The table with these indexes only. -/
def Table.withIndexes (table : Table) (indexes : List Nat) : Table := { table with indexes := indexes }

/-- A table with fewer indexes is one that package `kv/rows` can use. -/
theorem Table.Valid.fewer (valid : table.Valid) {few : List Nat} (sub : ∀ column ∈ few, column ∈ table.indexes) :
    (table.withIndexes few).Valid where
  keyed := valid.keyed
  indexed column mem := valid.indexed column (sub column mem)
  named := valid.named
  columnsNamed := valid.columnsNamed
  distinct column mem other mem' := valid.distinct column (sub column mem) other (sub other mem')

/-- A database that holds a table and its indexes holds the table with fewer indexes. -/
theorem Table.Holds.fewer (holds : table.Holds store rows) {few : List Nat}
    (sub : ∀ column ∈ few, column ∈ table.indexes) : (table.withIndexes few).Holds store rows where
  fits := holds.fits
  main := holds.main
  index column mem := holds.index column (sub column mem)

/-- After `forget` of the table with all its indexes, the indexes `few` have the rows with the other keys, and nothing
else. -/
theorem Table.forget_index_fewer (valid : table.Valid) {few : List Nat}
    (sub : ∀ column ∈ few, column ∈ table.indexes) {key : Bytes} {seen : Option (Option GoString)} {txn : KvTxn}
    (current : (table.forget key seen txn).Current store)
    (holds : (table.withIndexes few).Holds (txn.apply store) rows)
    (unwritten : txn.apply store !! ((table.name, key) : KvKey) = store !! (table.name, key))
    {column : Nat} (indexed : column ∈ few) (plain key' text : Bytes) :
    (table.forget key seen txn).apply store !! ((table.indexName column plain, key') : KvKey) = some text ↔
      ∃ row ∈ Rows.delete key rows, row.plainAt column = plain ∧ row.key = key' ∧ fields row = text := by
  have hasIndex : table.indexes ≠ [] := List.ne_nil_of_mem (sub column indexed)
  have read := (Table.forget_current current).2 hasIndex
  rw [← unwritten] at read
  have before : txn.apply store !! ((table.indexName column plain, key') : KvKey) = some text ↔
      ∃ row ∈ rows, row.plainAt column = plain ∧ row.key = key' ∧ fields row = text :=
    holds.index column indexed plain key' text
  have missingOf (nothing : txn.apply store !! ((table.name, key) : KvKey) = none) :
      ∀ row ∈ rows, row.key ≠ key := holds.missing nothing
  have foundOf {old : Bytes} (something : txn.apply store !! ((table.name, key) : KvKey) = some old) :
      table.rowOf key old ∈ rows := holds.found (valid.fewer sub) something
  simp only [Rows.delete, List.mem_filter, decide_eq_true_eq]
  unfold Table.forget
  rw [ite_eq_right hasIndex]
  split
  · rename_i nothing
    have missing := missingOf (by simpa [read] using nothing)
    rw [KvTxn.apply_read]
    exact before.trans (exists_congr fun row => and_congr_left fun _ => ⟨fun mem => ⟨mem, missing row mem⟩, And.left⟩)
  · rename_i old something
    have found := foundOf (old := old) (by simpa [read] using something)
    rw [KvTxn.lookup_writes, KvTxn.apply_read]
    simp only [Table.mem_places valid _ _ _ (sub column indexed)]
    split
    · rename_i hit
      exact ⟨nofun, fun ⟨row, ⟨_, otherKey⟩, _, isKey, _⟩ => absurd (isKey.trans hit.2.symm) otherKey⟩
    · rename_i miss
      refine before.trans (exists_congr fun row => ⟨fun ⟨mem, same, isKey, isText⟩ => ?_,
        fun ⟨mem, same⟩ => ⟨mem.1, same⟩⟩)
      refine ⟨⟨mem, fun isOld => miss ?_⟩, same, isKey, isText⟩
      rw [← holds.unique (valid.fewer sub) mem found isOld]
      exact ⟨same, isOld.symm.trans isKey⟩

/-- `Put` of a table keeps the table with fewer indexes: the transaction after it is one that `Table.Puts` of that
table is true of. -/
theorem Table.put_puts_fewer (valid : table.Valid) {few : List Nat}
    (sub : ∀ column ∈ few, column ∈ table.indexes) {row : Row} (fits : table.Fits row)
    (seen : Option (Option GoString)) (txn : KvTxn) :
    (table.withIndexes few).Puts row txn (table.put row seen txn) := by
  have forgotten {store : KvStore} (current : (table.put row seen txn).Current store) :
      (table.forget row.key seen txn).Current store := by
    rwa [Table.put, KvTxn.current_write, KvTxn.current_writes] at current
  refine ⟨fun store current => (Table.forget_current (forgotten current)).1, ?_,
    (Table.put_puts valid fits seen txn).others⟩
  intro store rows current holds unwritten
  refine ⟨?_, ?_, ?_⟩
  · intro other mem
    rcases List.mem_cons.1 mem with rfl | mem
    · exact fits
    · exact holds.fits other (List.mem_filter.1 mem).1
  · intro key text
    have before : txn.apply store !! ((table.name, key) : KvKey) = some text ↔
        ∃ other ∈ rows, other.key = key ∧ fields other = text := holds.main key text
    show (table.put row seen txn).apply store !! ((table.name, key) : KvKey) = some text ↔ _
    rw [Table.put, KvTxn.lookup_write, KvTxn.lookup_writes,
      ite_eq_right (Table.not_mem_places (table.indexName_ne · ·) _ _ _),
      Table.forget_elsewhere (table.indexName_ne · ·)]
    simp only [Rows.put, List.mem_cons, List.mem_filter, decide_eq_true_eq, Prod.mk.injEq, true_and]
    grind
  · intro column indexed plain key text
    have before := Table.forget_index_fewer valid sub (forgotten current) holds unwritten indexed plain key text
    show (table.put row seen txn).apply store !! ((table.indexName column plain, key) : KvKey) = some text ↔ _
    rw [Table.put, KvTxn.lookup_write, ite_eq_right fun same => table.indexName_ne _ _ (Prod.mk.inj same).1.symm,
      KvTxn.lookup_writes]
    simp only [Table.mem_places valid _ _ _ (sub column indexed)]
    simp only [Rows.put, Rows.delete, List.mem_cons, List.mem_filter, decide_eq_true_eq] at before ⊢
    grind

/-- `Delete` of a table keeps the table with fewer indexes. -/
theorem Table.delete_deletes_fewer (valid : table.Valid) {few : List Nat}
    (sub : ∀ column ∈ few, column ∈ table.indexes) (key : Bytes) (seen : Option (Option GoString)) (txn : KvTxn) :
    (table.withIndexes few).Deletes key txn (table.delete key seen txn) := by
  refine ⟨fun store current => (Table.forget_current current).1, ?_,
    (Table.delete_deletes valid key seen txn).others⟩
  intro store rows current holds unwritten
  refine ⟨fun row mem => holds.fits row (List.mem_filter.1 mem).1, ?_, ?_⟩
  · intro key' text
    have before : txn.apply store !! ((table.name, key') : KvKey) = some text ↔
        ∃ other ∈ rows, other.key = key' ∧ fields other = text := holds.main key' text
    show (table.delete key seen txn).apply store !! ((table.name, key') : KvKey) = some text ↔ _
    rw [Table.delete, KvTxn.lookup_write, Table.forget_elsewhere (table.indexName_ne · ·)]
    simp only [Rows.delete, List.mem_filter, decide_eq_true_eq, Prod.mk.injEq, true_and]
    grind
  · intro column indexed plain key' text
    show (table.delete key seen txn).apply store !! ((table.indexName column plain, key') : KvKey) = some text ↔ _
    rw [Table.delete, KvTxn.lookup_write, ite_eq_right fun same => table.indexName_ne _ _ (Prod.mk.inj same).1.symm]
    exact Table.forget_index_fewer valid sub current holds unwritten indexed plain key' text

end Wandler.Rows
