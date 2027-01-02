/-
`Insert` and `Remove` of package `kv/rows`: writes for a transaction that knows what the table has under the key.

`Put` and `Delete` read the row that is there, if the table has an index, to take it out of the indexes. A
transaction that has read the table already knows: that there is no row with the key, or which row there is. `Insert`
writes a row where there is none, and `Remove` takes a given row out, and neither reads. That there is no row, or
that the row is the one given, is for the application to show: it is a hypothesis of `Table.Inserts.holds` and of
`Table.Removes.holds`. So a wrong use is not an error of the program that a test has to find: its proof does not go
through.

The definitions are to be read. `Table.insert` and `Table.remove` are the transactions that the Go code builds.
-/
module

public import Wandler.Kv.RowsWrites

@[expose] public section

namespace Wandler.Rows

open Perennial

variable {table : Table}

/-- What a transaction is after an `Insert` of `row`, when it was `txn` before. It has read nothing more. If the table
had `rows` before the writes of the `Insert`, and among them no row with the key of `row`, it has `row` and `rows`
after them. The other tables of the database are as they were. -/
structure Table.Inserts (table : Table) (row : Row) (txn after : KvTxn) : Prop where
  current : ∀ store : KvStore, after.Current store ↔ txn.Current store
  holds : ∀ (store : KvStore) (rows : List Row), table.Holds (txn.apply store) rows →
    (∀ other ∈ rows, other.key ≠ row.key) → table.Holds (after.apply store) (row :: rows)
  others : ∀ (store : KvStore) (kvTable key : Bytes), ¬ table.Has kvTable →
    (after.apply store) !! (kvTable, key) = (txn.apply store) !! (kvTable, key)

/-- What a transaction is after a `Remove` of the row `old`, when it was `txn` before. It has read nothing more. If
the table had `rows` before the writes of the `Remove`, and `old` among them, it has the rows with another key after
them. The other tables of the database are as they were. -/
structure Table.Removes (table : Table) (old : Row) (txn after : KvTxn) : Prop where
  current : ∀ store : KvStore, after.Current store ↔ txn.Current store
  holds : ∀ (store : KvStore) (rows : List Row), table.Holds (txn.apply store) rows → old ∈ rows →
    table.Holds (after.apply store) (Rows.delete old.key rows)
  others : ∀ (store : KvStore) (kvTable key : Bytes), ¬ table.Has kvTable →
    (after.apply store) !! (kvTable, key) = (txn.apply store) !! (kvTable, key)

/-- After `Insert`: the row is written to the index of each column that has one, and to the table. -/
def Table.insert (table : Table) (row : Row) (txn : KvTxn) : KvTxn :=
  (table.indexes.foldl
      (fun txn column => txn.write (table.indexName column (row.plainAt column), row.key) (some (fields row)))
      txn).write
    (table.name, row.key) (some (fields row))

/-- After `Remove`: the row is removed from the index of each column that has one, and from the table. -/
def Table.remove (table : Table) (old : Row) (txn : KvTxn) : KvTxn :=
  (table.indexes.foldl (fun txn column => txn.write (table.indexName column (old.plainAt column), old.key) none)
      txn).write
    (table.name, old.key) none

/-- The transaction after `Insert` is what `Table.Inserts` says. -/
theorem Table.insert_inserts (valid : table.Valid) {row : Row} (fits : table.Fits row) (txn : KvTxn) :
    table.Inserts row txn (table.insert row txn) := by
  refine ⟨fun store => by rw [Table.insert, KvTxn.current_write, KvTxn.current_writes], ?_, ?_⟩
  · intro store rows holds fresh
    refine ⟨?_, ?_, ?_⟩
    · intro other mem
      rcases List.mem_cons.1 mem with rfl | mem
      · exact fits
      · exact holds.fits other mem
    · intro key text
      have before := holds.main key text
      rw [Table.insert, KvTxn.lookup_write, KvTxn.lookup_writes,
        ite_eq_right (Table.not_mem_places (table.indexName_ne · ·) _ _ _)]
      simp only [List.mem_cons, Prod.mk.injEq, true_and]
      grind
    · intro column indexed plain key text
      have before := holds.index column indexed plain key text
      rw [Table.insert, KvTxn.lookup_write, ite_eq_right fun same => table.indexName_ne _ _ (Prod.mk.inj same).1.symm,
        KvTxn.lookup_writes]
      simp only [Table.mem_places valid _ _ _ indexed, List.mem_cons]
      grind
  · intro store kvTable key other
    rw [Table.insert, KvTxn.lookup_write,
      ite_eq_right fun same => Table.name_ne_of_not_has valid other (Prod.mk.inj same).1, KvTxn.lookup_writes,
      ite_eq_right (Table.not_mem_places (Table.indexName_ne_of_not_has valid other) _ _ _)]

/-- The transaction after `Remove` is what `Table.Removes` says. -/
theorem Table.remove_removes (valid : table.Valid) (old : Row) (txn : KvTxn) :
    table.Removes old txn (table.remove old txn) := by
  refine ⟨fun store => by rw [Table.remove, KvTxn.current_write, KvTxn.current_writes], ?_, ?_⟩
  · intro store rows holds isRow
    have one : ∀ row ∈ rows, row.key = old.key → row = old := fun row mem same =>
      holds.unique valid mem isRow same
    refine ⟨fun row mem => holds.fits row (List.mem_filter.1 mem).1, ?_, ?_⟩
    · intro key text
      have before := holds.main key text
      rw [Table.remove, KvTxn.lookup_write, KvTxn.lookup_writes,
        ite_eq_right (Table.not_mem_places (table.indexName_ne · ·) _ _ _)]
      simp only [Rows.delete, List.mem_filter, decide_eq_true_eq, Prod.mk.injEq, true_and]
      grind
    · intro column indexed plain key text
      have before := holds.index column indexed plain key text
      rw [Table.remove, KvTxn.lookup_write, ite_eq_right fun same => table.indexName_ne _ _ (Prod.mk.inj same).1.symm,
        KvTxn.lookup_writes]
      simp only [Table.mem_places valid _ _ _ indexed, Rows.delete, List.mem_filter, decide_eq_true_eq]
      grind
  · intro store kvTable key other
    rw [Table.remove, KvTxn.lookup_write,
      ite_eq_right fun same => Table.name_ne_of_not_has valid other (Prod.mk.inj same).1, KvTxn.lookup_writes,
      ite_eq_right (Table.not_mem_places (Table.indexName_ne_of_not_has valid other) _ _ _)]

end Wandler.Rows
