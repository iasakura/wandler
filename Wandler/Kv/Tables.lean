/-
The tables of an application: for a proof that its database says the same as the state of its model.

An application with a database has a type `Table` of its tables, and two functions: `name table` is the name of a
table in the database, and `rows state table` are the rows that the table has in a state of the model, as a list in any
order. `store.Holds name (rows state)` says that the database `store` has these rows, and no others in these tables. It
may have tables that are none of the application.

That a transaction keeps this is shown table by table. The goal is then, for a key of one table, that the database after
the writes has a value for it if and only if the new state has such a row. `KvStore.lookup_put` and
`KvStore.lookup_remove` leave of the writes those to this table, and `KvStore.added`, `KvStore.changed` and
`KvStore.removed` are for a table with one of them. What a transaction reads is in `KvStore.Holds.none`,
`KvStore.Holds.isSome`, `KvStore.Holds.page` and `KvStore.Holds.whole`.
-/
module

public import Wandler.Http.Input
public import Wandler.Kv.NumberKeys
public import Wandler.Kv.SortedPages

@[expose] public section

namespace Wandler.KvStore

open Perennial

variable {Table : Type} {store : KvStore} {name : Table → GoString} {rows : Table → List KvRow}

/-- The tables of `store` with the names that `name` gives have the rows `rows`, and no others. -/
def Holds (store : KvStore) (name : Table → GoString) (rows : Table → List KvRow) : Prop :=
  ∀ (table : Table) (key value : GoString),
    store !! (name table, key) = some value ↔ (key, value) ∈ rows table

/-! ## What a transaction reads -/

theorem Holds.none (holds : store.Holds name rows) {table : Table} {key : GoString} :
    store !! (name table, key) = none ↔ ∀ value, (key, value) ∉ rows table := by
  simp only [← holds table key, ← Option.eq_none_iff_forall_ne_some]

theorem Holds.isSome (holds : store.Holds name rows) {table : Table} {key : GoString} :
    (store !! (name table, key)).isSome ↔ ∃ value, (key, value) ∈ rows table := by
  simp only [← holds table key, Option.isSome_iff_exists]

/-- The page of a table that has a row for each of `items`, whose keys are numbers, is the page of the items. -/
theorem Holds.page {Item : Type} (holds : store.Holds name rows) {table : Table} {items : List Item}
    {number : Item → Nat} {row : Item → GoString} {page : Page Nat} {found : List KvRow}
    (isPage : store.IsPage ⟨name table, numberKey page.after, page.limit⟩ found)
    (isTable : rows table = items.map fun item => (numberKey (number item), row item))
    (sorted : items.Pairwise fun item later => number item < number later)
    (few : ∀ item ∈ items, number item ≤ 10 ^ 16) (begins : page.after ≤ 10 ^ 16) :
    found = (page.of number items).map fun item => (numberKey (number item), row item) :=
  isPage.of_sorted numberKey_lt sorted few begins fun key value => by
    rw [holds, isTable, List.mem_map]
    exact ⟨fun ⟨item, mem, same⟩ => by cases same; exact ⟨item, mem, rfl, rfl⟩,
      fun ⟨item, mem, isKey, isValue⟩ => ⟨item, mem, by rw [isKey, isValue]⟩⟩

/-- A page from the beginning of a table that is not full has all rows of the table. -/
theorem Holds.whole (holds : store.Holds name rows) {table : Table} {limit : Nat} {found : List KvRow}
    (isPage : store.IsPage ⟨name table, [], limit⟩ found) (short : found.length < limit)
    (nodup : (rows table).Nodup) (named : ∀ row ∈ rows table, row.1 ≠ []) : found.Perm (rows table) := by
  refine (List.perm_ext_iff_of_nodup isPage.nodup nodup).2 fun (key, value) => ?_
  rw [isPage.mem_iff short, holds]
  refine ⟨And.left, fun mem => ⟨mem, ?_⟩⟩
  have := named _ mem
  cases key with
  | nil => exact absurd rfl this
  | cons _ _ => exact List.Lex.nil

/-! ## What a transaction writes -/

/-- A put is seen in its own table only. -/
theorem lookup_put (names : ∀ {table table' : Table}, name table = name table' → table = table')
    (table table' : Table) (key key' value : GoString) :
    (<[(name table, key) := value]> store) !! (name table', key') =
      open Classical in if table = table' ∧ key = key' then some value else store !! (name table', key') := by
  rw [GMap.lookup_insert_eq_iff]
  have same : ((name table, key) = (name table', key')) ↔ table = table' ∧ key = key' := by
    rw [Prod.mk.injEq]; exact and_congr_left fun _ => ⟨names, congrArg name⟩
  by_cases h : table = table' ∧ key = key'
  · rw [ite_eq_left (same.2 h), ite_eq_left h]
  · rw [ite_eq_right fun equal => h (same.1 equal), ite_eq_right h]

/-- A delete is seen in its own table only. -/
theorem lookup_remove (names : ∀ {table table' : Table}, name table = name table' → table = table')
    (table table' : Table) (key key' : GoString) :
    (store.delete (name table, key)) !! (name table', key') =
      open Classical in if table = table' ∧ key = key' then none else store !! (name table', key') := by
  rw [GMap.lookup_delete_iff]
  have same : ((name table, key) = (name table', key')) ↔ table = table' ∧ key = key' := by
    rw [Prod.mk.injEq]; exact and_congr_left fun _ => ⟨names, congrArg name⟩
  by_cases h : table = table' ∧ key = key'
  · rw [ite_eq_left (same.2 h), ite_eq_left h]
  · rw [ite_eq_right fun equal => h (same.1 equal), ite_eq_right h]

section one
variable {here Before After : Prop} [Decidable here] {old : Option GoString} {value written : GoString}

/-- A table into which one row was written. `here` says that it has the key in question, `Before` that the table had
the row with this key and `value`, and `After` that it has it now. -/
theorem changed (was : old = some value ↔ Before) (isAfter : After ↔ if here then value = written else Before) :
    (if here then some written else old) = some value ↔ After := by
  rw [isAfter]; split
  · rw [Option.some.injEq]; exact eq_comm
  · exact was

/-- The same, for a row with a new key. -/
theorem added (was : old = some value ↔ Before) (isNew : here → ¬ Before)
    (isAfter : After ↔ Before ∨ here ∧ value = written) :
    (if here then some written else old) = some value ↔ After := by
  refine changed was (isAfter.trans ?_)
  split
  · rename_i isHere; simp [isHere, isNew isHere]
  · rename_i other; simp [other]

/-- A table from which one row was deleted. -/
theorem removed (was : old = some value ↔ Before) (isAfter : After ↔ Before ∧ ¬ here) :
    (if here then none else old) = some value ↔ After := by
  rw [isAfter]; split
  · rename_i isHere; simp [isHere]
  · rename_i other; simp [other, was]

end one

end Wandler.KvStore
