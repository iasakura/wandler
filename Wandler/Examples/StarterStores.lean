/-
How a database holds the state of the application of `Wandler/Examples/Starter.lean`: its table has a row for each item,
with the name as the key. Nothing here is about Go.
-/
module

public import Wandler.Examples.Starter
public import Wandler.Kv.Tables

@[expose] public section

namespace Wandler.Starter

open Perennial

/-- The tables. -/
inductive Table where
  | items

def Table.name : Table → Bytes
  | .items => ascii "items"

theorem Table.name_injective {table table' : Table} (_ : table.name = table'.name) : table = table' := by
  cases table; cases table'; rfl

/-- The rows of each table. -/
def rows (items : Items) : Table → List KvRow
  | .items => items.map fun item => (item.name, item.value)

/-- The database `store` holds the items. -/
def Stores (store : KvStore) (items : Items) : Prop := store.Holds Table.name (rows items)

/-- The database is as the first process may find it: the tables are empty. -/
def Opens (store : KvStore) : Prop := ∀ (table : Table) (key : Bytes), store !! (table.name, key) = none

theorem Opens.stores {store : KvStore} (opens : Opens store) : Stores store [] := by
  intro table key value
  rw [opens]; cases table; simp [rows]

theorem mem_rows {items : Items} {name value : Bytes} :
    (name, value) ∈ rows items .items ↔ ⟨name, value⟩ ∈ items := by
  simp only [rows, List.mem_map, Prod.mk.injEq]
  exact ⟨fun ⟨item, mem, isName, isValue⟩ => by cases item; cases isName; cases isValue; exact mem,
    fun mem => ⟨_, mem, rfl, rfl⟩⟩

/-- What a `GET` reads. -/
theorem Stores.lookup {store : KvStore} {items : Items} (stores : Stores store items) {name value : Bytes} :
    store !! (ascii "items", name) = some value ↔ ⟨name, value⟩ ∈ items :=
  (stores .items name value).trans mem_rows

/-- What a `PUT` writes. -/
theorem Stores.put {store : KvStore} {items : Items} (stores : Stores store items) (item : Item) :
    Stores (<[(ascii "items", item.name) := item.value]> store) (items.put item) := by
  classical
  intro table key value
  rw [show ascii "items" = Table.name .items from rfl, KvStore.lookup_put Table.name_injective]
  cases table with
  | items =>
    refine KvStore.changed (stores .items key value) ?_
    rw [mem_rows, mem_rows]
    obtain ⟨name, new⟩ := item
    by_cases same : name = key
    · subst same; simp [Items.put]
    · simp [Items.put, same, Ne.symm same]

end Wandler.Starter
