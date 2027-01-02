/-
How a database holds the state of the application of `Wandler/Examples/Relay.lean`: its table has a row for each item,
with the name as the key. Nothing here is about Go.
-/
module

public import Wandler.Examples.Relay
public import Wandler.Kv.Tables

@[expose] public section

namespace Wandler.Relay

open Perennial

/-- The tables. -/
inductive Table where
  | items
  | delivered

def Table.name : Table → Bytes
  | .items => ascii "items"
  | .delivered => ascii "delivered"

theorem Table.name_injective {table table' : Table} (same : table.name = table'.name) : table = table' := by
  cases table <;> cases table' <;> first | rfl | exact absurd same (by decide)

/-- The rows of each table. -/
def rows (state : State) : Table → List KvRow
  | .items => state.items.map fun item => (item.name, item.value)
  | .delivered => state.delivered.map fun name => (name, [])

/-- The database `store` holds the state. -/
def Stores (store : KvStore) (state : State) : Prop := store.Holds Table.name (rows state)

/-- The database is as the first process may find it: the tables are empty. -/
def Opens (store : KvStore) : Prop := ∀ (table : Table) (key : Bytes), store !! (table.name, key) = none

theorem Opens.stores {store : KvStore} (opens : Opens store) : Stores store ⟨[], []⟩ := by
  intro table key value
  rw [opens]; cases table <;> simp [rows]

theorem mem_items {state : State} {name value : Bytes} :
    (name, value) ∈ rows state .items ↔ ⟨name, value⟩ ∈ state.items := by
  simp only [rows, List.mem_map, Prod.mk.injEq]
  exact ⟨fun ⟨item, mem, isName, isValue⟩ => by cases item; cases isName; cases isValue; exact mem,
    fun mem => ⟨_, mem, rfl, rfl⟩⟩

theorem mem_delivered {state : State} {name value : Bytes} :
    (name, value) ∈ rows state .delivered ↔ name ∈ state.delivered ∧ value = [] := by
  simp only [rows, List.mem_map, Prod.mk.injEq]
  exact ⟨fun ⟨other, mem, isName, isValue⟩ => ⟨isName ▸ mem, isValue.symm⟩,
    fun ⟨mem, isValue⟩ => ⟨name, mem, rfl, isValue.symm⟩⟩

/-- The row of an item. -/
theorem Stores.item {store : KvStore} {state : State} (stores : Stores store state) {name value : Bytes} :
    store !! (ascii "items", name) = some value ↔ ⟨name, value⟩ ∈ state.items :=
  (stores .items name value).trans mem_items

/-- A name without a row has no item. -/
theorem Stores.noItem {store : KvStore} {state : State} (stores : Stores store state) {name : Bytes}
    (none : store !! (ascii "items", name) = none) : ∀ item ∈ state.items, item.name ≠ name := by
  intro item mem same
  have := (KvStore.Holds.none (table := Table.items) stores).1 none item.value
  exact this (mem_items.2 (by cases item; cases same; exact mem))

/-- Whether an item is noted as delivered. -/
theorem Stores.isDelivered {store : KvStore} {state : State} (stores : Stores store state) {name : Bytes} :
    (store !! (ascii "delivered", name)).isSome ↔ name ∈ state.delivered := by
  rw [show ascii "delivered" = Table.name .delivered from rfl, KvStore.Holds.isSome stores]
  exact ⟨fun ⟨_, mem⟩ => (mem_delivered.1 mem).1, fun mem => ⟨[], mem_delivered.2 ⟨mem, rfl⟩⟩⟩

/-- What a `PUT` of a new item writes. -/
theorem Stores.put {store : KvStore} {state : State} (stores : Stores store state) (item : Item)
    (isNew : ∀ other ∈ state.items, other.name ≠ item.name) :
    Stores (<[(ascii "items", item.name) := item.value]> store)
      { state with items := item :: state.items } := by
  classical
  intro table key value
  rw [show ascii "items" = Table.name .items from rfl, KvStore.lookup_put Table.name_injective]
  cases table with
  | items =>
    refine KvStore.added (stores .items key value) ?_ ?_
    · rintro ⟨-, rfl⟩ mem
      exact isNew _ (mem_items.1 mem) rfl
    · rw [mem_items, mem_items]
      obtain ⟨name, new⟩ := item
      simp only [List.mem_cons, Item.mk.injEq, true_and]
      constructor
      · rintro (⟨rfl, rfl⟩ | mem)
        · exact .inr ⟨rfl, rfl⟩
        · exact .inl mem
      · rintro (mem | ⟨rfl, rfl⟩)
        · exact .inr mem
        · exact .inl ⟨rfl, rfl⟩
  | delivered =>
    rw [ite_eq_right (by rintro ⟨same, -⟩; cases same)]
    exact stores .delivered key value

/-- What a delivery writes when the other server has taken the item. -/
theorem Stores.mark {store : KvStore} {state : State} (stores : Stores store state) (name : Bytes) :
    Stores (<[(ascii "delivered", name) := []]> store)
      { state with delivered := name :: state.delivered } := by
  classical
  intro table key value
  rw [show ascii "delivered" = Table.name .delivered from rfl, KvStore.lookup_put Table.name_injective]
  cases table with
  | items =>
    rw [ite_eq_right (by rintro ⟨same, -⟩; cases same)]
    exact stores .items key value
  | delivered =>
    refine KvStore.changed (stores .delivered key value) ?_
    rw [mem_delivered, mem_delivered]
    simp only [List.mem_cons, true_and]
    by_cases here : name = key
    · subst here; simp
    · simp [here, Ne.symm here]

end Wandler.Relay
