/-
How a database holds the state of the application of `Wandler/Examples/Relay.lean`: the table `items` has a row for
each item, with the name as the key, and the table `delivered` one for each name that is noted as delivered. Nothing
here is about Go.

A third table, `waiting`, is where the servers look for the items to deliver again. It has the name of each item that is
not noted as delivered (`Stores.listed`), so the servers forget no item: if a client is told that an item is pending, its
name is there (`Stores.pending_waits`). Each transaction of the program keeps this (`Stores.put`, `Stores.mark`), and
`Wandler/Examples/RelayProof.lean` uses these for the program. That an item is delivered at some time is not said.
-/
module

public import Wandler.Examples.Relay
public import Wandler.Kv.Tables

@[expose] public section

namespace Wandler.Relay

open Perennial

/-- The tables that have what the state has. -/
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
structure Stores (store : KvStore) (state : State) : Prop where
  /-- The tables `items` and `delivered` have the rows of the state, and no others. -/
  holds : store.Holds Table.name (rows state)
  /-- An item that is not noted as delivered has its name in the table `waiting`. -/
  listed : ∀ item ∈ state.items, item.name ∉ state.delivered →
    (store !! (ascii "waiting", item.name)).isSome

/-- The database is as the first process may find it: the tables are empty. What is in the table `waiting` does not
matter. -/
def Opens (store : KvStore) : Prop := ∀ (table : Table) (key : Bytes), store !! (table.name, key) = none

theorem Opens.stores {store : KvStore} (opens : Opens store) : Stores store ⟨[], []⟩ where
  holds table key value := by rw [opens]; cases table <;> simp [rows]
  listed _ mem := by cases mem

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
  (stores.holds .items name value).trans mem_items

/-- A name without a row has no item. -/
theorem Stores.noItem {store : KvStore} {state : State} (stores : Stores store state) {name : Bytes}
    (none : store !! (ascii "items", name) = none) : ∀ item ∈ state.items, item.name ≠ name := by
  intro item mem same
  have := (KvStore.Holds.none (table := Table.items) stores.holds).1 none item.value
  exact this (mem_items.2 (by cases item; cases same; exact mem))

/-- Whether an item is noted as delivered. -/
theorem Stores.isDelivered {store : KvStore} {state : State} (stores : Stores store state) {name : Bytes} :
    (store !! (ascii "delivered", name)).isSome ↔ name ∈ state.delivered := by
  rw [show ascii "delivered" = Table.name .delivered from rfl, KvStore.Holds.isSome stores.holds]
  exact ⟨fun ⟨_, mem⟩ => (mem_delivered.1 mem).1, fun mem => ⟨[], mem_delivered.2 ⟨mem, rfl⟩⟩⟩

/-- **No item is forgotten.** If a `GET` finds that the item `name` is pending, the table `waiting` has the name. -/
theorem Stores.pending_waits {store : KvStore} {state stateAfter : State} {name : Bytes}
    (stores : Stores store state) (isPending : Step state (.get name) .pending stateAfter) :
    (store !! (ascii "waiting", name)).isSome := by
  generalize isAction : Action.get name = action at isPending
  cases isPending with
  | getPending mem notDelivered => cases isAction; exact stores.listed _ mem notDelivered

/-- The table `waiting` is another one than those of the state. -/
theorem Table.name_ne (table : Table) (key key' : Bytes) :
    (ascii "waiting", key) ≠ (table.name, key') := by
  cases table <;> simp [Table.name, ascii]

/-- What a `PUT` of a new item writes. -/
theorem Stores.put {store : KvStore} {state : State} (stores : Stores store state) (item : Item)
    (isNew : ∀ other ∈ state.items, other.name ≠ item.name) :
    Stores (<[(ascii "waiting", item.name) := []]> (<[(ascii "items", item.name) := item.value]> store))
      { state with items := item :: state.items } where
  holds table key value := by
    classical
    rw [GMap.lookup_insert_ne _ _ (table.name_ne _ _), show ascii "items" = Table.name .items from rfl,
      KvStore.lookup_put Table.name_injective]
    cases table with
    | items =>
      refine KvStore.added (stores.holds .items key value) ?_ ?_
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
      exact stores.holds .delivered key value
  listed other mem notDelivered := by
    rw [GMap.lookup_insert_eq_iff]
    split
    · rfl
    · next isOther =>
      rcases List.mem_cons.1 mem with rfl | mem
      · exact absurd rfl isOther
      · rw [GMap.lookup_insert_ne _ _ (by simp [ascii])]
        exact stores.listed other mem notDelivered

/-- What a delivery writes when the other server has taken the item. -/
theorem Stores.mark {store : KvStore} {state : State} (stores : Stores store state) (name : Bytes) :
    Stores ((<[(ascii "delivered", name) := []]> store).delete (ascii "waiting", name))
      { state with delivered := name :: state.delivered } where
  holds table key value := by
    classical
    rw [GMap.lookup_delete_ne _ (table.name_ne _ _), show ascii "delivered" = Table.name .delivered from rfl,
      KvStore.lookup_put Table.name_injective]
    cases table with
    | items =>
      rw [ite_eq_right (by rintro ⟨same, -⟩; cases same)]
      exact stores.holds .items key value
    | delivered =>
      refine KvStore.changed (stores.holds .delivered key value) ?_
      rw [mem_delivered, mem_delivered]
      simp only [List.mem_cons, true_and]
      by_cases here : name = key
      · subst here; simp
      · simp [here, Ne.symm here]
  listed item mem notDelivered := by
    obtain ⟨other, notBefore⟩ := not_or.1 fun h => notDelivered (List.mem_cons.2 h)
    rw [GMap.lookup_delete_ne _ (fun same => other (Prod.mk.inj same).2.symm),
      GMap.lookup_insert_ne _ _ (by simp [ascii])]
    exact stores.listed item mem notBefore

end Wandler.Relay
