/-
How a server of the shop reads a list of orders.

The database has the amounts of a tenant's orders in one table and their states in another
(`Stores`, `Wandler/Examples/ShopStores.lean`). The transaction reads a page of each. If it commits,
both pages are from one moment, and then they have the same keys and together are a page of the
orders of the shop (`FindsTenant.commits_list`).
-/
module

public import Wandler.Examples.ShopTransactions
public import Wandler.Kv.Pages

@[expose] public section

namespace Wandler.Shop

open Perennial

/-- The order that a row of the amounts and one of the states are, if they are for the same key. -/
def orderOf (amount state : KvRow) : Option (OrderKey × Order) :=
  if state.1 = amount.1 then
    (orderStateOf state.2).map fun orderState => (amount.1, ⟨amount.2, orderState⟩)
  else none

/-- The orders that a page of the amounts and one of the states are, if they fit together. -/
def ordersOf : List KvRow → List KvRow → Option (List (OrderKey × Order))
  | [], [] => some []
  | amount :: amounts, state :: states => do
    let row ← orderOf amount state
    let rows ← ordersOf amounts states
    return row :: rows
  | _, _ => none

/-- The result of the action `list`, from the two pages that its transaction has read. -/
def listResult (amounts states : List KvRow) : Result :=
  match ordersOf amounts states with
  | some rows => .page rows
  | none => .unavailable

/-- The body of the answer that has the orders `rows`. -/
def pageBody (rows : List (OrderKey × Order)) : Bytes :=
  rows.flatMap fun row => row.2.listed row.1 ++ ascii "\n"

theorem page_response (rows : List (OrderKey × Order)) (now : Seconds) :
    (Result.page rows).responseAt now =
      { status := 200, fields := [timeField now], body := pageBody rows } := rfl

/-! ## The pages that fit together -/

theorem ordersOf_length {amounts states : List KvRow}
    (differ : amounts.length ≠ states.length) : ordersOf amounts states = none := by
  induction amounts generalizing states with
  | nil => cases states with
    | nil => exact absurd rfl differ
    | cons _ _ => rfl
  | cons amount amounts ih =>
    cases states with
    | nil => rfl
    | cons state states =>
      unfold ordersOf
      rw [ih fun same => differ (congrArg Nat.succ same)]
      cases orderOf amount state <;> rfl

theorem ordersOf_append {amounts states amounts' states' : List KvRow}
    {rows rows' : List (OrderKey × Order)} (first : ordersOf amounts states = some rows)
    (rest : ordersOf amounts' states' = some rows') :
    ordersOf (amounts ++ amounts') (states ++ states') = some (rows ++ rows') := by
  induction amounts generalizing states rows with
  | nil => cases states with
    | nil => cases first; exact rest
    | cons _ _ => cases first
  | cons amount amounts ih =>
    cases states with
    | nil => cases first
    | cons state states =>
      simp only [ordersOf, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
        Option.some.injEq] at first
      obtain ⟨row, isRow, more, others, rfl⟩ := first
      simp only [List.cons_append, ordersOf, Option.bind_eq_bind, Option.pure_def, isRow, ih others,
        Option.bind_some]

theorem ordersOf_broken {amounts states amounts' states' : List KvRow} {amount state : KvRow}
    (same : amounts.length = states.length) (broken : orderOf amount state = none) :
    ordersOf (amounts ++ amount :: amounts') (states ++ state :: states') = none := by
  induction amounts generalizing states with
  | nil => cases states with
    | nil => simp only [List.nil_append, ordersOf, broken]; rfl
    | cons _ _ => cases same
  | cons amount' amounts ih =>
    cases states with
    | nil => cases same
    | cons state' states =>
      simp only [List.cons_append, ordersOf, ih (Nat.succ.inj same)]
      cases orderOf amount' state' <;> rfl

theorem ordersOf_rows (rows : List (OrderKey × Order)) :
    ordersOf (rows.map fun row => (row.1, row.2.amount))
      (rows.map fun row => (row.1, row.2.state.text)) = some rows := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    simp only [List.map_cons, ordersOf, orderOf, ↓reduceIte, orderStateOf_text, Option.map_some, ih]
    rfl

/-! ## What a transaction reads -/

section stores
variable {settings : Settings} {store : KvStore} {state : State} {tenant : TenantName} {page : Page}

/-- A table with something of each order, `part`, has the same page as the orders. -/
theorem State.IsPage.table {rows : List (OrderKey × Order)} (isPage : state.IsPage tenant page rows)
    {table : Bytes} {part : Order → Bytes}
    (holds : ∀ key : OrderKey, store !! (table, key) = (state.orders !! (tenant, key)).map part) :
    store.IsPage ⟨table, page.after, page.limit⟩ (rows.map fun row => (row.1, part row.2)) where
  isHere key value here := by
    obtain ⟨⟨key, order⟩, mem, same⟩ := List.mem_map.1 here
    cases same
    obtain ⟨found, after⟩ := isPage.isHere key order mem
    exact ⟨by rw [holds, found]; rfl, after⟩
  inOrder := List.pairwise_map.2 isPage.inOrder
  atMost := by rw [List.length_map]; exact isPage.atMost
  complete key value here after := by
    rw [holds] at here
    obtain ⟨order, found, rfl⟩ := Option.map_eq_some_iff.1 here
    rcases isPage.complete key order found after with mem | ⟨full, before⟩
    · exact .inl (List.mem_map_of_mem (f := fun row => (row.1, part row.2)) mem)
    · refine .inr ⟨by rw [List.length_map]; exact full, fun row mem => ?_⟩
      obtain ⟨row, mem', rfl⟩ := List.mem_map.1 mem
      exact before row mem'

/-- A page of such a table is one of the orders. -/
theorem isPage_of_table {table : Bytes} {part : Order → Bytes}
    (holds : ∀ key : OrderKey, store !! (table, key) = (state.orders !! (tenant, key)).map part)
    {stored : List KvRow} (isPage : store.IsPage ⟨table, page.after, page.limit⟩ stored) :
    ∃ rows : List (OrderKey × Order), state.IsPage tenant page rows ∧
      stored = rows.map fun row => (row.1, part row.2) := by
  have exist : ∀ stored' : List KvRow, stored' ⊆ stored → ∃ rows : List (OrderKey × Order),
      (∀ key order, (key, order) ∈ rows → state.orders !! (tenant, key) = some order) ∧
      stored' = rows.map fun row => (row.1, part row.2) := by
    intro stored' sub
    induction stored' with
    | nil => exact ⟨[], fun _ _ mem => absurd mem List.not_mem_nil, rfl⟩
    | cons row stored' ih =>
      obtain ⟨rows, here, rfl⟩ := ih fun _ mem => sub (List.mem_cons_of_mem _ mem)
      obtain ⟨key, value⟩ := row
      have found := (isPage.isHere key value (sub List.mem_cons_self)).1
      rw [holds] at found
      obtain ⟨order, isOrder, rfl⟩ := Option.map_eq_some_iff.1 found
      refine ⟨(key, order) :: rows, fun key' order' mem => ?_, rfl⟩
      rcases List.mem_cons.1 mem with same | mem
      · cases same; exact isOrder
      · exact here key' order' mem
  obtain ⟨rows, here, rfl⟩ := exist stored fun _ mem => mem
  have stored {key : OrderKey} {order : Order} (mem : (key, order) ∈ rows) :
      (key, part order) ∈ rows.map fun row => (row.1, part row.2) :=
    List.mem_map_of_mem (f := fun row : OrderKey × Order => (row.1, part row.2)) mem
  refine ⟨rows, ⟨fun key order mem => ⟨here key order mem, (isPage.isHere _ _ (stored mem)).2⟩,
    List.pairwise_map (f := fun row : OrderKey × Order => (row.1, part row.2)).1 isPage.inOrder,
    by simpa only [List.length_map] using isPage.atMost,
    fun key order found after => ?_⟩, rfl⟩
  rcases isPage.complete key (part order) (by rw [holds, found]; rfl) after
    with mem | ⟨full, before⟩
  · obtain ⟨⟨key', order'⟩, mem, same⟩ := List.mem_map.1 mem
    cases congrArg Prod.fst same
    cases found.symm.trans (here _ _ mem)
    exact .inl mem
  · exact .inr ⟨by simpa only [List.length_map] using full, fun row mem => before _ (stored mem)⟩

end stores

theorem FindsTenant.commits_list {settings : Settings} {txn : KvTxn} {token : Token} {now : Seconds}
    {tenant : TenantName} (finds : FindsTenant settings txn token now (some tenant)) (page : Page)
    (amounts states : Option (List KvRow)) :
    CommitsOwn (Step settings) (Stores settings)
      ((txn.list ⟨ascii "amounts/" ++ tenant, page.after, page.limit⟩ amounts).list
        ⟨ascii "states/" ++ tenant, page.after, page.limit⟩ states)
      (.list token page now) (listResult (amounts.getD []) (states.getD [])) := by
  intro store state stores current
  simp only [KvTxn.current_list] at current
  obtain ⟨⟨current, _, rfl, amountsPage⟩, _, rfl, statesPage⟩ := current
  refine ⟨state, ?_, by
    rw [KvTxn.apply_list, KvTxn.apply_list, KvTxn.apply_of_writes_nil finds.1]; exact stores⟩
  obtain ⟨rows, isPage, rfl⟩ := isPage_of_table (part := (·.state.text)) (stores.state tenant)
    statesPage
  cases amountsPage.unique (isPage.table (part := Order.amount) (stores.amount tenant))
  rw [Option.getD_some, Option.getD_some, listResult, ordersOf_rows]
  exact .list (finds.2 store state stores current) isPage

end Wandler.Shop
