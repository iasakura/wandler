/-
How a server of the shop reads a list of orders.

The database has the amounts of a tenant's orders in one table and their states in another
(`Stores`, `Wandler/Examples/ShopStores.lean`). The server reads a page of each in one view. So both
are from one moment, and then they have the same keys and together are a page of the orders of the
shop (`step_listIn`).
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

/-- The result of the action `list`, from the two pages that were read. -/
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

/-! ## The two tables -/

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

/-! ## What a view reads -/

/-- The tenant of the user who has the session `token`, if there is one that is not over at the time
`now`, as the Go function `tenantIn` finds it. -/
def tenantIn (store : KvStore) (token : Token) (now : Seconds) : Option TenantName := do
  let (digits, user) ←
    cutByte Byte.space ((store !! (ascii "sessions", Secret.digest token)).getD [])
  let ends ← Bytes.toNat? digits
  if ends ≤ now then none else store !! (ascii "tenants", user)

theorem Stores.tenantIn {settings : Settings} {store : KvStore} {state : State}
    (stores : Stores settings store state) (token : Token) (now : Seconds) :
    tenantIn store token now = state.tenantOf settings token now := by
  unfold Shop.tenantIn State.tenantOf
  rw [stores.digests]
  cases cut : cutByte Byte.space ((store !! (ascii "sessions", Secret.digest token)).getD []) with
  | none =>
    have closed := stores.no_session cut
    cases here : state.sessions !! Secret.digest token with
    | none => rfl
    | some session =>
      cases session with
      | ended => rfl
      | of user ends => exact absurd here (closed user ends)
  | some found =>
    obtain ⟨digits, user⟩ := found
    obtain ⟨row, stored, cut⟩ :=
      row_of_cut (row := some (store !! (ascii "sessions", Secret.digest token))) cut
    obtain ⟨ends, here, rfl, -⟩ := stores.open_session stored cut
    rw [here]
    simp only [Option.bind_eq_bind, Option.bind_some, Bytes.toNat?_ofNat, stores.tenant]
    by_cases over : ends ≤ now
    · rw [ite_eq_left over, ite_eq_right (Nat.not_lt.2 over)]
    · rw [ite_eq_right over, ite_eq_left (Nat.lt_of_not_le over)]

/-- The result of the action `list` if the database holds `store`, when the session has a tenant. -/
noncomputable def listIn (token : Token) (page : Page) (now : Seconds) (store : KvStore) :
    Option Result :=
  (tenantIn store token now).map fun tenant => listResult
    (store.page ⟨ascii "amounts/" ++ tenant, page.after, page.limit⟩)
    (store.page ⟨ascii "states/" ++ tenant, page.after, page.limit⟩)

/-- It is the one of the model. -/
theorem step_listIn {settings : Settings} {token : Token} {page : Page} {now : Seconds}
    (store : KvStore) (state : State) (result : Result) (stores : Stores settings store state)
    (isResult : listIn token page now store = some result) :
    Step settings state (.list token page now) result state := by
  obtain ⟨tenant, isTenant, rfl⟩ := Option.map_eq_some_iff.1 isResult
  rw [stores.tenantIn] at isTenant
  obtain ⟨rows, isPage, states⟩ := isPage_of_table (part := (·.state.text)) (stores.state tenant)
    (store.isPage_page ⟨ascii "states/" ++ tenant, page.after, page.limit⟩)
  rw [states, (store.isPage_page _).unique (isPage.table (part := Order.amount)
    (stores.amount tenant)), listResult, ordersOf_rows]
  exact .list isTenant isPage

end Wandler.Shop
