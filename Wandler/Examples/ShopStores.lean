/-
How a database holds the state of the shop (`Wandler/Examples/Shop.lean`).

`Stores settings store state` says which rows the tables of the database `store` have when the shop
is in the state `state`: one for each token that was issued, and two for each order. So a row of
these tables always means something: there is no amount without a state, and no state but `placed`,
`paid` and `declined`.

It holds at first, for a database with nothing but users and their tenants (`stores_start`). What the
transactions of a server write keeps it: a session (`Stores.setSession`), a new order
(`Stores.setOrder`), and how an order is settled (`Stores.settleOrder`). What they read says what the
state is (`Stores.sessions`, `Stores.tenantOf`, `Stores.noOrder`, `Stores.order`).
-/
module

public import Wandler.Dial.App
public import Wandler.Examples.Shop
public import Wandler.Kv.Impl

@[expose] public section

noncomputable section

namespace Wandler.Shop

open Perennial

/-- What the table `sessions` has for a token. -/
def Session.stored : Session → Bytes
  | .of user => ascii "+" ++ user
  | .ended => []

/-- The database `store` holds the state `state`. The tables are:

    passwords        USER     the password of the user
    tenants          USER     the tenant of the user
    sessions         TOKEN    `+` and the name of the user, or nothing after a logout
    amounts/TENANT   KEY      the amount of the order
    states/TENANT    KEY      `placed`, `paid` or `declined` -/
structure Stores (settings : Settings) (store : KvStore) (state : State) : Prop where
  password (user : UserName) : store !! (ascii "passwords", user) = settings.passwordOf user
  tenant (user : UserName) : store !! (ascii "tenants", user) = settings.tenantOf user
  session (token : Token) :
    store !! (ascii "sessions", token) = (state.sessions !! token).map Session.stored
  amount (tenant : TenantName) (key : OrderKey) :
    store !! (ascii "amounts/" ++ tenant, key) = (state.orders !! (tenant, key)).map Order.amount
  state (tenant : TenantName) (key : OrderKey) :
    store !! (ascii "states/" ++ tenant, key) =
      (state.orders !! (tenant, key)).map (·.state.text)

/-! ## At first -/

/-- The passwords and the tenants in the database. No transaction of the shop changes them. -/
def settingsOf (store : KvStore) : Settings where
  passwordOf user := store !! (ascii "passwords", user)
  tenantOf user := store !! (ascii "tenants", user)

/-- A database without sessions and orders holds the first state of the shop. -/
theorem stores_start (store : KvStore)
    (noSessions : ∀ token : Token, store !! (ascii "sessions", token) = none)
    (noAmounts : ∀ (tenant : TenantName) (key : OrderKey),
      store !! (ascii "amounts/" ++ tenant, key) = none)
    (noStates : ∀ (tenant : TenantName) (key : OrderKey),
      store !! (ascii "states/" ++ tenant, key) = none) :
    Stores (settingsOf store) store {} where
  password _ := rfl
  tenant _ := rfl
  session token := noSessions token
  amount tenant key := noAmounts tenant key
  state tenant key := noStates tenant key

/-! ## What is written

The tables are apart: no name of one is the name of another, whatever the tenant is called. -/

section stores
variable {settings : Settings} {store : KvStore} {state : State}

theorem ne_of_take {table table' : Bytes} (differ : table.take 2 ≠ table'.take 2) :
    table ≠ table' := fun same => differ (same ▸ rfl)

/-- A row of another table is as it was. -/
theorem lookup_other {table table' : Bytes} (differ : table.take 2 ≠ table'.take 2)
    (row row' value : Bytes) : (<[(table, row) := value]> store) !! (table', row') =
      store !! (table', row') :=
  GMap.lookup_insert_ne _ _ fun same => ne_of_take differ (congrArg Prod.fst same)

/-- The tables of two tenants are apart. -/
theorem same_place {table tenant tenant' key key' : Bytes}
    (same : (table ++ tenant, key) = (table ++ tenant', key')) :
    (tenant, key) = (tenant', key') := by
  obtain ⟨sameTable, rfl⟩ := Prod.mk.inj same
  rw [List.append_cancel_left sameTable]

theorem Stores.setSession (stores : Stores settings store state) (token : Token)
    (session : Session) :
    Stores settings (<[(ascii "sessions", token) := session.stored]> store)
      { state with sessions := <[token := session]> state.sessions } where
  password user := by rw [lookup_other (by decide)]; exact stores.password user
  tenant user := by rw [lookup_other (by decide)]; exact stores.tenant user
  amount tenant key := by
    rw [lookup_other (by simp [ascii])]; exact stores.amount tenant key
  state tenant key := by
    rw [lookup_other (by simp [ascii])]; exact stores.state tenant key
  session other := by
    rw [GMap.lookup_insert_eq_iff, GMap.lookup_insert_eq_iff]
    by_cases same : token = other
    · subst same; simp
    · rw [ite_eq_right same, ite_eq_right (fun h => same (congrArg Prod.snd h))]
      exact stores.session other

/-- Writing both rows of an order. -/
theorem Stores.setOrder (stores : Stores settings store state) (tenant : TenantName)
    (key : OrderKey) (order : Order) :
    Stores settings
      (<[(ascii "states/" ++ tenant, key) := order.state.text]>
        (<[(ascii "amounts/" ++ tenant, key) := order.amount]> store))
      { state with orders := <[(tenant, key) := order]> state.orders } where
  password user := by
    rw [lookup_other (by simp [ascii]), lookup_other (by simp [ascii])]; exact stores.password user
  tenant user := by
    rw [lookup_other (by simp [ascii]), lookup_other (by simp [ascii])]; exact stores.tenant user
  session token := by
    rw [lookup_other (by simp [ascii]), lookup_other (by simp [ascii])]; exact stores.session token
  amount tenant' key' := by
    rw [lookup_other (by simp [ascii]), GMap.lookup_insert_eq_iff, GMap.lookup_insert_eq_iff]
    by_cases same : (tenant, key) = (tenant', key')
    · cases same; simp
    · rw [ite_eq_right same, ite_eq_right fun h => same (same_place h)]
      exact stores.amount tenant' key'
  state tenant' key' := by
    rw [GMap.lookup_insert_eq_iff, lookup_other (by simp [ascii]), GMap.lookup_insert_eq_iff]
    by_cases same : (tenant, key) = (tenant', key')
    · cases same; simp
    · rw [ite_eq_right same, ite_eq_right fun h => same (same_place h)]
      exact stores.state tenant' key'

/-- Writing how an order is settled. Its amount is there. -/
theorem Stores.settleOrder (stores : Stores settings store state) {tenant : TenantName}
    {key : OrderKey} {order : Order} (here : state.orders !! (tenant, key) = some order)
    (outcome : Outcome) :
    Stores settings (<[(ascii "states/" ++ tenant, key) := outcome.text]> store)
      { state with orders := <[(tenant, key) := ⟨order.amount, .settled outcome⟩]> state.orders } := by
  have amount := stores.amount tenant key
  rw [here] at amount
  have same := stores.setOrder tenant key ⟨order.amount, .settled outcome⟩
  rw [GMap.insert_id _ _ _ amount] at same
  exact same

/-! ## What is read -/

/-- What a row of `sessions` says, or that there is none. -/
theorem Stores.sessions (stores : Stores settings store state) (token : Token) :
    state.sessions !! token = match store !! (ascii "sessions", token) with
      | none => none
      | some [] => some .ended
      | some (_ :: user) => some (.of user) := by
  rw [stores.session token]
  cases state.sessions !! token with
  | none => rfl
  | some session => cases session <;> rfl

/-- The user of a valid session, and the row of this user in `tenants`, say for whom the token acts. -/
theorem Stores.tenantOf (stores : Stores settings store state) {token : Token} {first : Byte}
    {user : UserName} (session : store !! (ascii "sessions", token) = some (first :: user)) :
    state.tenantOf settings token = store !! (ascii "tenants", user) := by
  unfold State.tenantOf
  rw [stores.sessions token, session, stores.tenant user]

theorem Stores.noOrder (stores : Stores settings store state) {tenant : TenantName} {key : OrderKey}
    (none : store !! (ascii "amounts/" ++ tenant, key) = none) :
    state.orders !! (tenant, key) = Option.none := by
  rw [stores.amount tenant key] at none
  exact Option.map_eq_none_iff.1 none

theorem text_injective {orderState orderState' : OrderState}
    (same : orderState.text = orderState'.text) : orderState = orderState' := by
  rcases orderState with _ | _ | _ <;> rcases orderState' with _ | _ | _ <;>
    first | rfl | exact absurd same (by decide)

/-- Two rows are an order. -/
theorem Stores.order (stores : Stores settings store state) {tenant : TenantName} {key : OrderKey}
    {amount : Amount} {orderState : OrderState}
    (hasAmount : store !! (ascii "amounts/" ++ tenant, key) = some amount)
    (hasState : store !! (ascii "states/" ++ tenant, key) = some orderState.text) :
    state.orders !! (tenant, key) = some ⟨amount, orderState⟩ := by
  rw [stores.amount tenant key] at hasAmount
  rw [stores.state tenant key] at hasState
  obtain ⟨order, here, rfl⟩ := Option.map_eq_some_iff.1 hasAmount
  rw [here] at hasState
  rw [here, ← text_injective (Option.some.inj hasState)]

/-- A row of `amounts` comes with one of `states`, which has one of the three texts. -/
theorem Stores.hasState (stores : Stores settings store state) {tenant : TenantName} {key : OrderKey}
    (hasAmount : (store !! (ascii "amounts/" ++ tenant, key)).isSome) :
    ∃ orderState : OrderState,
      store !! (ascii "states/" ++ tenant, key) = some orderState.text := by
  rw [stores.amount tenant key, Option.isSome_map] at hasAmount
  obtain ⟨order, here⟩ := Option.isSome_iff_exists.1 hasAmount
  exact ⟨order.state, by rw [stores.state tenant key, here]; rfl⟩

end stores

/-! ## Countable types, for the ghost state -/

instance session_countable : Pos.Countable Session :=
  .ofInjective (fun session => Pos.Countable.encode session.stored) fun s t h => by
    have h := Pos.encode_inj h
    cases s <;> cases t <;> simp_all [Session.stored, ascii]

instance orderState_countable : Pos.Countable OrderState :=
  .ofInjective (fun orderState => Pos.Countable.encode orderState.text) fun _ _ h =>
    text_injective (Pos.encode_inj h)

instance order_countable : Pos.Countable Order :=
  .ofInjective (fun order => Pos.Countable.encode (order.amount, order.state)) fun s t h => by
    have h := Pos.encode_inj h
    cases s; cases t; cases h; rfl

instance state_countable : Pos.Countable State :=
  .ofInjective (fun state => Pos.Countable.encode (state.sessions, state.orders)) fun s t h => by
    have h := Pos.encode_inj h
    cases s; cases t; cases h; rfl

/-- A result in a type that is known to be countable. -/
def Result.code : Result → Nat × Bytes × Option Order
  | .issued token => (0, token, none)
  | .loggedOut => (1, [], none)
  | .charge tenant => (2, tenant, none)
  | .settled outcome => (3, outcome.text, none)
  | .conflict => (4, [], none)
  | .order found => (5, [], some found)
  | .missing => (6, [], none)
  | .refused => (7, [], none)
  | .unavailable => (8, [], none)
  | .healthy => (9, [], none)

instance result_countable : Pos.Countable Result :=
  .ofInjective (fun result => Pos.Countable.encode result.code) fun s t h => by
    have h := Pos.encode_inj h
    cases s <;> cases t <;> simp only [Result.code, Prod.mk.injEq] at h <;>
      first
      | rfl
      | (obtain ⟨h, _⟩ := h; cases h; done)
      | (obtain ⟨-, rfl, -⟩ := h; rfl)
      | (obtain ⟨-, -, h⟩ := h; cases h; rfl)
      | (obtain ⟨-, h, -⟩ := h
         cases OrderState.settled.inj (text_injective (orderState := .settled _)
          (orderState' := .settled _) h)
         rfl)

end Wandler.Shop
