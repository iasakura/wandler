/-
How a database holds the state of the shop (`Wandler/Examples/Shop.lean`).

`Stores settings store state` says which rows the tables of the database `store` have when the shop
is in the state `state`: one for the digest of each token that was issued, and two for each order. So
a row of these tables always means something: there is no amount without a state, and no state but `placed`,
`paid` and `declined`. An order that waits for its outcome has a third row, in the table
`unsettled`, where the jobs of the servers look for it: no order is forgotten (`Stores.listed`).

It holds at first, for a database with nothing but users and their tenants (`stores_start`). What the
transactions of a server write keeps it: a session (`Stores.setSession`), a new order
(`Stores.setOrder`), how an order is settled (`Stores.settleOrder`), and the rows of `unsettled`
(`Stores.addRow`, `Stores.deleteRow`). What they read says what the
state is (`Stores.open_session`, `Stores.no_session`, `Stores.noOrder`, `Stores.order`).
-/
module

public import Wandler.Dial.App
public import Wandler.Examples.Shop
public import Wandler.Http.Cut
public import Wandler.Kv.Impl
public import Wandler.Secret.Impl

@[expose] public section

noncomputable section

namespace Wandler.Shop

open Perennial

/-- `password` fits the text that the database `store` has for `user`. The text is not the password.
`Secret.fits` says whether a password fits a text, and nothing is known of it but that it is a function
(`Wandler/Secret/Impl.lean`). -/
def FitsStored (store : KvStore) (user : UserName) (password : Password) : Prop :=
  ∃ text : Bytes, store !! (ascii "passwords", user) = some text ∧ Secret.fits text password = true

/-- What the table `sessions` has for the digest of a token. -/
def Session.stored : Session → Bytes
  | .of user ends => Bytes.ofNat ends ++ Byte.space :: user
  | .ended => []

/-- The row of the table `unsettled` for an order that waits. The key of an order has no spaces, so
the row says which order it is. -/
abbrev unsettledRow (tenant : TenantName) (key : OrderKey) : KvKey :=
  (ascii "unsettled", key ++ ascii " " ++ tenant)

/-- The database `store` holds the state `state`. The tables are:

    passwords        USER     a text that the password of the user fits
    tenants          USER     the tenant of the user
    sessions         DIGEST   the time when the session will be over, a space, and the name of the
                              user; or nothing, if the session has ended
    amounts/TENANT   KEY      the amount of the order
    states/TENANT    KEY      `placed`, `paid` or `declined`
    unsettled        KEY TENANT   nothing; it is there if the order is placed and not settled. There
                              may be other rows, which do no harm. -/
structure Stores (settings : Settings) (store : KvStore) (state : State) : Prop where
  password (user : UserName) (password : Password) :
    settings.accepts user password ↔ FitsStored store user password
  tenant (user : UserName) : store !! (ascii "tenants", user) = settings.tenantOf user
  /-- The digests are those that package `secret` computes. -/
  digests (token : Token) : settings.digest token = Secret.digest token
  session (digest : Digest) :
    store !! (ascii "sessions", digest) = (state.sessions !! digest).map Session.stored
  /-- The times are numbers that the program can read. -/
  readable (digest : Digest) (user : UserName) (ends : Seconds) :
    state.sessions !! digest = some (.of user ends) → ends < 2 ^ 64
  /-- Each order that waits for the provider can be found in the table `unsettled`. The keys that
  the shop accepts have no spaces. -/
  listed (tenant : TenantName) (key : OrderKey) (amount : Amount) :
    Byte.space ∉ key → state.orders !! (tenant, key) = some ⟨amount, .placed⟩ →
      (store !! unsettledRow tenant key).isSome
  amount (tenant : TenantName) (key : OrderKey) :
    store !! (ascii "amounts/" ++ tenant, key) = (state.orders !! (tenant, key)).map Order.amount
  state (tenant : TenantName) (key : OrderKey) :
    store !! (ascii "states/" ++ tenant, key) =
      (state.orders !! (tenant, key)).map (·.state.text)

/-! ## At first -/

/-- What nobody changes: a password is right for a user if it fits what the database has for the user,
the tenants are those in the database, the digest of a token is the one that package `secret` computes,
and a session lasts for `lifetime` seconds. No transaction of the
shop changes the two tables. -/
def settingsOf (store : KvStore) (lifetime : Nat) : Settings where
  accepts user password := FitsStored store user password
  tenantOf user := store !! (ascii "tenants", user)
  digest := Secret.digest
  lifetime := lifetime

/-- A database without sessions and orders holds the first state of the shop. -/
theorem stores_start (store : KvStore) (lifetime : Nat)
    (noSessions : ∀ digest : Digest, store !! (ascii "sessions", digest) = none)
    (noAmounts : ∀ (tenant : TenantName) (key : OrderKey),
      store !! (ascii "amounts/" ++ tenant, key) = none)
    (noStates : ∀ (tenant : TenantName) (key : OrderKey),
      store !! (ascii "states/" ++ tenant, key) = none) :
    Stores (settingsOf store lifetime) store {} where
  password _ _ := .rfl
  tenant _ := rfl
  digests _ := rfl
  session digest := noSessions digest
  readable _ _ _ here := by cases here
  amount tenant key := noAmounts tenant key
  state tenant key := noStates tenant key
  listed _ _ _ _ here := by cases here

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

theorem lookup_otherDeleted {table table' : Bytes} (differ : table.take 2 ≠ table'.take 2)
    (row row' : Bytes) : (store.delete (table, row)) !! (table', row') =
      store !! (table', row') :=
  GMap.lookup_delete_ne _ fun same => ne_of_take differ (congrArg Prod.fst same)

/-- A row of `unsettled` is cut into the key and the tenant. -/
theorem cut_row (tenant : TenantName) {key : OrderKey} (noSpace : Byte.space ∉ key) :
    cutByte Byte.space (key ++ ascii " " ++ tenant) = some (key, tenant) := by
  rw [List.append_assoc]; exact cutByte_append noSpace tenant

/-- The tables of two tenants are apart. -/
theorem same_place {table tenant tenant' key key' : Bytes}
    (same : (table ++ tenant, key) = (table ++ tenant', key')) :
    (tenant, key) = (tenant', key') := by
  obtain ⟨sameTable, rfl⟩ := Prod.mk.inj same
  rw [List.append_cancel_left sameTable]

theorem Stores.setSession (stores : Stores settings store state) (digest : Digest)
    {session : Session}
    (readable : ∀ (user : UserName) (ends : Seconds), session = .of user ends → ends < 2 ^ 64) :
    Stores settings (<[(ascii "sessions", digest) := session.stored]> store)
      { state with sessions := <[digest := session]> state.sessions } where
  digests := stores.digests
  password user password := by
    unfold FitsStored; rw [lookup_other (by decide)]; exact stores.password user password
  tenant user := by rw [lookup_other (by decide)]; exact stores.tenant user
  amount tenant key := by
    rw [lookup_other (by simp [ascii])]; exact stores.amount tenant key
  state tenant key := by
    rw [lookup_other (by simp [ascii])]; exact stores.state tenant key
  session other := by
    rw [GMap.lookup_insert_eq_iff, GMap.lookup_insert_eq_iff]
    by_cases same : digest = other
    · subst same; simp
    · rw [ite_eq_right same, ite_eq_right (fun h => same (congrArg Prod.snd h))]
      exact stores.session other
  readable other user ends here := by
    dsimp only at here
    rw [GMap.lookup_insert_eq_iff] at here
    split at here
    · exact readable user ends (Option.some.inj here)
    · exact stores.readable other user ends here
  listed tenant key amount noSpace here := by
    rw [lookup_other (by decide)]; exact stores.listed tenant key amount noSpace here

/-- Writing both rows of an order. If it waits for its outcome, its row in `unsettled` is there. -/
theorem Stores.setOrder (stores : Stores settings store state) (tenant : TenantName)
    (key : OrderKey) (order : Order)
    (isListed : order.state = .placed → (store !! unsettledRow tenant key).isSome) :
    Stores settings
      (<[(ascii "states/" ++ tenant, key) := order.state.text]>
        (<[(ascii "amounts/" ++ tenant, key) := order.amount]> store))
      { state with orders := <[(tenant, key) := order]> state.orders } where
  digests := stores.digests
  password user password := by
    unfold FitsStored
    rw [lookup_other (by simp [ascii]), lookup_other (by simp [ascii])]
    exact stores.password user password
  tenant user := by
    rw [lookup_other (by simp [ascii]), lookup_other (by simp [ascii])]; exact stores.tenant user
  session token := by
    rw [lookup_other (by simp [ascii]), lookup_other (by simp [ascii])]; exact stores.session token
  readable := stores.readable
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
  listed tenant' key' amount' noSpace here := by
    dsimp only at here
    rw [lookup_other (by simp [ascii]), lookup_other (by simp [ascii])]
    rw [GMap.lookup_insert_eq_iff] at here
    split at here
    · next same => cases same; cases here; exact isListed rfl
    · exact stores.listed tenant' key' amount' noSpace here

/-- Writing how an order is settled. Its amount is there. -/
theorem Stores.settleOrder (stores : Stores settings store state) {tenant : TenantName}
    {key : OrderKey} {order : Order} (here : state.orders !! (tenant, key) = some order)
    (outcome : Outcome) :
    Stores settings (<[(ascii "states/" ++ tenant, key) := outcome.text]> store)
      { state with orders := <[(tenant, key) := ⟨order.amount, .settled outcome⟩]> state.orders } := by
  have amount := stores.amount tenant key
  rw [here] at amount
  have same := stores.setOrder tenant key ⟨order.amount, .settled outcome⟩ fun h => nomatch h
  rw [GMap.insert_id _ _ _ amount] at same
  exact same

/-- Adding a row to `unsettled`. -/
theorem Stores.addRow (stores : Stores settings store state) (row value : Bytes) :
    Stores settings (<[(ascii "unsettled", row) := value]> store) state where
  digests := stores.digests
  password user password := by
    unfold FitsStored; rw [lookup_other (by decide)]; exact stores.password user password
  tenant user := by rw [lookup_other (by decide)]; exact stores.tenant user
  session token := by rw [lookup_other (by decide)]; exact stores.session token
  readable := stores.readable
  amount tenant key := by rw [lookup_other (by simp [ascii])]; exact stores.amount tenant key
  state tenant key := by rw [lookup_other (by simp [ascii])]; exact stores.state tenant key
  listed tenant key amount noSpace here := by
    rw [GMap.lookup_insert_eq_iff]
    split
    · rfl
    · exact stores.listed tenant key amount noSpace here

/-- Removing the row of an order that does not wait for its outcome. -/
theorem Stores.deleteRow (stores : Stores settings store state) {tenant : TenantName}
    {key : OrderKey} (noSpace : Byte.space ∉ key)
    (notPlaced : ∀ amount : Amount, state.orders !! (tenant, key) ≠ some ⟨amount, .placed⟩) :
    Stores settings (store.delete (unsettledRow tenant key)) state where
  digests := stores.digests
  password user password := by
    unfold FitsStored; rw [lookup_otherDeleted (by decide)]; exact stores.password user password
  tenant user := by rw [lookup_otherDeleted (by decide)]; exact stores.tenant user
  session token := by rw [lookup_otherDeleted (by decide)]; exact stores.session token
  readable := stores.readable
  amount tenant key := by
    rw [lookup_otherDeleted (by simp [ascii])]; exact stores.amount tenant key
  state tenant key := by rw [lookup_otherDeleted (by simp [ascii])]; exact stores.state tenant key
  listed tenant' key' amount noSpace' here := by
    rw [GMap.lookup_delete_ne _ fun same => ?_]
    · exact stores.listed tenant' key' amount noSpace' here
    · have h := congrArg (fun row => cutByte Byte.space row.2) same
      simp only [cut_row _ noSpace, cut_row _ noSpace'] at h
      cases h
      exact notPlaced amount here

/-! ## What is read -/

/-- A session is stored as a number, a space and a name, and the first space is that one. -/
theorem cut_stored (user : UserName) (ends : Seconds) :
    cutByte Byte.space (Session.stored (.of user ends)) = some (Bytes.ofNat ends, user) :=
  cutByte_append (fun space =>
    absurd (Bytes.ofNat_digit space) (show ¬ Byte.isDigit Byte.space by decide)) user

theorem stored_injective {session session' : Session} (same : session.stored = session'.stored) :
    session = session' := by
  cases session <;> cases session'
  · have h := congrArg (cutByte Byte.space) same
    rw [cut_stored, cut_stored] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨number, rfl⟩ := h
    have h := congrArg Bytes.toNat? number
    rw [Bytes.toNat?_ofNat, Bytes.toNat?_ofNat] at h
    cases h; rfl
  · simp [Session.stored] at same
  · simp [Session.stored] at same
  · rfl

/-- A row of `sessions` with a space is a session, whose time and user are the two parts. -/
theorem Stores.open_session (stores : Stores settings store state) {digest : Digest}
    {row digits user : Bytes} (stored : store !! (ascii "sessions", digest) = some row)
    (cut : cutByte Byte.space row = some (digits, user)) :
    ∃ ends : Seconds, state.sessions !! digest = some (.of user ends) ∧ digits = Bytes.ofNat ends ∧
      ends < 2 ^ 64 := by
  rw [stores.session digest] at stored
  obtain ⟨session, here, rfl⟩ := Option.map_eq_some_iff.1 stored
  cases session with
  | ended => cases cut
  | of user' ends =>
    rw [cut_stored] at cut
    cases cut
    exact ⟨ends, here, rfl, stores.readable digest _ ends here⟩

/-- A row without a space, or no row, is none. -/
theorem Stores.no_session (stores : Stores settings store state) {digest : Digest}
    (noSpace : cutByte Byte.space ((store !! (ascii "sessions", digest)).getD []) = none)
    (user : UserName) (ends : Seconds) : state.sessions !! digest ≠ some (.of user ends) := by
  intro here
  rw [stores.session digest, here, Option.map_some, Option.getD_some, cut_stored] at noSpace
  cases noSpace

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
  .ofInjective (fun session => Pos.Countable.encode session.stored) fun _ _ h =>
    stored_injective (Pos.encode_inj h)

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
def Result.code : Result → Nat × Bytes × List (OrderKey × Order)
  | .time now => (10, Bytes.ofNat now, [])
  | .issued token => (0, token, [])
  | .loggedOut => (1, [], [])
  | .charge tenant => (2, tenant, [])
  | .settled outcome => (3, outcome.text, [])
  | .conflict => (4, [], [])
  | .order found => (5, [], [([], found)])
  | .missing => (6, [], [])
  | .refused => (7, [], [])
  | .unavailable => (8, [], [])
  | .healthy => (9, [], [])
  | .page rows => (11, [], rows)

instance result_countable : Pos.Countable Result :=
  .ofInjective (fun result => Pos.Countable.encode result.code) fun s t h => by
    have h := Pos.encode_inj h
    cases s <;> cases t <;> simp only [Result.code, Prod.mk.injEq] at h <;>
      first
      | rfl
      | (obtain ⟨h, _⟩ := h; cases h; done)
      | (obtain ⟨-, rfl, -⟩ := h; rfl)
      | (obtain ⟨-, h, -⟩ := h
         have h := congrArg Bytes.toNat? h
         rw [Bytes.toNat?_ofNat, Bytes.toNat?_ofNat] at h
         cases h; rfl)
      | (obtain ⟨-, -, h⟩ := h; cases h; rfl)
      | (obtain ⟨-, h, -⟩ := h
         cases OrderState.settled.inj (text_injective (orderState := .settled _)
          (orderState' := .settled _) h)
         rfl)

end Wandler.Shop
