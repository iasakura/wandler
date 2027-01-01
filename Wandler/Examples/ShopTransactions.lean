/-
The transactions of examples/shop/shop.go, as actions of the model of `Wandler/Examples/Shop.lean`.

For each transaction there is a theorem that it commits an action (`CommitsOwn`): if what it has
read is still so in the database when it commits, the model permits the action then, with the result
that the server goes on with, and the database holds the state after it. The proofs are in plain
Lean.
-/
module

public import Wandler.Examples.ShopFacts
public import Wandler.Examples.ShopStores
public import Wandler.Service.Database

@[expose] public section

noncomputable section

namespace Wandler.Shop

open Perennial

/-! ## The state of an order, as text -/

/-- The state that the text in the table `states/TENANT` says. -/
def orderStateOf (text : Bytes) : Option OrderState :=
  if text = ascii "placed" then some .placed
  else if text = ascii "paid" then some (.settled .paid)
  else if text = ascii "declined" then some (.settled .declined)
  else none

theorem orderStateOf_text (state : OrderState) : orderStateOf state.text = some state := by
  rcases state with _ | (_ | _) <;> rfl

theorem orderStateOf_of_ne {text : Bytes} (notPlaced : text ≠ ascii "placed")
    (notPaid : text ≠ ascii "paid") (notDeclined : text ≠ ascii "declined") :
    orderStateOf text = none := by
  unfold orderStateOf
  rw [ite_eq_right notPlaced, ite_eq_right notPaid, ite_eq_right notDeclined]

/-! ## The transactions of a login and a logout -/

variable {settings : Settings}

/-- The transaction of a login that the password does not open. `stored` is what it has read for the
user. -/
theorem commits_loginRefused {user : UserName} {password : Password}
    {stored : Option (Option GoString)}
    (wrong : ∀ text : Bytes, stored.join = some text → Secret.fits text password = false)
    (now : Seconds) :
    CommitsOwn (Step settings) (Stores settings)
      (({} : KvTxn).read (ascii "passwords", user) stored) (.login user password now)
      .refused := by
  intro store state stores current
  simp only [KvTxn.current_read, KvTxn.current_empty, _root_.true_and] at current
  subst current
  refine ⟨state, .refused fun right => ?_, by simpa using stores⟩
  obtain ⟨text, here, fits⟩ := (stores.password user password).1 right
  exact absurd fits (by rw [wrong text here]; decide)

theorem commits_login {user : UserName} {password : Password} {token : Token}
    {stored used : Option (Option GoString)} {text : Bytes} (here : stored.join = some text)
    (fits : Secret.fits text password = true)
    (unused : used.join = none) {now : Seconds} (readable : now + settings.lifetime < 2 ^ 64) :
    CommitsOwn (Step settings) (Stores settings)
      (((({} : KvTxn).read (ascii "passwords", user) stored).read (ascii "sessions", Secret.digest token)
        used).write (ascii "sessions", Secret.digest token)
        (some (Bytes.ofNat (now + settings.lifetime) ++ Byte.space :: user)))
      (.login user password now) (.issued token) := by
  intro store state stores current
  simp only [KvTxn.current_write, KvTxn.current_read, KvTxn.current_empty,
    _root_.true_and] at current
  obtain ⟨rfl, rfl⟩ := current
  have isRight : settings.accepts user password :=
    (stores.password user password).2 ⟨text, here, fits⟩
  have isUnused : state.sessions !! settings.digest token = none := by
    have h := stores.session (Secret.digest token)
    rw [show store !! (ascii "sessions", Secret.digest token) = none from unused,
      ← stores.digests] at h
    exact Option.map_eq_none_iff.1 h.symm
  refine ⟨_, .login isRight isUnused, ?_⟩
  rw [KvTxn.apply_put, KvTxn.apply_read, KvTxn.apply_read, KvTxn.apply_empty]
  rw [← stores.digests]
  exact stores.setSession _ (session := .of user _) fun _ _ same => by cases same; exact readable

/-! ## The user and the tenant of a session -/

/-- What the transaction `txn` has found out about the session `token` at the time `now`. If there is a
user, it has read that the session is of this user and not over. If not, it refuses every action that
uses the session, and if the session is over, `txn` ends it. -/
def FindsUser (settings : Settings) (txn : KvTxn) (token : Token) (now : Seconds) :
    Option UserName → Prop
  | some user => txn.writes = [] ∧ ∃ ends : Seconds, now < ends ∧
      ∀ (store : KvStore) (state : State), Stores settings store state → txn.Current store →
        state.sessions !! settings.digest token = some (.of user ends)
  | none => ∀ action : Action, action.session = some (token, now) →
      CommitsOwn (Step settings) (Stores settings) txn action .refused

/-- Nobody has the session. -/
theorem refuses_closed {state : State} {token : Token} {now : Seconds}
    (closed : ∀ (user : UserName) (ends : Seconds),
      state.sessions !! settings.digest token ≠ some (.of user ends))
    {action : Action} (uses : action.session = some (token, now)) :
    Refuses settings state action := by
  cases action <;> cases uses
  · exact closed
  all_goals exact fun user ends here => absurd here (closed user ends)

theorem findsUser_closed {token : Token} {row : Option (Option GoString)}
    (noSpace : cutByte Byte.space (row.join.getD []) = none) (now : Seconds) :
    FindsUser settings (({} : KvTxn).read (ascii "sessions", Secret.digest token) row) token now
      none := by
  intro action uses store state stores current
  simp only [KvTxn.current_read, KvTxn.current_empty, _root_.true_and] at current
  subst current
  have closed (user : UserName) (ends : Seconds) :
      state.sessions !! settings.digest token ≠ some (.of user ends) := by
    rw [stores.digests]; exact stores.no_session noSpace user ends
  exact ⟨state, .refused (refuses_closed closed uses), by simpa using stores⟩

/-- A row with a space is that of a session whose time is a number. -/
theorem row_of_cut {row : Option (Option GoString)} {digits user : Bytes}
    (cut : cutByte Byte.space (row.join.getD []) = some (digits, user)) :
    ∃ value : Bytes, row.join = some value ∧ cutByte Byte.space value = some (digits, user) := by
  cases h : row.join with
  | none => rw [h] at cut; cases cut
  | some value => rw [h] at cut; exact ⟨value, rfl, cut⟩

theorem findsUser_over {token : Token} {row : Option (Option GoString)} {digits user : Bytes}
    (cut : cutByte Byte.space (row.join.getD []) = some (digits, user)) {now : Seconds}
    (over : ∀ ends : Seconds, digits = Bytes.ofNat ends → ends < 2 ^ 64 → ends ≤ now) :
    FindsUser settings
      ((({} : KvTxn).read (ascii "sessions", Secret.digest token) row).write
        (ascii "sessions", Secret.digest token) (some []))
      token now none := by
  intro action uses store state stores current
  simp only [KvTxn.current_write, KvTxn.current_read, KvTxn.current_empty,
    _root_.true_and] at current
  subst current
  obtain ⟨value, stored, cut⟩ := row_of_cut cut
  obtain ⟨ends, here, number, readable⟩ := stores.open_session stored cut
  rw [← stores.digests] at here ⊢
  refine ⟨_, .expired uses here (over ends number readable), ?_⟩
  rw [KvTxn.apply_put, KvTxn.apply_read, KvTxn.apply_empty]
  exact stores.setSession _ (session := .ended) fun _ _ same => by cases same

/-- The time in a row is a number that fits, so it is the one that the program has read. -/
theorem findsUser_open {token : Token} {row : Option (Option GoString)} {digits user : Bytes}
    (cut : cutByte Byte.space (row.join.getD []) = some (digits, user)) {now ends : Seconds}
    (number : ∀ ends' : Seconds, digits = Bytes.ofNat ends' → ends' < 2 ^ 64 → ends' = ends)
    (notOver : now < ends) :
    FindsUser settings (({} : KvTxn).read (ascii "sessions", Secret.digest token) row) token now
      (some user) := by
  refine ⟨rfl, ends, notOver, fun store state stores current => ?_⟩
  simp only [KvTxn.current_read, KvTxn.current_empty, _root_.true_and] at current
  subst current
  obtain ⟨value, stored, cut⟩ := row_of_cut cut
  obtain ⟨ends', here, isNumber, readable⟩ := stores.open_session stored cut
  rw [stores.digests, here, number ends' isNumber readable]

/-- The transaction of a logout. -/
theorem FindsUser.commits_logout {txn : KvTxn} {token : Token} {now : Seconds} {user : UserName}
    (finds : FindsUser settings txn token now (some user)) :
    CommitsOwn (Step settings) (Stores settings)
      (txn.write (ascii "sessions", Secret.digest token) (some []))
      (.logout token now) .loggedOut := by
  intro store state stores current
  simp only [KvTxn.current_write] at current
  obtain ⟨writes, ends, notOver, says⟩ := finds
  rw [← stores.digests]
  refine ⟨_, .logout (says store state stores current) notOver, ?_⟩
  rw [KvTxn.apply_put, KvTxn.apply_of_writes_nil writes]
  exact stores.setSession _ (session := .ended) fun _ _ same => by cases same

/-- The actions that need a tenant: those about orders. -/
def NeedsTenant (token : Token) (now : Seconds) : Action → Prop
  | .place token' _ _ now' | .read token' _ now' | .list token' _ now' =>
    token' = token ∧ now' = now
  | .clock | .login _ _ _ | .logout _ _ | .settle _ _ _ | .find _ _ | .health => False

/-- What the transaction `txn` has found out about the tenant for whom the session `token` acts at the
time `now`. If there is none, it refuses what needs one. -/
def FindsTenant (settings : Settings) (txn : KvTxn) (token : Token) (now : Seconds) :
    Option TenantName → Prop
  | some tenant => txn.writes = [] ∧
      ∀ (store : KvStore) (state : State), Stores settings store state → txn.Current store →
        state.tenantOf settings token now = some tenant
  | none => ∀ action : Action, NeedsTenant token now action →
      CommitsOwn (Step settings) (Stores settings) txn action .refused

theorem FindsUser.noTenant {txn : KvTxn} {token : Token} {now : Seconds}
    (finds : FindsUser settings txn token now none) :
    FindsTenant settings txn token now none := by
  intro action needs
  cases action <;> first | exact needs.elim | (obtain ⟨rfl, rfl⟩ := needs; exact finds _ rfl)

theorem FindsUser.tenant {txn : KvTxn} {token : Token} {now : Seconds} {user : UserName}
    (finds : FindsUser settings txn token now (some user)) (tenant : Option (Option GoString)) :
    FindsTenant settings (txn.read (ascii "tenants", user) tenant) token now tenant.join := by
  obtain ⟨writes, ends, notOver, says⟩ := finds
  cases found : tenant.join with
  | some name =>
    refine ⟨writes, fun store state stores current => ?_⟩
    simp only [KvTxn.current_read] at current
    obtain ⟨current, rfl⟩ := current
    exact State.tenantOf_eq.2
      ⟨user, ends, says store state stores current, notOver, by rw [← stores.tenant]; exact found⟩
  | none =>
    intro action needs store state stores current
    simp only [KvTxn.current_read] at current
    obtain ⟨current, rfl⟩ := current
    have here := says store state stores current
    have noTenant : settings.tenantOf user = none := by rw [← stores.tenant]; exact found
    refine ⟨state, .refused ?_, by
      rw [KvTxn.apply_read, KvTxn.apply_of_writes_nil writes]; exact stores⟩
    cases action <;> first
      | exact needs.elim
      | (obtain ⟨rfl, rfl⟩ := needs
         intro user' ends' here'
         cases here.symm.trans here'
         exact ⟨notOver, noTenant⟩)

/-! ## The transactions about an order -/

/-- The keys that the shop takes have no spaces. -/
theorem IsKey.noSpace {key : OrderKey} (isKey : IsKey key) : Byte.space ∉ key :=
  fun mem => absurd (isKey.2.2 _ mem) (by decide)

/-- The order that the two tables have for a key, from the amount and the state that were read. -/
theorem Stores.order_of {store : KvStore} {state : State} (stores : Stores settings store state)
    {tenant : TenantName} {key : OrderKey} {amount : Bytes}
    (stored : store !! (ascii "amounts/" ++ tenant, key) = some amount) :
    ∃ orderState : OrderState, state.orders !! (tenant, key) = some ⟨amount, orderState⟩ ∧
      store !! (ascii "states/" ++ tenant, key) = some orderState.text := by
  obtain ⟨orderState, isText⟩ :=
    stores.hasState (tenant := tenant) (key := key) (by rw [stored]; rfl)
  exact ⟨orderState, stores.order stored isText, isText⟩

/-- The result of the action `read`, from what its transaction has read of the order. -/
def readResult (amount text : Option Bytes) : Result :=
  match amount, orderStateOf (text.getD []) with
  | none, _ => .missing
  | some amount, some state => .order ⟨amount, state⟩
  | some _, none => .unavailable

theorem FindsTenant.commits_read {txn : KvTxn} {token : Token} {now : Seconds} {tenant : TenantName}
    (finds : FindsTenant settings txn token now (some tenant)) (key : OrderKey)
    (amount text : Option (Option GoString)) :
    CommitsOwn (Step settings) (Stores settings)
      ((txn.read (ascii "amounts/" ++ tenant, key) amount).read (ascii "states/" ++ tenant, key)
        text)
      (.read token key now) (readResult amount.join text.join) := by
  intro store state stores current
  simp only [KvTxn.current_read] at current
  obtain ⟨⟨current, rfl⟩, rfl⟩ := current
  have isTenant := finds.2 store state stores current
  refine ⟨state, ?_, by
    rw [KvTxn.apply_read, KvTxn.apply_read, KvTxn.apply_of_writes_nil finds.1]; exact stores⟩
  rw [Option.join_some, Option.join_some]
  cases stored : store !! (ascii "amounts/" ++ tenant, key) with
  | none => exact .readMissing isTenant (stores.noOrder stored)
  | some amount =>
    obtain ⟨orderState, found, isText⟩ := stores.order_of stored
    rw [isText]
    simp only [readResult, Option.getD_some, orderStateOf_text]
    exact .read isTenant found

/-- The first `PUT` of an order. -/
theorem FindsTenant.commits_place {txn : KvTxn} {token : Token} {now : Seconds} {tenant : TenantName}
    (finds : FindsTenant settings txn token now (some tenant)) (key : OrderKey) (amount : Amount)
    {seen : Option (Option GoString)} (isNew : seen.join = none) :
    CommitsOwn (Step settings) (Stores settings)
      ((((txn.read (ascii "amounts/" ++ tenant, key) seen).write
        (unsettledRow tenant key) (some [])).write
        (ascii "amounts/" ++ tenant, key) (some amount)).write
        (ascii "states/" ++ tenant, key) (some (ascii "placed")))
      (.place token key amount now) (.charge tenant) := by
  intro store state stores current
  simp only [KvTxn.current_write, KvTxn.current_read] at current
  obtain ⟨current, rfl⟩ := current
  refine ⟨_, .place (finds.2 store state stores current) (stores.noOrder isNew), ?_⟩
  rw [KvTxn.apply_put, KvTxn.apply_put, KvTxn.apply_put, KvTxn.apply_read,
    KvTxn.apply_of_writes_nil finds.1]
  exact (stores.addRow _ []).setOrder tenant key ⟨amount, .placed⟩ fun _ => by
    rw [GMap.lookup_insert]; rfl

/-- What the shop goes on with when the state of an order of `tenant` is `text`. No order has a
state other than the three: the functions of the server return `""` if their transaction has failed.
-/
def stateResult (tenant : TenantName) (text : Bytes) : Result :=
  match orderStateOf text with
  | some .placed => .charge tenant
  | some (.settled outcome) => .settled outcome
  | none => .unavailable

theorem stateResult_ne_issued (tenant : TenantName) (text : Bytes) (token : Token) :
    stateResult tenant text ≠ .issued token := by
  unfold stateResult
  split <;> exact fun h => nomatch h

/-- The result of the action `place` for an order that is there: `placedAmount` is its amount, and
`text` its state. -/
def placeResult (tenant : TenantName) (amount placedAmount text : Bytes) : Result :=
  if amount ≠ placedAmount then .conflict else stateResult tenant text

theorem placeResult_conflict {tenant : TenantName} {amount placedAmount text : Bytes}
    (differs : amount ≠ placedAmount) :
    placeResult tenant amount placedAmount text = .conflict := ite_eq_left differs

theorem placeResult_same {tenant : TenantName} {amount text : Bytes} :
    placeResult tenant amount amount text = stateResult tenant text :=
  ite_eq_right (fun h => h rfl)

/-- A `PUT` of an order that is there. -/
theorem FindsTenant.commits_placeAgain {txn : KvTxn} {token : Token} {now : Seconds}
    {tenant : TenantName} (finds : FindsTenant settings txn token now (some tenant)) (key : OrderKey)
    (amount : Amount) {seen text : Option (Option GoString)} {placedAmount : Bytes}
    (isThere : seen.join = some placedAmount) :
    CommitsOwn (Step settings) (Stores settings)
      ((txn.read (ascii "amounts/" ++ tenant, key) seen).read (ascii "states/" ++ tenant, key)
        text)
      (.place token key amount now) (placeResult tenant amount placedAmount (text.join.getD [])) := by
  intro store state stores current
  simp only [KvTxn.current_read] at current
  obtain ⟨⟨current, rfl⟩, rfl⟩ := current
  have isTenant := finds.2 store state stores current
  obtain ⟨orderState, found, isText⟩ := stores.order_of isThere
  refine ⟨state, ?_, by
    rw [KvTxn.apply_read, KvTxn.apply_read, KvTxn.apply_of_writes_nil finds.1]; exact stores⟩
  rw [isText]
  simp only [placeResult, stateResult, Option.join_some, Option.getD_some, orderStateOf_text]
  split
  · next differs => exact .placeConflict isTenant found (fun h => differs h.symm)
  · next same =>
    obtain rfl := Classical.not_not.1 same
    cases orderState with
    | placed => exact .placeAgain isTenant found
    | settled outcome => exact .placeSettled isTenant found

/-- The table `states/TENANT` says that an order is placed, so there is one that waits. -/
theorem Stores.placed_of {store : KvStore} {state : State} (stores : Stores settings store state)
    {tenant : TenantName} {key : OrderKey}
    (waits : (store !! (ascii "states/" ++ tenant, key)).getD [] = ascii "placed") :
    ∃ amount : Amount, state.orders !! (tenant, key) = some ⟨amount, .placed⟩ := by
  rw [stores.state] at waits
  cases found : state.orders !! (tenant, key) with
  | none => rw [found] at waits; cases waits
  | some order =>
    rw [found] at waits
    obtain ⟨amount, orderState⟩ := order
    have h := orderStateOf_text orderState
    rw [show orderState.text = ascii "placed" from waits] at h
    cases h
    exact ⟨amount, rfl⟩

/-- The transaction that settles an order which waits for its outcome. It removes the order from
`unsettled`. -/
theorem commits_settle {tenant : TenantName} {key : OrderKey} (noSpace : Byte.space ∉ key)
    {outcome : Outcome} {text : Option (Option GoString)}
    (waits : text.join.getD [] = ascii "placed") :
    CommitsOwn (Step settings) (Stores settings)
      (((({} : KvTxn).read (ascii "states/" ++ tenant, key) text).write
        (ascii "states/" ++ tenant, key) (some outcome.text)).write (unsettledRow tenant key) none)
      (.settle tenant key outcome) (.settled outcome) := by
  intro store state stores current
  simp only [KvTxn.current_write, KvTxn.current_read, KvTxn.current_empty,
    _root_.true_and] at current
  subst current
  obtain ⟨amount, found⟩ := stores.placed_of waits
  refine ⟨_, .settle found, ?_⟩
  rw [KvTxn.apply_delete, KvTxn.apply_put, KvTxn.apply_read, KvTxn.apply_empty]
  refine (stores.settleOrder found outcome).deleteRow noSpace fun _ here => ?_
  rw [GMap.lookup_insert] at here
  cases here

theorem stateResult_text (tenant : TenantName) (outcome : Outcome) :
    stateResult tenant outcome.text = .settled outcome := by
  cases outcome <;> rfl

theorem stateResult_of_ne {tenant : TenantName} {text : Bytes} (notPlaced : text ≠ ascii "placed")
    (notPaid : text ≠ ascii "paid") (notDeclined : text ≠ ascii "declined") :
    stateResult tenant text = .unavailable := by
  unfold stateResult
  rw [orderStateOf_of_ne notPlaced notPaid notDeclined]

theorem stateResult_cases {tenant : TenantName} {text : Bytes} (notPlaced : text ≠ ascii "placed") :
    (∃ outcome : Outcome, stateResult tenant text = .settled outcome) ∨
      stateResult tenant text = .unavailable := by
  by_cases isPaid : text = ascii "paid"
  · subst isPaid; exact .inl ⟨.paid, rfl⟩
  by_cases isDeclined : text = ascii "declined"
  · subst isDeclined; exact .inl ⟨.declined, rfl⟩
  · exact .inr (stateResult_of_ne notPlaced isPaid isDeclined)

/-- Another request, or a job, has settled the order before. -/
theorem commits_settleAgain {tenant : TenantName} {key : OrderKey} {outcome : Outcome}
    {text : Option (Option GoString)} (settled : text.join.getD [] ≠ ascii "placed") :
    CommitsOwn (Step settings) (Stores settings)
      (({} : KvTxn).read (ascii "states/" ++ tenant, key) text) (.settle tenant key outcome)
      (stateResult tenant (text.join.getD [])) := by
  intro store state stores current
  simp only [KvTxn.current_read, KvTxn.current_empty, _root_.true_and] at current
  subst current
  refine ⟨state, ?_, by simpa using stores⟩
  rw [Option.join_some, stores.state] at settled ⊢
  cases found : state.orders !! (tenant, key) with
  | none => exact .unavailable
  | some order =>
    rw [found] at settled
    obtain ⟨amount, _ | outcome⟩ := order
    · exact absurd rfl settled
    · simp only [stateResult, Option.map_some, Option.getD_some, orderStateOf_text]
      exact .settleAgain found

/-! ## The transaction that a job begins with -/

/-- A job finds an order that waits. -/
theorem commits_find {tenant : TenantName} {key : OrderKey}
    {amount text : Option (Option GoString)} (waits : text.join.getD [] = ascii "placed") :
    CommitsOwn (Step settings) (Stores settings)
      ((({} : KvTxn).read (ascii "amounts/" ++ tenant, key) amount).read
        (ascii "states/" ++ tenant, key) text)
      (.find tenant key) (.order ⟨amount.join.getD [], .placed⟩) := by
  intro store state stores current
  simp only [KvTxn.current_read, KvTxn.current_empty, _root_.true_and] at current
  obtain ⟨rfl, rfl⟩ := current
  obtain ⟨placedAmount, found⟩ := stores.placed_of waits
  refine ⟨state, ?_, by simpa using stores⟩
  rw [Option.join_some, stores.amount, found]
  exact .find found

/-- A job finds that the order does not wait. It removes the order from `unsettled`. Then the job is
over, so the result does not matter: the proof takes `unavailable`, which the model permits always.
-/
theorem commits_findOther {tenant : TenantName} {key : OrderKey} (noSpace : Byte.space ∉ key)
    {amount text : Option (Option GoString)} (waitsNot : text.join.getD [] ≠ ascii "placed") :
    CommitsOwn (Step settings) (Stores settings)
      (((({} : KvTxn).read (ascii "amounts/" ++ tenant, key) amount).read
        (ascii "states/" ++ tenant, key) text).write (unsettledRow tenant key) none)
      (.find tenant key) .unavailable := by
  intro store state stores current
  simp only [KvTxn.current_write, KvTxn.current_read, KvTxn.current_empty,
    _root_.true_and] at current
  obtain ⟨rfl, rfl⟩ := current
  refine ⟨state, .unavailable, ?_⟩
  rw [KvTxn.apply_delete, KvTxn.apply_read, KvTxn.apply_read, KvTxn.apply_empty]
  refine stores.deleteRow noSpace fun placedAmount here => waitsNot ?_
  rw [Option.join_some, stores.state, here]
  rfl

end Wandler.Shop
