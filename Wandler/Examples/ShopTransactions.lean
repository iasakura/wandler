/-
The transactions of examples/shop/shop.go, as actions of the model of `Wandler/Examples/Shop.lean`.

For each transaction there is a theorem that it commits an action (`CommitsOwn`): if what it has
read is still so in the database when it commits, the model permits the action then, with the result
that the server goes on with, and the database holds the state after it. The proofs are in plain
Lean.
-/
module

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

/-- The transaction of a login that the password does not open. `expected` is the password that it
has read. -/
theorem commits_loginRefused {user : UserName} {password : Password}
    {expected : Option (Option GoString)} (wrong : expected.join ≠ some password) :
    CommitsOwn (Step settings) (Stores settings)
      (({} : KvTxn).read (ascii "passwords", user) expected) (.login user password) .refused := by
  intro store state stores current
  simp only [KvTxn.current_read, KvTxn.current_empty, _root_.true_and] at current
  subst current
  refine ⟨state, .refused fun right => wrong ?_, by simpa using stores⟩
  rw [Option.join_some, stores.password]; exact right

theorem commits_login {user : UserName} {password : Password} {token : Token}
    {expected used : Option (Option GoString)} (right : expected.join = some password)
    (unused : used.join = none) :
    CommitsOwn (Step settings) (Stores settings)
      (((({} : KvTxn).read (ascii "passwords", user) expected).read (ascii "sessions", token)
        used).write (ascii "sessions", token) (some (ascii "+" ++ user)))
      (.login user password) (.issued token) := by
  intro store state stores current
  simp only [KvTxn.current_write, KvTxn.current_read, KvTxn.current_empty,
    _root_.true_and] at current
  obtain ⟨rfl, rfl⟩ := current
  have isRight : settings.passwordOf user = some password := by
    rw [← stores.password]; exact right
  have isUnused : state.sessions !! token = none := by
    have h := stores.session token
    rw [show store !! (ascii "sessions", token) = none from unused] at h
    exact Option.map_eq_none_iff.1 h.symm
  refine ⟨_, .login isRight isUnused, ?_⟩
  rw [KvTxn.apply_put, KvTxn.apply_read, KvTxn.apply_read, KvTxn.apply_empty]
  exact stores.setSession token (.of user)

/-- What the session of a token in the database says in the model: with a name there, the user with
this name has the session, and with nothing there, nobody has. -/
theorem Stores.session_of {store : KvStore} {state : State} (stores : Stores settings store state)
    {token : Token} {value : Bytes} (stored : store !! (ascii "sessions", token) = some value)
    (isOpen : value ≠ []) : state.sessions !! token = some (.of (value.drop 1)) := by
  rw [stores.sessions, stored]
  cases value with
  | nil => exact absurd rfl isOpen
  | cons _ _ => rfl

theorem Stores.no_session {store : KvStore} {state : State} (stores : Stores settings store state)
    {token : Token} (closed : (store !! (ascii "sessions", token)).getD [] = []) (user : UserName) :
    state.sessions !! token ≠ some (.of user) := by
  intro found
  rw [stores.session, found] at closed
  cases closed

theorem commits_logoutRefused {token : Token} {session : Option (Option GoString)}
    (closed : session.join.getD [] = []) :
    CommitsOwn (Step settings) (Stores settings)
      (({} : KvTxn).read (ascii "sessions", token) session) (.logout token) .refused := by
  intro store state stores current
  simp only [KvTxn.current_read, KvTxn.current_empty, _root_.true_and] at current
  subst current
  exact ⟨state, .refused (stores.no_session closed), by simpa using stores⟩

theorem commits_logout {token : Token} {session : Option (Option GoString)} {value : Bytes}
    (found : session.join = some value) (isOpen : value ≠ []) :
    CommitsOwn (Step settings) (Stores settings)
      ((({} : KvTxn).read (ascii "sessions", token) session).write (ascii "sessions", token)
        (some []))
      (.logout token) .loggedOut := by
  intro store state stores current
  simp only [KvTxn.current_write, KvTxn.current_read, KvTxn.current_empty,
    _root_.true_and] at current
  subst current
  refine ⟨_, .logout (stores.session_of found isOpen), ?_⟩
  rw [KvTxn.apply_put, KvTxn.apply_read, KvTxn.apply_empty]
  exact stores.setSession token .ended

/-! ## The tenant of a session -/

/-- The transaction `txn` has written nothing, and has read that `tenant` is the tenant of the user
who has the session `token`, if there is one. -/
structure ReadsTenant (settings : Settings) (txn : KvTxn) (token : Token)
    (tenant : Option TenantName) : Prop where
  writes : txn.writes = []
  says : ∀ (store : KvStore) (state : State), Stores settings store state → txn.Current store →
    state.tenantOf settings token = tenant

theorem readsTenant_closed {token : Token} {session : Option (Option GoString)}
    (closed : session.join.getD [] = []) :
    ReadsTenant settings (({} : KvTxn).read (ascii "sessions", token) session) token none := by
  refine ⟨rfl, fun store state stores current => ?_⟩
  simp only [KvTxn.current_read, KvTxn.current_empty, _root_.true_and] at current
  subst current
  have noUser := stores.no_session closed
  unfold State.tenantOf
  split
  · next user found => exact absurd found (noUser user)
  · rfl

theorem readsTenant_open {token : Token} {session tenant : Option (Option GoString)}
    {value : Bytes} (found : session.join = some value) (isOpen : value ≠ []) :
    ReadsTenant settings
      ((({} : KvTxn).read (ascii "sessions", token) session).read
        (ascii "tenants", value.drop 1) tenant) token tenant.join := by
  refine ⟨rfl, fun store state stores current => ?_⟩
  simp only [KvTxn.current_read, KvTxn.current_empty, _root_.true_and] at current
  obtain ⟨rfl, rfl⟩ := current
  unfold State.tenantOf
  rw [stores.session_of found isOpen, Option.join_some, stores.tenant]

/-- A transaction that has only read, to refuse an action. -/
theorem ReadsTenant.commits_refused {txn : KvTxn} {token : Token}
    (reads : ReadsTenant settings txn token none) {action : Action}
    (needs : ∀ state : State, state.tenantOf settings token = none →
      Refuses settings state action) :
    CommitsOwn (Step settings) (Stores settings) txn action .refused := by
  intro store state stores current
  exact ⟨state, .refused (needs state (reads.says store state stores current)),
    by rw [KvTxn.apply_of_writes_nil reads.writes]; exact stores⟩

/-! ## The transactions about an order -/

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

theorem ReadsTenant.commits_read {txn : KvTxn} {token : Token} {tenant : TenantName}
    (reads : ReadsTenant settings txn token (some tenant)) (key : OrderKey)
    (amount text : Option (Option GoString)) :
    CommitsOwn (Step settings) (Stores settings)
      ((txn.read (ascii "amounts/" ++ tenant, key) amount).read (ascii "states/" ++ tenant, key)
        text)
      (.read token key) (readResult amount.join text.join) := by
  intro store state stores current
  simp only [KvTxn.current_read] at current
  obtain ⟨⟨current, rfl⟩, rfl⟩ := current
  have isTenant := reads.says store state stores current
  refine ⟨state, ?_, by
    rw [KvTxn.apply_read, KvTxn.apply_read, KvTxn.apply_of_writes_nil reads.writes]; exact stores⟩
  rw [Option.join_some, Option.join_some]
  cases stored : store !! (ascii "amounts/" ++ tenant, key) with
  | none => exact .readMissing isTenant (stores.noOrder stored)
  | some amount =>
    obtain ⟨orderState, found, isText⟩ := stores.order_of stored
    rw [isText]
    simp only [readResult, Option.getD_some, orderStateOf_text]
    exact .read isTenant found

/-- The first `PUT` of an order. -/
theorem ReadsTenant.commits_place {txn : KvTxn} {token : Token} {tenant : TenantName}
    (reads : ReadsTenant settings txn token (some tenant)) (key : OrderKey) (amount : Amount)
    {seen : Option (Option GoString)} (isNew : seen.join = none) :
    CommitsOwn (Step settings) (Stores settings)
      (((txn.read (ascii "amounts/" ++ tenant, key) seen).write
        (ascii "amounts/" ++ tenant, key) (some amount)).write
        (ascii "states/" ++ tenant, key) (some (ascii "placed")))
      (.place token key amount) (.charge tenant) := by
  intro store state stores current
  simp only [KvTxn.current_write, KvTxn.current_read] at current
  obtain ⟨current, rfl⟩ := current
  refine ⟨_, .place (reads.says store state stores current) (stores.noOrder isNew), ?_⟩
  rw [KvTxn.apply_put, KvTxn.apply_put, KvTxn.apply_read, KvTxn.apply_of_writes_nil reads.writes]
  exact stores.setOrder tenant key ⟨amount, .placed⟩

/-- The result of the action `place` for an order that is there: `placedAmount` is its amount, and
`text` its state. -/
def placeResult (tenant : TenantName) (amount placedAmount text : Bytes) : Result :=
  if amount ≠ placedAmount then .conflict
  else match orderStateOf text with
    | some .placed => .charge tenant
    | some (.settled outcome) => .settled outcome
    | none => .unavailable

theorem placeResult_conflict {tenant : TenantName} {amount placedAmount text : Bytes}
    (differs : amount ≠ placedAmount) :
    placeResult tenant amount placedAmount text = .conflict := ite_eq_left differs

theorem placeResult_placed {tenant : TenantName} {amount : Bytes} :
    placeResult tenant amount amount (ascii "placed") = .charge tenant :=
  ite_eq_right (fun h => h rfl)

/-- A `PUT` of an order that is there. -/
theorem ReadsTenant.commits_placeAgain {txn : KvTxn} {token : Token} {tenant : TenantName}
    (reads : ReadsTenant settings txn token (some tenant)) (key : OrderKey) (amount : Amount)
    {seen text : Option (Option GoString)} {placedAmount : Bytes}
    (isThere : seen.join = some placedAmount) :
    CommitsOwn (Step settings) (Stores settings)
      ((txn.read (ascii "amounts/" ++ tenant, key) seen).read (ascii "states/" ++ tenant, key)
        text)
      (.place token key amount) (placeResult tenant amount placedAmount (text.join.getD [])) := by
  intro store state stores current
  simp only [KvTxn.current_read] at current
  obtain ⟨⟨current, rfl⟩, rfl⟩ := current
  have isTenant := reads.says store state stores current
  obtain ⟨orderState, found, isText⟩ := stores.order_of isThere
  refine ⟨state, ?_, by
    rw [KvTxn.apply_read, KvTxn.apply_read, KvTxn.apply_of_writes_nil reads.writes]; exact stores⟩
  rw [isText]
  simp only [placeResult, Option.join_some, Option.getD_some, orderStateOf_text]
  split
  · next differs => exact .placeConflict isTenant found (fun h => differs h.symm)
  · next same =>
    obtain rfl := Classical.not_not.1 same
    cases orderState with
    | placed => exact .placeAgain isTenant found
    | settled outcome => exact .placeSettled isTenant found

/-- The result of the action `settle`, from the state that its transaction has read, which is not
`placed`. -/
def settledResult (text : Bytes) : Result :=
  match orderStateOf text with
  | some (.settled outcome) => .settled outcome
  | _ => .unavailable

theorem placeResult_settled {tenant : TenantName} {amount text : Bytes}
    (settled : text ≠ ascii "placed") :
    placeResult tenant amount amount text = settledResult text := by
  unfold placeResult settledResult
  rw [ite_eq_right (fun h => h rfl)]
  cases h : orderStateOf text with
  | none => rfl
  | some state =>
    cases state with
    | settled _ => rfl
    | placed =>
      unfold orderStateOf at h
      rw [ite_eq_right settled] at h
      split at h
      · cases h
      · split at h <;> cases h

/-- The transaction that settles an order which waits for its outcome. -/
theorem commits_settle {tenant : TenantName} {key : OrderKey} {outcome : Outcome}
    {text : Option (Option GoString)} (waits : text.join.getD [] = ascii "placed") :
    CommitsOwn (Step settings) (Stores settings)
      ((({} : KvTxn).read (ascii "states/" ++ tenant, key) text).write
        (ascii "states/" ++ tenant, key) (some outcome.text))
      (.settle tenant key outcome) (.settled outcome) := by
  intro store state stores current
  simp only [KvTxn.current_write, KvTxn.current_read, KvTxn.current_empty,
    _root_.true_and] at current
  subst current
  rw [Option.join_some, stores.state] at waits
  cases found : state.orders !! (tenant, key) with
  | none => rw [found] at waits; cases waits
  | some order =>
    rw [found] at waits
    obtain ⟨amount, orderState⟩ := order
    obtain rfl : orderState = .placed := by
      have h := orderStateOf_text orderState
      rw [show orderState.text = ascii "placed" from waits] at h
      exact (Option.some.inj h).symm
    refine ⟨_, .settle found, ?_⟩
    rw [KvTxn.apply_put, KvTxn.apply_read, KvTxn.apply_empty]
    exact stores.settleOrder found outcome

theorem settledResult_text (outcome : Outcome) : settledResult outcome.text = .settled outcome := by
  cases outcome <;> rfl

theorem settledResult_of_ne {text : Bytes} (notPaid : text ≠ ascii "paid")
    (notDeclined : text ≠ ascii "declined") : settledResult text = .unavailable := by
  unfold settledResult orderStateOf
  rw [ite_eq_right notPaid, ite_eq_right notDeclined]
  split
  · next h => split at h <;> cases h
  · rfl

theorem settledResult_cases (text : Bytes) :
    (∃ outcome : Outcome, settledResult text = .settled outcome) ∨
      settledResult text = .unavailable := by
  unfold settledResult
  split
  · next outcome _ => exact .inl ⟨outcome, rfl⟩
  · exact .inr rfl

theorem settledResult_ne_issued (text : Bytes) (token : Token) :
    settledResult text ≠ .issued token := by
  rcases settledResult_cases text with ⟨outcome, h⟩ | h <;> rw [h] <;> exact fun h => nomatch h

/-- Another request has settled the order before. -/
theorem commits_settleAgain {tenant : TenantName} {key : OrderKey} {outcome : Outcome}
    {text : Option (Option GoString)} (settled : text.join.getD [] ≠ ascii "placed") :
    CommitsOwn (Step settings) (Stores settings)
      (({} : KvTxn).read (ascii "states/" ++ tenant, key) text) (.settle tenant key outcome)
      (settledResult (text.join.getD [])) := by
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
    · simp only [settledResult, Option.map_some, Option.getD_some, orderStateOf_text]
      exact .settleAgain found

end Wandler.Shop
