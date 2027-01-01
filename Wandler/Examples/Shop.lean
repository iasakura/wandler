/-
The model of an example application: a shop that several tenants share, with orders that another
server, the payment provider, is asked to charge.

    POST /login/USER     the body is the password; the response sets the cookie `token`
    POST /logout         ends the session
    PUT  /orders/KEY     places the order KEY; the body is the amount
    GET  /orders/KEY     the state of the order and its amount
    GET  /healthz        200 or 503: whether a load balancer should send requests here

A user belongs to a tenant, and sees the orders of that tenant only. The client chooses KEY. If it
gets no answer, or `pending`, it sends the same `PUT` again: the same key is the same order, which
has one amount and is settled once.

A `PUT` takes up to three steps: it places the order, asks the provider, and settles the order with
the provider's answer. Each step is atomic, and other requests act between them. If the server stops
in between, the order stays placed, and a later `PUT` with the same key goes on with it.

This file is the whole model, and has no proofs. What clients and the provider can rely on is stated
in `Wandler/Examples/ShopHistory.lean`.
-/
module

public import Perennial.Std.GMap
public import Wandler.App.Calls
public import Wandler.App.Routes
public import Wandler.Http.Request

@[expose] public section

noncomputable section

namespace Wandler.Shop

open Perennial

abbrev UserName : Type := Bytes
abbrev Password : Type := Bytes
abbrev Token : Type := Bytes
abbrev TenantName : Type := Bytes
abbrev OrderKey : Type := Bytes
abbrev Amount : Type := Bytes

/-! ## The state -/

inductive Session where
  | of (user : UserName)
  /-- The user logged out. The shop keeps the token, so that it does not issue it again. -/
  | ended

inductive Outcome where
  | paid
  | declined

inductive OrderState where
  /-- The shop does not know what the provider did with the order, if it was asked at all. -/
  | placed
  | settled (outcome : Outcome)

structure Order where
  amount : Amount
  state : OrderState

/-- What requests change. A token that `sessions` does not have was never issued. -/
structure State where
  sessions : GMap Token Session := ∅
  orders : GMap (TenantName × OrderKey) Order := ∅

/-- What no request changes. -/
structure Settings where
  /-- Those who have no password cannot log in. -/
  passwordOf : UserName → Option Password
  tenantOf : UserName → Option TenantName

/-- The tenant of the user who has the session `token`, if there is one. -/
def State.tenantOf (settings : Settings) (state : State) (token : Token) : Option TenantName :=
  match state.sessions !! token with
  | some (.of user) => settings.tenantOf user
  | _ => none

/-! ## The actions -/

inductive Action where
  | login (user : UserName) (password : Password)
  | logout (token : Token)
  | place (token : Token) (key : OrderKey) (amount : Amount)
  /-- The provider has said that the order `key` of `tenant` is `outcome`. -/
  | settle (tenant : TenantName) (key : OrderKey) (outcome : Outcome)
  | read (token : Token) (key : OrderKey)
  /-- A load balancer asks whether to send requests here. -/
  | health

inductive Result where
  | issued (token : Token)
  | loggedOut
  /-- The order is placed and not settled: ask the provider. It is an order of `tenant`. -/
  | charge (tenant : TenantName)
  | settled (outcome : Outcome)
  /-- There is an order with this key and another amount. -/
  | conflict
  | order (order : Order)
  | missing
  | refused
  | healthy
  /-- The database has failed, or the server is about to end. -/
  | unavailable

/-- Who may not do what: the reasons for the result `refused`. -/
def Refuses (settings : Settings) (state : State) : Action → Prop
  | .login user password => settings.passwordOf user ≠ some password
  | .logout token => ∀ user : UserName, state.sessions !! token ≠ some (.of user)
  | .place token _ _ | .read token _ => state.tenantOf settings token = none
  | .settle _ _ _ | .health => False

/-- What the actions do in the state `state`. Two results are for the server to choose: which token
`login` issues, of those that were never issued, and when an action is `unavailable`. So `health` may
have either of its results at any time. -/
inductive Step (settings : Settings) (state : State) :
    (action : Action) → (result : Result) → (stateAfter : State) → Prop
  | login {user : UserName} {password : Password} {token : Token} :
      settings.passwordOf user = some password → state.sessions !! token = none →
      Step settings state (.login user password) (.issued token)
        { state with sessions := <[token := .of user]> state.sessions }
  | logout {token : Token} {user : UserName} :
      state.sessions !! token = some (.of user) →
      Step settings state (.logout token) .loggedOut
        { state with sessions := <[token := .ended]> state.sessions }
  /-- The first `PUT` with this key. -/
  | place {token : Token} {key : OrderKey} {amount : Amount} {tenant : TenantName} :
      state.tenantOf settings token = some tenant → state.orders !! (tenant, key) = none →
      Step settings state (.place token key amount) (.charge tenant)
        { state with orders := <[(tenant, key) := ⟨amount, .placed⟩]> state.orders }
  /-- The same `PUT` again, before the order is settled. -/
  | placeAgain {token : Token} {key : OrderKey} {amount : Amount} {tenant : TenantName} :
      state.tenantOf settings token = some tenant →
      state.orders !! (tenant, key) = some ⟨amount, .placed⟩ →
      Step settings state (.place token key amount) (.charge tenant) state
  | placeSettled {token : Token} {key : OrderKey} {amount : Amount} {tenant : TenantName}
      {outcome : Outcome} :
      state.tenantOf settings token = some tenant →
      state.orders !! (tenant, key) = some ⟨amount, .settled outcome⟩ →
      Step settings state (.place token key amount) (.settled outcome) state
  | placeConflict {token : Token} {key : OrderKey} {amount : Amount} {tenant : TenantName}
      {order : Order} :
      state.tenantOf settings token = some tenant →
      state.orders !! (tenant, key) = some order → order.amount ≠ amount →
      Step settings state (.place token key amount) .conflict state
  | settle {tenant : TenantName} {key : OrderKey} {amount : Amount} {outcome : Outcome} :
      state.orders !! (tenant, key) = some ⟨amount, .placed⟩ →
      Step settings state (.settle tenant key outcome) (.settled outcome)
        { state with orders := <[(tenant, key) := ⟨amount, .settled outcome⟩]> state.orders }
  /-- Another request has settled the order. Its `outcome` stays, whatever the `other` is. -/
  | settleAgain {tenant : TenantName} {key : OrderKey} {amount : Amount}
      {outcome other : Outcome} :
      state.orders !! (tenant, key) = some ⟨amount, .settled outcome⟩ →
      Step settings state (.settle tenant key other) (.settled outcome) state
  | read {token : Token} {key : OrderKey} {tenant : TenantName} {order : Order} :
      state.tenantOf settings token = some tenant → state.orders !! (tenant, key) = some order →
      Step settings state (.read token key) (.order order) state
  | readMissing {token : Token} {key : OrderKey} {tenant : TenantName} :
      state.tenantOf settings token = some tenant → state.orders !! (tenant, key) = none →
      Step settings state (.read token key) .missing state
  | health : Step settings state .health .healthy state
  | refused {action : Action} :
      Refuses settings state action → Step settings state action .refused state
  | unavailable {action : Action} : Step settings state action .unavailable state

/-! ## The provider -/

def Outcome.text : Outcome → Bytes
  | .paid => ascii "paid"
  | .declined => ascii "declined"

/-- The line that says it, from the provider to the shop and from the shop to the client. -/
def Outcome.line (outcome : Outcome) : Bytes := outcome.text ++ ascii "\n"

/-- What the provider has said, if the shop understands it. -/
def outcomeOf (answer : Bytes) : Option Outcome :=
  if answer = Outcome.paid.line then some .paid
  else if answer = Outcome.declined.line then some .declined
  else none

/-- To ask the provider for the order `key` of `tenant` is to send it the line
`charge TENANT KEY AMOUNT`, at the address `provider`. However often it gets the line, it should
charge the order once. -/
def chargeCall (provider : Bytes) (tenant : TenantName) (key : OrderKey) (amount : Amount) :
    Call where
  address := provider
  message := ascii "charge " ++ tenant ++ ascii " " ++ key ++ ascii " " ++ amount ++ ascii "\n"

/-! ## The responses -/

/-- The cookie that a login sets. -/
def sessionCookie (token : Token) : Field :=
  ⟨ascii "set-cookie", ascii "token=" ++ token ++ ascii "; Path=/; HttpOnly; SameSite=Strict"⟩

def OrderState.text : OrderState → Bytes
  | .placed => ascii "placed"
  | .settled outcome => outcome.text

/-- What a `GET` shows of an order, `STATE AMOUNT`. -/
def Order.line (order : Order) : Bytes :=
  order.state.text ++ ascii " " ++ order.amount ++ ascii "\n"

/-- The response to a request whose last action had this result. -/
def Result.response : Result → Response
  | .issued token =>
    { status := 200, fields := [sessionCookie token], body := ascii "Logged in\n" }
  | .loggedOut => { status := 200, body := ascii "Logged out\n" }
  | .charge _ => { status := 202, body := ascii "pending\n" }
  | .settled .paid => { status := 200, body := Outcome.paid.line }
  | .settled .declined => { status := 402, body := Outcome.declined.line }
  | .conflict => { status := 409, body := ascii "Conflict\n" }
  | .order found => { status := 200, body := found.line }
  | .missing => { status := 404, body := ascii "Not Found\n" }
  | .refused => { status := 403, body := ascii "Forbidden\n" }
  | .healthy => { status := 200, body := ascii "OK\n" }
  | .unavailable => { status := 503, body := ascii "Service Unavailable\n" }

def badRequest : Response := { status := 400, body := ascii "Bad Request\n" }

/-! ## What a request does -/

def tokenOf (request : Request) : Token := request.cookie (ascii "token")

/-- 1 to 64 letters, digits, `-` and `_`. -/
def IsKey (key : OrderKey) : Prop :=
  1 ≤ key.length ∧ key.length ≤ 64 ∧
    ∀ byte ∈ key, Byte.isAlpha byte ∨ Byte.isDigit byte ∨ byte ∈ ascii "-_"

/-- 1 to 18 digits. -/
def IsAmount (amount : Amount) : Prop :=
  1 ≤ amount.length ∧ amount.length ≤ 18 ∧ ∀ byte ∈ amount, Byte.isDigit byte

instance (key : OrderKey) : Decidable (IsKey key) := by unfold IsKey; infer_instance
instance (amount : Amount) : Decidable (IsAmount amount) := by unfold IsAmount; infer_instance

/-- Its actions are those of the shop itself, and the parts of a call to the provider. -/
abbrev ShopProcedure : Type := Procedure (CallAction Action) (CallResult Result)

/-- Act once, and go on with the result. -/
def act (action : Action) (next : Result → ShopProcedure) : ShopProcedure :=
  .perform (.own action) fun
    | .own result => next result
    | _ => .respond Result.unavailable.response

/-- Act once, and answer with the result. -/
def actOnce (action : Action) : ShopProcedure := act action fun result => .respond result.response

/-- The third step of a `PUT`, with the answer of the provider. Without one that the shop understands,
the order stays placed. -/
def settleProcedure (tenant : TenantName) (key : OrderKey) (answer : Option Bytes) : ShopProcedure :=
  match answer.bind outcomeOf with
  | some outcome => actOnce (.settle tenant key outcome)
  | none => .respond (Result.charge tenant).response

/-- A `PUT`: place the order, ask the provider, settle the order. -/
def placeProcedure (provider : Bytes) (token : Token) (key : OrderKey) (amount : Amount) :
    ShopProcedure :=
  act (.place token key amount) fun
    | .charge tenant => .ask (chargeCall provider tenant key amount) (settleProcedure tenant key)
    | result => .respond result.response

/-- A request without a token does nothing. -/
def withToken (request : Request) (procedure : Token → ShopProcedure) : ShopProcedure :=
  if tokenOf request = [] then .respond Result.refused.response else procedure (tokenOf request)

/-- The routes of the shop, and what each does. -/
def routes (provider : Bytes) :
    List (Route (RouteProcedure (CallAction Action) (CallResult Result))) :=
  [ { method := ascii "POST"
      pattern := [.constant (ascii "login"), .named (ascii "user")]
      handler := fun request values =>
        actOnce (.login (segmentOf values (ascii "user")) request.body) },
    { method := ascii "POST"
      pattern := [.constant (ascii "logout")]
      handler := fun request _ => withToken request fun token => actOnce (.logout token) },
    { method := ascii "PUT"
      pattern := [.constant (ascii "orders"), .named (ascii "key")]
      handler := fun request values => withToken request fun token =>
        let key := segmentOf values (ascii "key")
        if IsKey key ∧ IsAmount request.body then placeProcedure provider token key request.body
        else .respond badRequest },
    { method := ascii "GET"
      pattern := [.constant (ascii "orders"), .named (ascii "key")]
      handler := fun request values => withToken request fun token =>
        let key := segmentOf values (ascii "key")
        if IsKey key then actOnce (.read token key) else .respond badRequest },
    { method := ascii "GET"
      pattern := [.constant (ascii "healthz")]
      handler := fun _ _ => actOnce .health } ]

/-- The shop, which asks the payment provider at the address `provider`. At first it is in the state
`initial`, without sessions and orders if nothing else is said. -/
abbrev app (settings : Settings) (provider : Bytes) (initial : State := {}) : App :=
  App.withCalls initial (Step settings) (routedProcedure (routes provider))

end Wandler.Shop
