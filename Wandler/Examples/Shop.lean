/-
The model of an example application: a shop that several tenants share, with orders that another
server, the payment provider, is asked to charge.

    POST /login/USER     the body is the password; the response sets the cookie `token`
    POST /logout         ends the session
    PUT  /orders/KEY     places the order KEY; the body is the amount
    GET  /orders/KEY     the state of the order and its amount
    GET  /orders?after=KEY&limit=N     the first N orders after KEY, in the order of their keys
    GET  /healthz        200 or 503: whether a load balancer should send requests here

A user belongs to a tenant, and sees the orders of that tenant only. The client chooses KEY. If it
gets no answer, or `pending`, it sends the same `PUT` again: the same key is the same order, which
has one amount and is settled once.

A `PUT` takes up to three steps: it places the order, asks the provider, and settles the order with
the provider's answer. Each step is atomic, and others act between them. If the server stops in
between, or the provider does not answer, the order stays placed. Then the shop goes on with it: for
each order there is a job, which a server may start at any time and as often as it likes, without a
request. A job finds out whether the order is placed and not settled, and if so it does what is left
of the `PUT`: it asks the provider, with the same request, and settles the order. A later `PUT` with
the same key does this too.

A list of orders comes page by page. To read all orders, a client asks for a page, and then for the
orders after the last key of that page, until a page has fewer orders than it has asked for.

A session ends with a logout, or with time. A login says when the session will be over, by the clock of
the node that handles it, and every node compares that with its own clock. The clocks may disagree, be
wrong and go back: the model promises nothing of them. So that all nodes agree in the end, the first
node that finds a session over ends it for all. Each answer says in the field `shop-time` what the
clock of the node showed.

This file is the whole model, and has no proofs. What clients and the provider can rely on is stated
in `Wandler/Examples/ShopHistory.lean`.
-/
module

public import Perennial.Std.GMap
public import Wandler.App.AskHttp
public import Wandler.App.Jobs
public import Wandler.App.Routes
public import Wandler.Http.Request
public import Wandler.Json.Read

@[expose] public section

noncomputable section

namespace Wandler.Shop

open Perennial

abbrev UserName : Type := Bytes
abbrev Password : Type := Bytes
abbrev Token : Type := Bytes
/-- What the shop keeps instead of a token. -/
abbrev Digest : Type := Bytes
abbrev TenantName : Type := Bytes
abbrev OrderKey : Type := Bytes
abbrev Amount : Type := Bytes

/-- A time, as the clock of a node shows it: the seconds since the start of 1970. -/
abbrev Seconds : Type := Nat

/-! ## The state -/

inductive Session where
  /-- `user` has logged in. The session is over for a node whose clock shows `ends` or later. -/
  | of (user : UserName) (ends : Seconds)
  /-- The user logged out, or some node found that the session was over. The shop keeps the digest
  of the token, so that it does not issue the token again. -/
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

/-- What requests and jobs change. A session is found by the digest of its token. A token whose
digest `sessions` does not have was never issued. -/
structure State where
  sessions : GMap Digest Session := ∅
  orders : GMap (TenantName × OrderKey) Order := ∅

/-- What nobody changes. -/
structure Settings where
  /-- Whether `password` is right for `user`: only then a login gives a token. The model does not say
  what the shop keeps to know it. -/
  accepts : (user : UserName) → (password : Password) → Prop
  tenantOf : UserName → Option TenantName
  /-- The model does not say that two tokens have two digests. If two have the same, the shop takes
  one for the other. -/
  digest : Token → Digest
  /-- How long a session lasts, in seconds. -/
  lifetime : Nat

/-- The tenant of the user who has the session `token`, if there is one that is not over at the time
`now`. -/
def State.tenantOf (settings : Settings) (state : State) (token : Token) (now : Seconds) :
    Option TenantName :=
  match state.sessions !! settings.digest token with
  | some (.of user ends) => if now < ends then settings.tenantOf user else none
  | _ => none

/-- Some orders of a tenant: the first `limit` of those whose keys come after `after`. The order of
the keys is that of their bytes, as in a dictionary: `<` on lists of bytes. No key comes before
`[]`. -/
structure Page where
  after : OrderKey
  limit : Nat

/-- `rows` are the orders of `tenant` that `page` asks for, each with its key. -/
structure State.IsPage (state : State) (tenant : TenantName) (page : Page)
    (rows : List (OrderKey × Order)) : Prop where
  /-- Each row is an order of the tenant as it is now. -/
  isHere : ∀ (key : OrderKey) (order : Order), (key, order) ∈ rows →
    state.orders !! (tenant, key) = some order ∧ page.after < key
  /-- The rows are in the order of their keys, each key once. -/
  inOrder : rows.Pairwise fun row later => row.1 < later.1
  atMost : rows.length ≤ page.limit
  /-- An order after `page.after` is only left out if there are `page.limit` rows without it, all
  with keys before its own. -/
  complete : ∀ (key : OrderKey) (order : Order), state.orders !! (tenant, key) = some order →
    page.after < key → (key, order) ∈ rows ∨ rows.length = page.limit ∧ ∀ row ∈ rows, row.1 < key

/-! ## The actions -/

/-- What a request does, or a job. `now` is what the clock of its node has shown to the request. -/
inductive Action where
  /-- Read the clock of the node. -/
  | clock
  | login (user : UserName) (password : Password) (now : Seconds)
  | logout (token : Token) (now : Seconds)
  | place (token : Token) (key : OrderKey) (amount : Amount) (now : Seconds)
  /-- The provider has said that the order `key` of `tenant` is `outcome`. -/
  | settle (tenant : TenantName) (key : OrderKey) (outcome : Outcome)
  /-- A job finds out how the order `key` of `tenant` stands. -/
  | find (tenant : TenantName) (key : OrderKey)
  | read (token : Token) (key : OrderKey) (now : Seconds)
  | list (token : Token) (page : Page) (now : Seconds)
  /-- A load balancer asks whether to send requests here. -/
  | health

inductive Result where
  | time (now : Seconds)
  | issued (token : Token)
  | loggedOut
  /-- The order is placed and not settled: ask the provider. It is an order of `tenant`. -/
  | charge (tenant : TenantName)
  | settled (outcome : Outcome)
  /-- There is an order with this key and another amount. -/
  | conflict
  | order (order : Order)
  | missing
  | page (rows : List (OrderKey × Order))
  | refused
  | healthy
  /-- The database has failed, or the server is about to end. -/
  | unavailable

/-- Who may not do what: the reasons for the result `refused`. Another one is that the session is over
(`Step.expired`). Then the action does something. -/
def Refuses (settings : Settings) (state : State) : Action → Prop
  | .login user password _ => ¬ settings.accepts user password
  | .logout token _ => ∀ (user : UserName) (ends : Seconds),
    state.sessions !! settings.digest token ≠ some (.of user ends)
  | .place token _ _ now | .read token _ now | .list token _ now =>
    ∀ (user : UserName) (ends : Seconds),
      state.sessions !! settings.digest token = some (.of user ends) →
      now < ends ∧ settings.tenantOf user = none
  | .clock | .settle _ _ _ | .find _ _ | .health => False

/-- The session that an action uses, and the time at which it does. -/
def Action.session : Action → Option (Token × Seconds)
  | .logout token now | .place token _ _ now | .read token _ now | .list token _ now =>
    some (token, now)
  | .clock | .login _ _ _ | .settle _ _ _ | .find _ _ | .health => none

/-- What the actions do in the state `state`. Three results are for the server to choose: what the
clock shows, which token `login` issues, of those whose digest was never in use, and when an action is
`unavailable`. So `health` may have either of its results at any time. -/
inductive Step (settings : Settings) (state : State) :
    (action : Action) → (result : Result) → (stateAfter : State) → Prop
  | clock {now : Seconds} : Step settings state .clock (.time now) state
  | login {user : UserName} {password : Password} {token : Token} {now : Seconds} :
      settings.accepts user password → state.sessions !! settings.digest token = none →
      Step settings state (.login user password now) (.issued token)
        { state with sessions :=
            <[settings.digest token := .of user (now + settings.lifetime)]> state.sessions }
  | logout {token : Token} {user : UserName} {ends now : Seconds} :
      state.sessions !! settings.digest token = some (.of user ends) → now < ends →
      Step settings state (.logout token now) .loggedOut
        { state with sessions := <[settings.digest token := .ended]> state.sessions }
  /-- The session is over by the clock of this node. From now on it is over for every node. -/
  | expired {action : Action} {token : Token} {user : UserName} {ends now : Seconds} :
      action.session = some (token, now) →
      state.sessions !! settings.digest token = some (.of user ends) → ends ≤ now →
      Step settings state action .refused
        { state with sessions := <[settings.digest token := .ended]> state.sessions }
  /-- The first `PUT` with this key. -/
  | place {token : Token} {key : OrderKey} {amount : Amount} {tenant : TenantName}
      {now : Seconds} :
      state.tenantOf settings token now = some tenant → state.orders !! (tenant, key) = none →
      Step settings state (.place token key amount now) (.charge tenant)
        { state with orders := <[(tenant, key) := ⟨amount, .placed⟩]> state.orders }
  /-- The same `PUT` again, before the order is settled. -/
  | placeAgain {token : Token} {key : OrderKey} {amount : Amount} {tenant : TenantName}
      {now : Seconds} :
      state.tenantOf settings token now = some tenant →
      state.orders !! (tenant, key) = some ⟨amount, .placed⟩ →
      Step settings state (.place token key amount now) (.charge tenant) state
  | placeSettled {token : Token} {key : OrderKey} {amount : Amount} {tenant : TenantName}
      {outcome : Outcome} {now : Seconds} :
      state.tenantOf settings token now = some tenant →
      state.orders !! (tenant, key) = some ⟨amount, .settled outcome⟩ →
      Step settings state (.place token key amount now) (.settled outcome) state
  | placeConflict {token : Token} {key : OrderKey} {amount : Amount} {tenant : TenantName}
      {order : Order} {now : Seconds} :
      state.tenantOf settings token now = some tenant →
      state.orders !! (tenant, key) = some order → order.amount ≠ amount →
      Step settings state (.place token key amount now) .conflict state
  | settle {tenant : TenantName} {key : OrderKey} {amount : Amount} {outcome : Outcome} :
      state.orders !! (tenant, key) = some ⟨amount, .placed⟩ →
      Step settings state (.settle tenant key outcome) (.settled outcome)
        { state with orders := <[(tenant, key) := ⟨amount, .settled outcome⟩]> state.orders }
  /-- Somebody else has settled the order. Its `outcome` stays, whatever the `other` is. -/
  | settleAgain {tenant : TenantName} {key : OrderKey} {amount : Amount}
      {outcome other : Outcome} :
      state.orders !! (tenant, key) = some ⟨amount, .settled outcome⟩ →
      Step settings state (.settle tenant key other) (.settled outcome) state
  | find {tenant : TenantName} {key : OrderKey} {order : Order} :
      state.orders !! (tenant, key) = some order →
      Step settings state (.find tenant key) (.order order) state
  | findMissing {tenant : TenantName} {key : OrderKey} :
      state.orders !! (tenant, key) = none → Step settings state (.find tenant key) .missing state
  | read {token : Token} {key : OrderKey} {tenant : TenantName} {order : Order} {now : Seconds} :
      state.tenantOf settings token now = some tenant → state.orders !! (tenant, key) = some order →
      Step settings state (.read token key now) (.order order) state
  | readMissing {token : Token} {key : OrderKey} {tenant : TenantName} {now : Seconds} :
      state.tenantOf settings token now = some tenant → state.orders !! (tenant, key) = none →
      Step settings state (.read token key now) .missing state
  | list {token : Token} {page : Page} {tenant : TenantName} {rows : List (OrderKey × Order)}
      {now : Seconds} :
      state.tenantOf settings token now = some tenant → state.IsPage tenant page rows →
      Step settings state (.list token page now) (.page rows) state
  | health : Step settings state .health .healthy state
  | refused {action : Action} :
      Refuses settings state action → Step settings state action .refused state
  | unavailable {action : Action} : Step settings state action .unavailable state

/-! ## The payment provider

It has an HTTP API. To charge an order, the shop sends `PUT /charges/TENANT/KEY` with the amount, and the
member `state` of the answer says `paid` or `declined`, both in JSON. -/

def Outcome.text : Outcome → Bytes
  | .paid => ascii "paid"
  | .declined => ascii "declined"

/-- The line that says it to the client. -/
def Outcome.line (outcome : Outcome) : Bytes := outcome.text ++ ascii "\n"

/-- The payment provider, as the shop knows it. -/
structure Provider where
  /-- Its TCP address, `HOST:PORT`. -/
  address : Bytes
  /-- The secret with which the shop shows that it may have orders charged. -/
  key : Bytes

/-- The body of this request, in JSON. An amount has digits only, so it needs no escapes
(`chargeBody_isText` in `Wandler/Examples/ShopHistory.lean`). -/
def chargeBody (amount : Amount) : Bytes := ascii "{\"amount\":\"" ++ amount ++ ascii "\"}"

/-- The request that has the order `key` of `tenant` charged. However often the provider gets it, it should
charge the order once: `PUT` is idempotent (RFC 9110, 9.2.2). -/
def chargeRequest (provider : Provider) (tenant : TenantName) (key : OrderKey) (amount : Amount) :
    Request where
  method := ascii "PUT"
  target := encodePath [ascii "charges", tenant, key]
  fields := [⟨ascii "authorization", ascii "Bearer " ++ provider.key⟩,
    ⟨ascii "content-type", ascii "application/json"⟩]
  body := chargeBody amount

/-- What the provider has said with its response, if the shop understands it: the body is a JSON object
whose member `state` is the string `paid` or `declined`. What other members it has does not matter. An
object that has a name twice is not read (`Json.parse`). -/
def outcomeOf (response : Response) : Option Outcome :=
  if response.status = 200 ∨ response.status = 201 then
    match ((Json.parse 128 response.body).bind (·.lookup (ascii "state"))).bind Json.string? with
    | some state =>
      if state = Outcome.paid.text then some .paid
      else if state = Outcome.declined.text then some .declined
      else none
    | none => none
  else none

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

/-- What a list shows of an order, `/orders/KEY STATE AMOUNT`: the path of the order, and what a
`GET` of it shows. -/
def Order.listed (key : OrderKey) (order : Order) : Bytes :=
  ascii "/orders/" ++ key ++ ascii " " ++ order.state.text ++ ascii " " ++ order.amount

/-- What the response to a request says of its last result. -/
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
  | .page rows =>
    { status := 200, body := rows.flatMap fun row => row.2.listed row.1 ++ ascii "\n" }
  | .refused => { status := 403, body := ascii "Forbidden\n" }
  | .healthy => { status := 200, body := ascii "OK\n" }
  | .time _ | .unavailable => { status := 503, body := ascii "Service Unavailable\n" }

/-- What the clock of the node showed. -/
def timeField (now : Seconds) : Field := ⟨ascii "shop-time", Bytes.ofNat now⟩

/-- The response to a request that has read `now` on the clock, and whose last action had this
result. -/
def Result.responseAt (result : Result) (now : Seconds) : Response :=
  { result.response with fields := timeField now :: result.response.fields }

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

/-- The value of the parameter `name`, or `otherwise` if the client has not sent it. A parameter
that was sent twice has no value. -/
def valueOf (params : List Param) (name otherwise : Bytes) : Option Bytes :=
  match Param.values params name with
  | [] => some otherwise
  | [value] => some value
  | _ => none

/-- What `GET /orders?after=KEY&limit=N` asks for, if it asks for a page. Without `after` the page
begins with the first order. `limit` is a number from 1 to 1000, and 100 if it was not sent. -/
def pageOf (request : Request) : Option Page := do
  let params ← request.query
  let after ← valueOf params (ascii "after") []
  let limit ← Bytes.toNat? (← valueOf params (ascii "limit") (ascii "100"))
  if 1 ≤ limit ∧ limit ≤ 1000 then some ⟨after, limit⟩ else none

/-- Its actions are those of the shop itself, and the parts of a call to the provider. -/
abbrev ShopProcedure : Type := Procedure (CallAction Action) (CallResult Result)

/-- Act once, and go on with the result. -/
def act (action : Action) (next : Result → ShopProcedure) : ShopProcedure :=
  .perform (.own action) fun
    | .own result => next result
    | _ => .respond Result.unavailable.response

/-- Read the clock, and go on with what it shows. -/
def atTime (next : Seconds → ShopProcedure) : ShopProcedure :=
  act .clock fun
    | .time now => next now
    | _ => .respond Result.unavailable.response

/-- Answer a request that has read `now` on the clock with its last result. -/
def respondAt (now : Seconds) (result : Result) : ShopProcedure := .respond (result.responseAt now)

/-- Act, at the time `now`, and answer with the result. -/
def answer (now : Seconds) (action : Action) : ShopProcedure := act action (respondAt now)

/-- Read the clock, act once, and answer with the result. -/
def actOnce (action : Seconds → Action) : ShopProcedure := atTime fun now => answer now (action now)

/-- Settle the order with the answer of the provider, and go on with the result. Without an answer
that the shop understands, the order stays placed. -/
def settleProcedure (tenant : TenantName) (key : OrderKey) (next : Result → ShopProcedure)
    (providerAnswer : Option Response) : ShopProcedure :=
  match providerAnswer.bind outcomeOf with
  | some outcome => act (.settle tenant key outcome) next
  | none => next (.charge tenant)

/-- Ask the provider for an order that is placed, settle the order with the answer, and go on with
the result. Requests and jobs do this alike. If nothing came back, the shop may ask a second time
(`Procedure.askHttp`). -/
def chargeProcedure (provider : Provider) (tenant : TenantName) (key : OrderKey) (amount : Amount)
    (next : Result → ShopProcedure) : ShopProcedure :=
  .askHttp provider.address (chargeRequest provider tenant key amount)
    (settleProcedure tenant key next)

/-- A `PUT`: read the clock, place the order, ask the provider, settle the order. -/
def placeProcedure (provider : Provider) (token : Token) (key : OrderKey) (amount : Amount) :
    ShopProcedure :=
  atTime fun now => act (.place token key amount now) fun
    | .charge tenant => chargeProcedure provider tenant key amount (respondAt now)
    | result => respondAt now result

/-- A request without a token does nothing. -/
def withToken (request : Request) (procedure : Token → ShopProcedure) : ShopProcedure :=
  if tokenOf request = [] then .respond Result.refused.response else procedure (tokenOf request)

/-- The routes of the shop, and what each does. -/
def routes (provider : Provider) :
    List (Route (RouteProcedure (CallAction Action) (CallResult Result))) :=
  [ { method := ascii "POST"
      pattern := [.constant (ascii "login"), .named (ascii "user")]
      handler := fun request values =>
        actOnce (.login (segmentOf values (ascii "user")) request.body ·) },
    { method := ascii "POST"
      pattern := [.constant (ascii "logout")]
      handler := fun request _ => withToken request fun token => actOnce (.logout token ·) },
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
        if IsKey key then actOnce (.read token key ·) else .respond badRequest },
    { method := ascii "GET"
      pattern := [.constant (ascii "orders")]
      handler := fun request _ => withToken request fun token =>
        match pageOf request with
        | some page => actOnce (.list token page ·)
        | none => .respond badRequest },
    { method := ascii "GET"
      pattern := [.constant (ascii "healthz")]
      handler := fun _ _ => actOnce fun _ => .health } ]

/-! ## What the shop does by itself -/

/-- There is a job for each tenant and key, whether there is such an order or not. -/
abbrev OrderJob : Type := TenantName × OrderKey

/-- A job: find the order and, if it is placed and not settled, go on with it as its `PUT` does. -/
def jobProcedure (provider : Provider) (job : OrderJob) : ShopProcedure :=
  act (.find job.1 job.2) fun
    | .order ⟨amount, .placed⟩ => chargeProcedure provider job.1 job.2 amount fun _ => .done
    | _ => .done

/-- The shop, which asks the payment provider `provider`. At first it is in the state
`initial`, without sessions and orders if nothing else is said. Its servers may start any job at any
time. -/
abbrev app (settings : Settings) (provider : Provider) (initial : State := {}) : App :=
  App.withJobs initial (Step settings) (routedProcedure (routes provider)) (jobProcedure provider)

/-- The state of `app`: that of the shop, the jobs that were started, and the calls made. -/
abbrev AppState : Type := WithCalls (WithJobs State OrderJob (CallResult Result))

end Wandler.Shop
