/-
What the clients of the shop and the payment provider can rely on.

The theorems are about what clients see, `history`, and what went over the connections to the
provider, `exchanges`. They do not mention the actions and the state of the model. For a program
that serves the shop, `history` and `exchanges` are those of all its nodes together, over all their
crashes and restarts, if it is proved that they are of one run of the model (`Serves`).
`Wandler/Examples/ShopGuarantees.lean` has these theorems about the executions of `cmd/shop`.

* Who may see and place orders: `orders_need_login`, `no_order_after_logout`.
* Tenants are apart: `shown_order_was_placed`. That a tenant cannot tell that there are others is
  `other_tenants_change_nothing` in `Wandler/Examples/ShopTenants.lean`.
* One key is one order: `one_amount`, `one_outcome`, `placed_order_stays`, `settled_order_stays`,
  `settled_put_stays`.
* The provider: `charges_are_for_orders`, `charges_differ`, `settled_by_provider`. Every order can be
  sent to it: `chargeRequest_askable`.

All are about safety: a shop that answers nobody satisfies them. To read them, read
`Wandler/Examples/Shop.lean`, the first section here, and the statements. A run that shows that they
are about something, and what they do not say, is in `Wandler/Examples/ShopExample.lean`.
-/
module

public import Wandler.Dial.App
public import Wandler.Examples.ShopLists
public import Wandler.Json.WriteSteps

@[expose] public section

noncomputable section

namespace Wandler.Shop

open Perennial

/-! ## Words for what clients see -/

/-- Clients see `history` while `exchanges` goes over the connections that the shop opens, in one
run of the shop, which had no sessions and no orders at first. The payment provider is `provider`. -/
def Serves (settings : Settings) (provider : Provider) (history : List Event)
    (exchanges : List Exchange) : Prop :=
  Wf history ∧ (app settings provider).ProducesWithCalls WithCalls.calls history exchanges

def IsLogin (request : Request) (user : UserName) : Prop :=
  request.method = ascii "POST" ∧ request.pathSegments = some [ascii "login", user]

def IsLogout (request : Request) : Prop :=
  request.method = ascii "POST" ∧ request.pathSegments = some [ascii "logout"]

/-- A `PUT` of the order `key`. The amount is the body. -/
def IsPlace (request : Request) (key : OrderKey) : Prop :=
  request.method = ascii "PUT" ∧ request.pathSegments = some [ascii "orders", key] ∧ key ≠ []

/-- A `GET` of the order `key`. -/
def IsRead (request : Request) (key : OrderKey) : Prop :=
  request.method = ascii "GET" ∧ request.pathSegments = some [ascii "orders", key] ∧ key ≠ []

/-- A `GET` of a list of orders, `GET /orders?after=KEY&limit=N`. What it asks for is
`pageOf request`. -/
def IsList (request : Request) : Prop :=
  request.method = ascii "GET" ∧ request.pathSegments = some [ascii "orders"]

/-- A request that asks for an order, or for a list of orders. -/
def AsksForOrders (request : Request) : Prop :=
  (∃ key : OrderKey, IsPlace request key ∨ IsRead request key) ∨ IsList request

/-- `user` got `token`: the answer to a login of `user` sets it as the cookie. -/
def GotToken (history : List Event) (user : UserName) (token : Token) : Prop :=
  ∃ (loginId : ReqId) (login : Request) (answer : Response),
    .req loginId login ∈ history ∧ IsLogin login user ∧
    .resp loginId answer ∈ history ∧ sessionCookie token ∈ answer.fields

/-- `token` is from a login of a user of `tenant`, with the right password. The login arrived in
`past`, which is a beginning of `history` or all of it, and nobody else got `token`. That the user
got it is not said: the answer may be lost. -/
def LoggedIn (settings : Settings) (history past : List Event) (token : Token)
    (tenant : TenantName) : Prop :=
  ∃ (loginId : ReqId) (login : Request) (user : UserName),
    .req loginId login ∈ past ∧ IsLogin login user ∧
    settings.accepts user login.body ∧ settings.tenantOf user = some tenant ∧
    ∀ other : UserName, GotToken history other token → other = user

/-- The request `requestId` is `request`, with a token that a user of `tenant` got, and `response` is
the answer. -/
structure Answered (settings : Settings) (history : List Event) (tenant : TenantName)
    (requestId : ReqId) (request : Request) (response : Response) : Prop where
  arrived : .req requestId request ∈ history
  session : ∃ user : UserName,
    GotToken history user (tokenOf request) ∧ settings.tenantOf user = some tenant
  answered : .resp requestId response ∈ history

/-- The answer `response` to `request` says that there is the order `key` with `amount`. For a `PUT`
that is 200, 202 or 402: the order of the request is placed. The answer to a `GET` of a list says so
of each order that it has a line for. -/
def SaysPlaced (key : OrderKey) (amount : Amount) (request : Request) (response : Response) : Prop :=
  (IsPlace request key ∧ request.body = amount ∧ response.status ∈ [200, 202, 402]) ∨
    (IsRead request key ∧ ∃ state : OrderState, response.body = Order.line ⟨amount, state⟩) ∨
    (IsList request ∧ ∃ state : OrderState, Order.listed key ⟨amount, state⟩ ∈ linesOf response)

/-- The answer `response` to `request` says that the order `key` with `amount` is `outcome`, which is
`paid` or `declined`. -/
def SaysSettled (key : OrderKey) (amount : Amount) (outcome : Outcome) (request : Request)
    (response : Response) : Prop :=
  (IsPlace request key ∧ request.body = amount ∧ response.body = outcome.line) ∨
    (IsRead request key ∧ response.body = Order.line ⟨amount, .settled outcome⟩) ∨
    (IsList request ∧ Order.listed key ⟨amount, .settled outcome⟩ ∈ linesOf response)

/-- The order `key` has to be in the list `response`, if the tenant has it. Its key comes after that
which the request asks to begin after. And the list goes that far: it has fewer lines than it may
have, and so there are no more orders, or it has a line for this key or a later one. -/
def InRange (request : Request) (response : Response) (key : OrderKey) : Prop :=
  IsList request ∧ ∃ page : Page, pageOf request = some page ∧ page.after < key ∧
    ((linesOf response).length < page.limit ∨ ∃ line ∈ linesOf response, key ≤ keyIn line)

/-- The request `laterId` arrived after the answer to `firstId` had left. -/
def ArrivesAfter (history : List Event) (laterId firstId : ReqId) : Prop :=
  ∃ (past middle rest : List Event) (first : Response) (later : Request),
    history = past ++ .resp firstId first :: (middle ++ .req laterId later :: rest)

/-- A user of `tenant` got `lines`, the first `limit` orders after the key `after`, as the answer to
the request `requestId`. -/
def GotPage (settings : Settings) (history : List Event) (tenant : TenantName) (requestId : ReqId)
    (after : OrderKey) (limit : Nat) (lines : List Bytes) : Prop :=
  ∃ (request : Request) (response : Response),
    Answered settings history tenant requestId request response ∧ IsList request ∧
      pageOf request = some ⟨after, limit⟩ ∧ response.status = 200 ∧ linesOf response = lines

/-- A user of `tenant` got all orders after the key `after`, page by page. The first page is the
answer to the request `firstId`. Each other page begins after the last key of the page before, and
the user asked for it when that page was there. The last page has fewer lines than it may have.
`lines` are the lines of all these pages together. -/
inductive GotAll (settings : Settings) (history : List Event) (tenant : TenantName) :
    (firstId : ReqId) → (after : OrderKey) → (lines : List Bytes) → Prop
  | last {firstId : ReqId} {after : OrderKey} {limit : Nat} {lines : List Bytes} :
      GotPage settings history tenant firstId after limit lines → lines.length < limit →
      GotAll settings history tenant firstId after lines
  | next {firstId nextId : ReqId} {after : OrderKey} {limit : Nat} {lines rest : List Bytes}
      {lastLine : Bytes} :
      GotPage settings history tenant firstId after limit (lines ++ [lastLine]) →
      ArrivesAfter history nextId firstId →
      GotAll settings history tenant nextId (keyIn lastLine) rest →
      GotAll settings history tenant firstId after (lines ++ [lastLine] ++ rest)

/-! ## From what clients see to the run -/

section proofs
variable {settings : Settings} {provider : Provider}
  {trace : List (TraceItem (app settings provider))}
  {state : AppState} {pending : (app settings provider).Pending}

/-- What a client gets of an answer to another request than `HEAD`: a response with the same status
and body. -/
theorem answer_of_sent {answers : List Event} (wf : Wf answers) {requestId : ReqId}
    {request : Request} {response : Response} (arrived : .req requestId request ∈ answers)
    (notHead : request.method ≠ ascii "HEAD") (sent : .resp requestId response ∈ wire answers) :
    ∃ answer : Response, .resp requestId answer ∈ answers ∧
      response = { answer with fields := answer.sentFields } := by
  obtain ⟨past, rest, split⟩ := List.append_of_mem sent
  obtain ⟨past', answer, rest', rfl, -, rfl, -⟩ := wire_split split
  refine ⟨answer, by simp, Response.onWire_of_ne ?_ answer⟩
  rw [methodIn_eq]
  cases found : requestIn past' requestId with
  | none => simp only; decide
  | some event =>
    obtain ⟨request', rfl, arrived'⟩ := requestIn_some found
    cases req_unique wf arrived (List.mem_append_left _ arrived')
    exact notHead

theorem cookie_of_sent {answer : Response} {token : Token}
    (cookie : sessionCookie token ∈ answer.sentFields) : sessionCookie token ∈ answer.fields := by
  unfold Response.sentFields at cookie
  split at cookie
  · exact cookie
  · rcases List.mem_append.1 cookie with here | here
    · exact here
    · have same := congrArg Field.name (List.mem_singleton.1 here)
      exact absurd same (by simp [sessionCookie, defaultType, ascii])

theorem IsLogin.notHead {request : Request} {user : UserName} (isLogin : IsLogin request user) :
    request.method ≠ ascii "HEAD" := by rw [isLogin.1]; decide

theorem IsLogout.notHead {request : Request} (isLogout : IsLogout request) :
    request.method ≠ ascii "HEAD" := by rw [isLogout.1]; decide

theorem IsPlace.notHead {request : Request} {key : OrderKey} (isPlace : IsPlace request key) :
    request.method ≠ ascii "HEAD" := by rw [isPlace.1]; decide

theorem IsRead.notHead {request : Request} {key : OrderKey} (isRead : IsRead request key) :
    request.method ≠ ascii "HEAD" := by rw [isRead.1]; decide

theorem IsList.notHead {request : Request} (isList : IsList request) :
    request.method ≠ ascii "HEAD" := by rw [isList.1]; decide

theorem AsksForOrders.notHead {request : Request} (asks : AsksForOrders request) :
    request.method ≠ ascii "HEAD" :=
  asks.elim (fun ⟨_, asks⟩ => asks.elim IsPlace.notHead IsRead.notHead) IsList.notHead

theorem GotToken.issued (run : (app settings provider).Run trace state pending)
    (wf : Wf (httpEvents trace))
    {user : UserName} {token : Token} (got : GotToken (wire (httpEvents trace)) user token) :
    ∃ (loginId : ReqId) (password : Password) (start : Seconds) (stateBefore : State),
      Did trace loginId (.login user password start) (.issued token) stateBefore := by
  obtain ⟨loginId, login, response, arrived, isLogin, sent, cookie⟩ := got
  have arrived := mem_wire_req.1 arrived
  obtain ⟨answer, sent', rfl⟩ := answer_of_sent wf arrived isLogin.notHead sent
  obtain ⟨start, stateBefore, did, -⟩ :=
    login_answered run wf arrived isLogin.1 isLogin.2 sent' (cookie_of_sent cookie)
  exact ⟨loginId, _, start, stateBefore, did⟩

/-- A token with which a request has acted for `tenant` is from a login of a user of `tenant`. -/
theorem loggedIn {later : List (TraceItem (app settings provider))}
    (run : (app settings provider).Run (trace ++ later) state pending)
    (wf : Wf (httpEvents (trace ++ later)))
    {past : List Event}
    (inPast : ∀ (requestId : ReqId) (request : Request),
      .req requestId request ∈ httpEvents trace → .req requestId request ∈ past)
    {requestId : ReqId} {action : Action} {result : Result} {stateBefore : State}
    (did : Did trace requestId action result stateBefore) {token : Token} {now : Seconds}
    {tenant : TenantName} (acts : stateBefore.tenantOf settings token now = some tenant) :
    LoggedIn settings (wire (httpEvents (trace ++ later))) past token tenant := by
  obtain ⟨_, _, runBefore⟩ := run.prefix
  obtain ⟨user, ends, session, -, ofTenant⟩ := State.tenantOf_eq.1 acts
  obtain ⟨earlier, rest, _, _, _, rfl, runAt, rfl, -⟩ := did.before runBefore
  obtain ⟨loginId, _, _, _, _, right, _, login⟩ := session_from_login (fun _ => rfl) runAt session
  obtain ⟨request, arrived, method, path, rfl⟩ := login.asked runAt
  refine ⟨loginId, request, user, inPast _ _ ?_, ⟨method, path⟩, right, ofTenant,
    fun other got => ?_⟩
  · rw [httpEvents_append]; exact List.mem_append_left _ arrived
  · obtain ⟨_, _, _, _, issued⟩ := got.issued run wf
    exact (same_session run issued (did.append later) session).1.symm

/-- The same for the whole run. -/
theorem loggedIn_now (run : (app settings provider).Run trace state pending)
    (wf : Wf (httpEvents trace))
    {requestId : ReqId} {action : Action} {result : Result} {stateBefore : State}
    (did : Did trace requestId action result stateBefore) {token : Token} {now : Seconds}
    {tenant : TenantName} (acts : stateBefore.tenantOf settings token now = some tenant) :
    LoggedIn settings (wire (httpEvents trace)) (wire (httpEvents trace)) token tenant := by
  have same := List.append_nil trace
  rw [← same] at run wf
  have := loggedIn run wf (past := wire (httpEvents trace)) (fun _ _ => mem_wire_req.2) did acts
  rwa [same] at this

/-- A token acts for one tenant. -/
theorem same_tenant (run : (app settings provider).Run trace state pending)
    {requestId requestId' : ReqId} {action action' : Action} {result result' : Result}
    {stateBefore stateBefore' : State} (did : Did trace requestId action result stateBefore)
    (did' : Did trace requestId' action' result' stateBefore') {token : Token}
    {now now' : Seconds} {tenant tenant' : TenantName}
    (acts : stateBefore.tenantOf settings token now = some tenant)
    (acts' : stateBefore'.tenantOf settings token now' = some tenant') : tenant = tenant' := by
  obtain ⟨user, ends, session, -, ofTenant⟩ := State.tenantOf_eq.1 acts
  obtain ⟨user', ends', session', -, ofTenant'⟩ := State.tenantOf_eq.1 acts'
  obtain ⟨earlier, rest, _, _, _, rfl, runAt, rfl, -⟩ := did.before run
  obtain ⟨loginId, _, _, _, _, -, same, login⟩ := session_from_login (fun _ => rfl) runAt session
  rw [← same] at session'
  cases (same_session run (login.append _) did' session').1
  exact Option.some.inj (ofTenant.symm.trans ofTenant')

/-- A user of `tenant` acts for `tenant`. -/
theorem Answered.acts {tenant : TenantName} {requestId : ReqId} {request : Request}
    {response : Response}
    (answered : Answered settings (wire (httpEvents trace)) tenant requestId request response)
    (run : (app settings provider).Run trace state pending) (wf : Wf (httpEvents trace))
    {actorId : ReqId} {action : Action} {result : Result} {stateBefore : State}
    (did : Did trace actorId action result stateBefore) {now : Seconds} {tenant' : TenantName}
    (acts : stateBefore.tenantOf settings (tokenOf request) now = some tenant') :
    tenant' = tenant := by
  obtain ⟨user, got, ofTenant⟩ := answered.session
  obtain ⟨_, _, user', _, _, _, ofTenant', only⟩ := loggedIn_now run wf did acts
  cases only user got
  rw [ofTenant] at ofTenant'
  exact (Option.some.inj ofTenant').symm

theorem line_injective {outcome outcome' : Outcome} (same : outcome.line = outcome'.line) :
    outcome = outcome' := by
  cases outcome <;> cases outcome' <;> first | rfl | exact absurd same (by decide)

theorem order_line_injective {order order' : Order} (same : order.line = order'.line) :
    order = order' := by
  obtain ⟨amount, orderState⟩ := order
  obtain ⟨amount', orderState'⟩ := order'
  have same := List.append_cancel_right same
  rcases orderState with _ | _ | _ <;> rcases orderState' with _ | _ | _ <;>
    simp [OrderState.text, Outcome.text, ascii] at same <;> rw [same]

theorem SaysPlaced.notHead {key : OrderKey} {amount : Amount} {request : Request}
    {response : Response} (says : SaysPlaced key amount request response) :
    request.method ≠ ascii "HEAD" :=
  says.elim (fun says => says.1.notHead) (Or.rec (fun says => says.1.notHead)
    fun says => says.1.notHead)

theorem SaysSettled.notHead {key : OrderKey} {amount : Amount} {outcome : Outcome}
    {request : Request} {response : Response}
    (says : SaysSettled key amount outcome request response) : request.method ≠ ascii "HEAD" :=
  says.elim (fun says => says.1.notHead) (Or.rec (fun says => says.1.notHead)
    fun says => says.1.notHead)

/-- The request has acted with `token` when it was of a user of `tenant`, by the clock of its node. -/
def ActedFor (settings : Settings) (trace : List (TraceItem (app settings provider)))
    (requestId : ReqId)
    (token : Token) (tenant : TenantName) : Prop :=
  ∃ (action : Action) (result : Result) (now : Seconds) (stateBefore : State),
    Did trace requestId action result stateBefore ∧
    stateBefore.tenantOf settings token now = some tenant

section says
variable {requestId : ReqId} {request : Request} {response : Response} {key : OrderKey}
  {amount : Amount}

/-- An order that has a line in a list was there when the request read the page. -/
theorem read_of_listed (run : (app settings provider).Run trace state pending)
    (wf : Wf (httpEvents trace)) (arrived : .req requestId request ∈ httpEvents trace)
    (method : request.method = ascii "GET") (path : request.pathSegments = some [ascii "orders"])
    (sent : .resp requestId response ∈ httpEvents trace) {order : Order}
    (shows : order.listed key ∈ linesOf response) :
    ∃ tenant : TenantName, ∃ (page : Page) (now : Seconds) (rows : List (OrderKey × Order))
      (stateBefore : State),
      Did trace requestId (.list (tokenOf request) page now) (.page rows) stateBefore ∧
      stateBefore.tenantOf settings (tokenOf request) now = some tenant ∧
      stateBefore.orders !! (tenant, key) = some order := by
  cases list_answered run wf arrived method path sent with
  | refused refused => exact absurd shows (refused.listsNothing _ _)
  | shown _ did acts here each =>
    rw [linesOf_page each] at shows
    obtain ⟨⟨key', order'⟩, mem, same⟩ := List.mem_map.1 shows
    obtain ⟨rfl, rfl⟩ := listed_injective (each _ _ mem) same.symm
    exact ⟨_, _, _, _, _, did, acts, (here.isHere _ _ mem).1⟩

/-- A request whose answer says that there is an order has learned that there is. -/
theorem SaysPlaced.learned (says : SaysPlaced key amount request response)
    (run : (app settings provider).Run trace state pending) (wf : Wf (httpEvents trace))
    (arrived : .req requestId request ∈ httpEvents trace)
    (sent : .resp requestId response ∈ httpEvents trace) :
    ∃ tenant : TenantName, ActedFor settings trace requestId (tokenOf request) tenant ∧
      Learned trace requestId (HasAmount (tenant, key) amount) := by
  rcases says with ⟨⟨method, path, nonempty⟩, rfl, accepted⟩ |
    ⟨⟨method, path, nonempty⟩, orderState, shows⟩ | ⟨⟨method, path⟩, orderState, shows⟩
  · cases place_answered run wf arrived method path nonempty sent with
    | refused refused =>
      have := refused.status
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this accepted
      omega
    | conflict _ _ =>
      exact absurd (show 409 ∈ [200, 202, 402] from accepted) (by decide)
    | settled did acts here =>
      exact ⟨_, ⟨_, _, _, _, did, acts⟩, _, _, _, did, fun _ step => by cases step; exact ⟨_, here⟩⟩
    | pending did | settles did _ =>
      obtain ⟨acts, learned⟩ := did.charge_learns run
      exact ⟨_, ⟨_, _, _, _, did, acts⟩, learned⟩
  · cases read_answered run wf arrived method path nonempty sent with
    | refused refused =>
      obtain ⟨refusal, mem, -, same⟩ := refused
      have shows := same.symm.trans shows
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl <;> rcases orderState with _ | _ | _ <;> cases shows
    | missing _ _ _ => rcases orderState with _ | _ | _ <;> cases shows
    | shown did acts here =>
      cases order_line_injective shows
      exact ⟨_, ⟨_, _, _, _, did, acts⟩, _, _, _, did, fun _ step => by cases step; exact ⟨_, here⟩⟩
  · obtain ⟨_, _, _, _, _, did, acts, here⟩ := read_of_listed run wf arrived method path sent shows
    exact ⟨_, ⟨_, _, _, _, did, acts⟩, _, _, _, did, fun _ step => by cases step; exact ⟨_, here⟩⟩

/-- A request whose answer says that an order is settled has learned that it is. -/
theorem SaysSettled.learned {outcome : Outcome} (says : SaysSettled key amount outcome request response)
    (run : (app settings provider).Run trace state pending) (wf : Wf (httpEvents trace))
    (arrived : .req requestId request ∈ httpEvents trace)
    (sent : .resp requestId response ∈ httpEvents trace) :
    ∃ tenant : TenantName, ActedFor settings trace requestId (tokenOf request) tenant ∧
      Learned trace requestId (HasAmount (tenant, key) amount) ∧
      Learned trace requestId (IsSettled (tenant, key) outcome) := by
  have isLine {outcome' : Outcome} {now : Seconds}
      (says : ((Result.settled outcome').responseAt now).body = outcome.line) :
      outcome' = outcome := line_injective (by rw [← says]; cases outcome' <;> rfl)
  rcases says with ⟨⟨method, path, nonempty⟩, rfl, says⟩ | ⟨⟨method, path, nonempty⟩, shows⟩ |
    ⟨⟨method, path⟩, shows⟩
  · cases place_answered run wf arrived method path nonempty sent with
    | refused refused =>
      obtain ⟨refusal, mem, -, same⟩ := refused
      have says := same.symm.trans says
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl <;> cases outcome <;> cases says
    | conflict _ _ => cases outcome <;> cases says
    | pending _ => cases outcome <;> cases says
    | settled did acts here =>
      cases isLine says
      exact ⟨_, ⟨_, _, _, _, did, acts⟩,
        ⟨_, _, _, did, fun _ step => by cases step; exact ⟨_, here⟩⟩,
        ⟨_, _, _, did, fun _ step => by cases step; exact ⟨_, here⟩⟩⟩
    | settles did settled =>
      cases isLine says
      obtain ⟨acts, learned⟩ := did.charge_learns run
      exact ⟨_, ⟨_, _, _, _, did, acts⟩, learned, settled⟩
  · cases read_answered run wf arrived method path nonempty sent with
    | refused refused =>
      obtain ⟨refusal, mem, -, same⟩ := refused
      have shows := same.symm.trans shows
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl <;> cases outcome <;> cases shows
    | missing _ _ _ => cases outcome <;> cases shows
    | shown did acts here =>
      cases order_line_injective shows
      exact ⟨_, ⟨_, _, _, _, did, acts⟩,
        ⟨_, _, _, did, fun _ step => by cases step; exact ⟨_, here⟩⟩,
        ⟨_, _, _, did, fun _ step => by cases step; exact ⟨_, here⟩⟩⟩
  · obtain ⟨_, _, _, _, _, did, acts, here⟩ := read_of_listed run wf arrived method path sent shows
    exact ⟨_, ⟨_, _, _, _, did, acts⟩,
      ⟨_, _, _, did, fun _ step => by cases step; exact ⟨_, here⟩⟩,
      ⟨_, _, _, did, fun _ step => by cases step; exact ⟨_, here⟩⟩⟩

variable {tenant : TenantName}

theorem Answered.placed
    (answered : Answered settings (wire (httpEvents trace)) tenant requestId request response)
    (run : (app settings provider).Run trace state pending) (wf : Wf (httpEvents trace))
    (says : SaysPlaced key amount request response) :
    Learned trace requestId (HasAmount (tenant, key) amount) := by
  have arrived := mem_wire_req.1 answered.arrived
  obtain ⟨answer, sent, rfl⟩ := answer_of_sent wf arrived says.notHead answered.answered
  have says : SaysPlaced key amount request answer := says
  obtain ⟨_, ⟨_, _, _, _, did, acts⟩, learned⟩ := says.learned run wf arrived sent
  cases answered.acts run wf did acts
  exact learned

theorem Answered.settled {outcome : Outcome}
    (answered : Answered settings (wire (httpEvents trace)) tenant requestId request response)
    (run : (app settings provider).Run trace state pending) (wf : Wf (httpEvents trace))
    (says : SaysSettled key amount outcome request response) :
    Learned trace requestId (HasAmount (tenant, key) amount) ∧
      Learned trace requestId (IsSettled (tenant, key) outcome) := by
  have arrived := mem_wire_req.1 answered.arrived
  obtain ⟨answer, sent, rfl⟩ := answer_of_sent wf arrived says.notHead answered.answered
  have says : SaysSettled key amount outcome request answer := says
  obtain ⟨_, ⟨_, _, _, _, did, acts⟩, learned⟩ := says.learned run wf arrived sent
  cases answered.acts run wf did acts
  exact learned

theorem Answered.place (run : (app settings provider).Run trace state pending)
    (wf : Wf (httpEvents trace))
    (answered : Answered settings (wire (httpEvents trace)) tenant requestId request response)
    (isPlace : IsPlace request key) :
    ∃ answer : Response, response.status = answer.status ∧ response.body = answer.body ∧
      PlaceAnswer settings trace requestId (tokenOf request) key request.body answer := by
  have arrived := mem_wire_req.1 answered.arrived
  obtain ⟨answer, sent, rfl⟩ := answer_of_sent wf arrived isPlace.notHead answered.answered
  exact ⟨answer, rfl, rfl, place_answered run wf arrived isPlace.1 isPlace.2.1 isPlace.2.2 sent⟩

theorem Answered.read (run : (app settings provider).Run trace state pending)
    (wf : Wf (httpEvents trace))
    (answered : Answered settings (wire (httpEvents trace)) tenant requestId request response)
    (isRead : IsRead request key) :
    ∃ answer : Response, response.status = answer.status ∧ response.body = answer.body ∧
      ReadAnswer settings trace requestId (tokenOf request) key answer := by
  have arrived := mem_wire_req.1 answered.arrived
  obtain ⟨answer, sent, rfl⟩ := answer_of_sent wf arrived isRead.notHead answered.answered
  exact ⟨answer, rfl, rfl, read_answered run wf arrived isRead.1 isRead.2.1 isRead.2.2 sent⟩

theorem Answered.list (run : (app settings provider).Run trace state pending)
    (wf : Wf (httpEvents trace))
    (answered : Answered settings (wire (httpEvents trace)) tenant requestId request response)
    (isList : IsList request) :
    ∃ answer : Response, response.status = answer.status ∧ response.body = answer.body ∧
      ListAnswer settings trace requestId request answer := by
  have arrived := mem_wire_req.1 answered.arrived
  obtain ⟨answer, sent, rfl⟩ := answer_of_sent wf arrived isList.notHead answered.answered
  exact ⟨answer, rfl, rfl, list_answered run wf arrived isList.1 isList.2 sent⟩

end says

/-- The run until a response has left. -/
theorem run_until (run : (app settings provider).Run trace state pending)
    (wf : Wf (httpEvents trace))
    {past rest : List Event} {requestId : ReqId} {request : Request} {response : Response}
    (order : wire (httpEvents trace) = past ++ .resp requestId response :: rest)
    (arrived : .req requestId request ∈ past) (notHead : request.method ≠ ascii "HEAD") :
    ∃ (earlier later : List (TraceItem (app settings provider))) (answer : Response)
    (state' : AppState)
      (pending' : (app settings provider).Pending),
      trace = earlier ++ later ∧ (app settings provider).Run earlier state' pending' ∧
      Wf (httpEvents earlier) ∧ .req requestId request ∈ httpEvents earlier ∧
      .resp requestId answer ∈ httpEvents earlier ∧
      response.status = answer.status ∧ response.body = answer.body ∧
      ∀ (otherId : ReqId) (other : Request),
        .req otherId other ∈ httpEvents earlier → .req otherId other ∈ past := by
  obtain ⟨past', answer, rest', order', rfl, rfl, -⟩ := wire_split order
  obtain ⟨t1, t2, rfl, rfl, -⟩ := httpEvents_split order'
  have arrived := mem_wire_req.1 arrived
  rw [List.append_cons] at run wf ⊢
  obtain ⟨state', pending', run⟩ := run.prefix
  rw [httpEvents_append] at wf
  have wf := ((wf_append _ _).1 wf).1
  have method : methodIn (httpEvents t1) requestId ≠ ascii "HEAD" := by
    rw [httpEvents_append] at wf
    rw [methodIn_req ((wf_append _ _).1 wf).1 arrived]
    exact notHead
  refine ⟨_, t2, answer, state', pending', rfl, run, wf, ?_, ?_, rfl, ?_, fun otherId other here => ?_⟩
  · rw [httpEvents_append]; exact List.mem_append_left _ arrived
  · rw [httpEvents_append]; exact List.mem_append_right _ (List.mem_singleton.2 rfl)
  · rw [Response.onWire_of_ne method]
  · rw [httpEvents_append] at here
    rcases List.mem_append.1 here with here | here
    · exact mem_wire_req.2 here
    · cases List.mem_singleton.1 here

/-- What arrives after the answer to a second request arrives after the answer to a first one, if
the second came after that. -/
theorem ArrivesAfter.trans {history : List Event} {firstId secondId thirdId : ReqId}
    (third : ArrivesAfter history thirdId secondId) (wf : Wf history)
    (second : ArrivesAfter history secondId firstId) : ArrivesAfter history thirdId firstId := by
  obtain ⟨past, middle, rest, first, request, rfl⟩ := second
  obtain ⟨past', middle', rest', answer, request', same⟩ := third
  have arrived : Arrived past' secondId := by
    rw [same] at wf; exact ((wf_append _ _).1 wf).2.1.1
  rw [show past ++ .resp firstId first :: (middle ++ .req secondId request :: rest) =
    (past ++ .resp firstId first :: middle) ++ .req secondId request :: rest by simp] at same wf
  rcases List.append_eq_append_iff.1 same with ⟨more, rfl, same'⟩ | ⟨more, earlier, -⟩
  · exact ⟨past, middle ++ more ++ .resp secondId answer :: middle', rest', first, request', by
      rw [same']; simp⟩
  · refine absurd ?_ ((wf_append _ _).1 wf).2.1
    rw [earlier]
    exact arrived.imp (Exists.imp fun _ => List.mem_append_left _)
      (Exists.imp fun _ => List.mem_append_left _)

/-- If one request arrives after the answer to another has left, all that the first one did came
before all that the later one did. -/
theorem acts_apart (run : (app settings provider).Run trace state pending)
    (wf : Wf (httpEvents trace)) {laterId firstId : ReqId}
    (after : ArrivesAfter (httpEvents trace) laterId firstId) :
    ∃ past rest : List (TraceItem (app settings provider)), trace = past ++ rest ∧
      (∀ fact : State → Prop, Learned trace firstId fact → Learned past firstId fact) ∧
      ∀ (action : Action) (result : Result) (stateBefore : State),
        Did trace laterId action result stateBefore → Did rest laterId action result stateBefore := by
  obtain ⟨past, middle, rest, first, later, order⟩ := after
  obtain ⟨t1, rest', rfl, -, order'⟩ := httpEvents_split order
  obtain ⟨t2, t3, rfl, -, -⟩ := httpEvents_split order'
  refine ⟨t1 ++ .http (.resp firstId first) :: t2, .http (.req laterId later) :: t3, by simp, ?_, ?_⟩
  · rintro fact ⟨action, result, _, ⟨before, rfl, _, here, rfl⟩, known⟩
    refine ⟨action, result, _, did_of_mem ?_, known⟩
    rcases List.mem_append.1 here with here | here
    · exact List.mem_append_left _ here
    · rcases List.mem_cons.1 here with here | here
      · cases here
      · exact absurd here (run.no_action_after_response wf _ _ _)
  · rintro action result _ ⟨before, rfl, _, here, rfl⟩
    refine did_of_mem ?_
    rw [show t1 ++ .http (.resp firstId first) :: (t2 ++ .http (.req laterId later) :: t3) =
      (t1 ++ .http (.resp firstId first) :: t2) ++ .http (.req laterId later) :: t3 by simp]
      at run wf here
    rcases List.mem_append.1 here with here | here
    · exact absurd here (run.no_action_before_request wf _ _ _)
    · exact here

theorem arrivesAfter_of_sent {answers : List Event} {laterId firstId : ReqId}
    (after : ArrivesAfter (wire answers) laterId firstId) : ArrivesAfter answers laterId firstId := by
  obtain ⟨past, middle, rest, first, later, order⟩ := after
  obtain ⟨past', first', rest', rfl, -, -, order⟩ := wire_split order
  obtain ⟨middle', rest', rfl, -, order⟩ := wireFrom_eq_append order
  obtain ⟨event, rest', rfl, isRequest, -⟩ := wireFrom_eq_cons order
  obtain rfl := wireEvent_eq_req isRequest
  exact ⟨past', middle', rest', first', later, rfl⟩

theorem exchange_of_called {called : List Called} {exchanges : List Exchange}
    (carried : List.Forall₂ Exchange.Carries exchanges called) {call : Call} {answer : Bytes}
    (made : (⟨call, .answered answer⟩ : Called) ∈ called) :
    (⟨call.address, call.message, answer⟩ : Exchange) ∈ exchanges := by
  obtain ⟨number, here⟩ := List.mem_iff_getElem?.1 made
  obtain ⟨⟨address, sent, received⟩, here', carries⟩ := forall₂_nth carried here
  have sameAddress : address = call.address := carries.address
  obtain ⟨sameMessage, sameAnswer⟩ : sent = call.message ∧ received = answer :=
    carries.answer answer rfl
  rw [← sameAddress, ← sameMessage, ← sameAnswer]
  exact List.mem_of_getElem? here'

/-- A settled order was settled by the provider. -/
theorem settled_exchange (run : (app settings provider).Run trace state pending)
    {tenant : TenantName}
    {key : OrderKey} {amount : Amount} {outcome : Outcome}
    (here : state.value.value.orders !! (tenant, key) = some ⟨amount, .settled outcome⟩) :
    (chargeRequest provider tenant key amount).Askable provider.address ∧
      ∃ received : Bytes, Says received outcome ∧
        (⟨chargeCall provider tenant key amount, .answered received⟩ : Called) ∈ state.calls := by
  obtain ⟨_, _, settles⟩ := settled_from_settle (fun _ => rfl) run ⟨_, here⟩
  obtain ⟨_, learned, made⟩ := settle_from_provider run settles
  obtain ⟨_, here'⟩ := learned.now (hasAmount_lasts _ _) run
  rw [here] at here'
  cases here'
  exact made

end proofs

section theorems
variable {settings : Settings} {provider : Provider} {history : List Event} {exchanges : List Exchange}

/-! ## Who may see and place orders -/

/-- Before an answer that says anything about an order, a user with a tenant has logged in with the
right password, and nobody else got the token that the request has. The answers 400, 403 and 503 say
nothing about an order. -/
theorem orders_need_login (serves : Serves settings provider history exchanges)
    {past rest : List Event}
    {requestId : ReqId} {request : Request} {response : Response}
    (answered : history = past ++ .resp requestId response :: rest)
    (arrived : .req requestId request ∈ past) (asks : AsksForOrders request)
    (notRefused : response.status ∉ [400, 403, 503]) :
    ∃ tenant : TenantName, LoggedIn settings history past (tokenOf request) tenant := by
  obtain ⟨wf, trace, state, pending, run, rfl, -⟩ := serves
  have wf := (wf_wire _).1 wf
  obtain ⟨earlier, later, answer, _, _, rfl, runBefore, wfBefore, arrived', sent, status, -, inPast⟩ :=
    run_until run wf answered arrived asks.notHead
  have notRefused : ¬ Refused answer := fun refused => notRefused (status ▸ refused.status)
  have loggedIn {action : Action} {result : Result} {now : Seconds} {stateBefore : State}
      {tenant : TenantName} (did : Did earlier requestId action result stateBefore)
      (acts : stateBefore.tenantOf settings (tokenOf request) now = some tenant) :
      ∃ tenant : TenantName, LoggedIn settings (wire (httpEvents (earlier ++ later))) past
        (tokenOf request) tenant := ⟨tenant, loggedIn run wf inPast did acts⟩
  rcases asks with ⟨key, ⟨method, path, nonempty⟩ | ⟨method, path, nonempty⟩⟩ | ⟨method, path⟩
  · cases place_answered runBefore wfBefore arrived' method path nonempty sent with
    | refused refused => exact absurd refused notRefused
    | conflict did acts => exact loggedIn did acts
    | settled did acts _ => exact loggedIn did acts
    | pending did => exact loggedIn did (did.charge_learns runBefore).1
    | settles did _ => exact loggedIn did (did.charge_learns runBefore).1
  · cases read_answered runBefore wfBefore arrived' method path nonempty sent with
    | refused refused => exact absurd refused notRefused
    | missing did acts _ => exact loggedIn did acts
    | shown did acts _ => exact loggedIn did acts
  · cases list_answered runBefore wfBefore arrived' method path sent with
    | refused refused => exact absurd refused notRefused
    | shown _ did acts _ _ => exact loggedIn did acts

/-- After the answer to a logout has left, a request with the same token is told nothing. That it
places nothing either is `nothing_placed_after_logout`. -/
theorem no_order_after_logout (serves : Serves settings provider history exchanges)
    {logoutId laterId : ReqId} {logout later : Request} {loggedOut response : Response}
    (logoutArrived : .req logoutId logout ∈ history) (isLogout : IsLogout logout)
    (logoutAnswered : .resp logoutId loggedOut ∈ history) (succeeded : loggedOut.status = 200)
    (after : ArrivesAfter history laterId logoutId) (arrived : .req laterId later ∈ history)
    (asks : AsksForOrders later) (sameToken : tokenOf later = tokenOf logout)
    (answered : .resp laterId response ∈ history) : response.status ∈ [400, 403, 503] := by
  obtain ⟨wf, trace, state, pending, run, rfl, -⟩ := serves
  have wf := (wf_wire _).1 wf
  have logoutArrived := mem_wire_req.1 logoutArrived
  have arrived := mem_wire_req.1 arrived
  obtain ⟨_, logoutSent, rfl⟩ := answer_of_sent wf logoutArrived isLogout.notHead logoutAnswered
  obtain ⟨answer, sent, rfl⟩ :=
    answer_of_sent wf arrived asks.notHead answered
  have ended := logout_answered run wf logoutArrived isLogout.1 isLogout.2 logoutSent succeeded
  obtain ⟨past, rest, rfl, before, afterwards⟩ := acts_apart run wf (arrivesAfter_of_sent after)
  have noTenant {action : Action} {result : Result} {now : Seconds} {stateBefore : State}
      {tenant : TenantName} (did : Did (past ++ rest) laterId action result stateBefore)
      (acts : stateBefore.tenantOf settings (tokenOf later) now = some tenant) : False := by
    have ended := (before _ ended).later (ended_lasts _) run (afterwards _ _ _ did)
    obtain ⟨user, ends, session, -⟩ := State.tenantOf_eq.1 acts
    rw [sameToken, ended] at session
    cases session
  have refused : Refused answer := by
    rcases asks with ⟨key, ⟨method, path, nonempty⟩ | ⟨method, path, nonempty⟩⟩ | ⟨method, path⟩
    · cases place_answered run wf arrived method path nonempty sent with
      | refused refused => exact refused
      | conflict did acts => exact (noTenant did acts).elim
      | settled did acts _ => exact (noTenant did acts).elim
      | pending did => exact (noTenant did (did.charge_learns run).1).elim
      | settles did _ => exact (noTenant did (did.charge_learns run).1).elim
    · cases read_answered run wf arrived method path nonempty sent with
      | refused refused => exact refused
      | missing did acts _ => exact (noTenant did acts).elim
      | shown did acts _ => exact (noTenant did acts).elim
    · cases list_answered run wf arrived method path sent with
      | refused refused => exact refused
      | shown _ did acts _ _ => exact (noTenant did acts).elim
  exact refused.status

/-- Nor does it place an order. This is about the actions in the run (`Did`), since a client that is
told 503 cannot know: the action has one of the two results that leave the orders as they were. -/
theorem nothing_placed_after_logout {trace : List (TraceItem (app settings provider))}
    {state : AppState} {pending : (app settings provider).Pending}
    (run : (app settings provider).Run trace state pending) (wf : Wf (httpEvents trace))
    {logoutId laterId : ReqId} {token : Token} {key : OrderKey} {amount : Amount} {result : Result}
    {atLogout now : Seconds} {stateAtLogout stateBefore : State}
    (loggedOut : Did trace logoutId (.logout token atLogout) .loggedOut stateAtLogout)
    (after : ArrivesAfter (httpEvents trace) laterId logoutId)
    (places : Did trace laterId (.place token key amount now) result stateBefore) :
    result = .refused ∨ result = .unavailable := by
  obtain ⟨past, rest, rfl, before, afterwards⟩ := acts_apart run wf after
  have ended := (before _ loggedOut.logout_learns).later (ended_lasts _) run
    (afterwards _ _ _ places)
  have noTenant {tenant : TenantName} : stateBefore.tenantOf settings token now ≠ some tenant := by
    intro acts
    obtain ⟨user, ends, session, -⟩ := State.tenantOf_eq.1 acts
    rw [ended] at session
    cases session
  obtain ⟨_, step⟩ := places.step run
  cases step with
  | place acts _ | placeAgain acts _ | placeSettled acts _ | placeConflict acts _ _ =>
    exact absurd acts noTenant
  | refused _ | expired _ _ _ => exact .inl rfl
  | unavailable => exact .inr rfl

/-! ## Tenants are apart -/

/-- A `GET` shows only what the own tenant has placed: before the answer, a `PUT` with this key and
the amount that is shown has arrived, and both tokens are from logins of users of one tenant. -/
theorem shown_order_was_placed (serves : Serves settings provider history exchanges)
    {past rest : List Event}
    {readId : ReqId} {read : Request} {key : OrderKey} {response : Response}
    (answered : history = past ++ .resp readId response :: rest)
    (arrived : .req readId read ∈ past) (isRead : IsRead read key) (ok : response.status = 200) :
    ∃ (tenant : TenantName) (order : Order) (placeId : ReqId) (place : Request),
      LoggedIn settings history past (tokenOf read) tenant ∧ response.body = order.line ∧
      .req placeId place ∈ past ∧ IsPlace place key ∧ place.body = order.amount ∧
      LoggedIn settings history past (tokenOf place) tenant := by
  obtain ⟨wf, trace, state, pending, run, rfl, -⟩ := serves
  have wf := (wf_wire _).1 wf
  obtain ⟨earlier, later, answer, _, _, rfl, runBefore, wfBefore, arrived', sent, status, body,
    inPast⟩ := run_until run wf answered arrived isRead.notHead
  rw [status] at ok
  cases read_answered runBefore wfBefore arrived' isRead.1 isRead.2.1 isRead.2.2 sent with
  | refused refused =>
    exact absurd ok (refused.status_ne (by decide))
  | missing _ _ _ => cases ok
  | @shown tenant _ _ order did acts here =>
    obtain ⟨past', rest', _, _, _, rfl, runAt, rfl, -⟩ := did.before runBefore
    obtain ⟨placeId, token, _, _, placed, acts'⟩ := order_from_place (fun _ => rfl) runAt here
    obtain ⟨place, placeArrived, method, path, nonempty, rfl, amount, -, -⟩ := placed.asked runAt
    refine ⟨tenant, order, placeId, place, loggedIn run wf inPast did acts, body,
      inPast _ _ ?_, ⟨method, path, nonempty⟩, amount, ?_⟩
    · rw [httpEvents_append]; exact List.mem_append_left _ placeArrived
    · exact loggedIn run wf inPast (placed.append _) acts'

/-- The same for a list. Each line of it is an order that the own tenant has placed. -/
theorem listed_orders_were_placed (serves : Serves settings provider history exchanges)
    {past rest : List Event} {listId : ReqId} {list : Request} {response : Response}
    (answered : history = past ++ .resp listId response :: rest)
    (arrived : .req listId list ∈ past) (isList : IsList list) (ok : response.status = 200) :
    ∃ tenant : TenantName, LoggedIn settings history past (tokenOf list) tenant ∧
      ∀ line ∈ linesOf response, ∃ (key : OrderKey) (order : Order) (placeId : ReqId)
        (place : Request), line = order.listed key ∧
        .req placeId place ∈ past ∧ IsPlace place key ∧ place.body = order.amount ∧
        LoggedIn settings history past (tokenOf place) tenant := by
  obtain ⟨wf, trace, state, pending, run, rfl, -⟩ := serves
  have wf := (wf_wire _).1 wf
  obtain ⟨earlier, later, answer, _, _, rfl, runBefore, wfBefore, arrived', sent, status, body,
    inPast⟩ := run_until run wf answered arrived isList.notHead
  rw [status] at ok
  unfold linesOf
  rw [body]
  change ∃ tenant, _ ∧ ∀ line ∈ linesOf answer, _
  cases list_answered runBefore wfBefore arrived' isList.1 isList.2 sent with
  | refused refused => exact absurd ok (refused.status_ne (by decide))
  | @shown _ tenant _ _ rows _ did acts shown each =>
    refine ⟨tenant, loggedIn run wf inPast did acts, fun line mem => ?_⟩
    rw [linesOf_page each] at mem
    obtain ⟨⟨key, order⟩, mem', rfl⟩ := List.mem_map.1 mem
    obtain ⟨past', rest', _, _, _, rfl, runAt, rfl, -⟩ := did.before runBefore
    obtain ⟨placeId, token, _, _, placed, acts'⟩ :=
      order_from_place (fun _ => rfl) runAt (shown.isHere _ _ mem').1
    obtain ⟨place, placeArrived, method, path, nonempty, rfl, amount, -, -⟩ := placed.asked runAt
    refine ⟨key, order, placeId, place, rfl, inPast _ _ ?_, ⟨method, path, nonempty⟩, amount, ?_⟩
    · rw [httpEvents_append]; exact List.mem_append_left _ placeArrived
    · exact loggedIn run wf inPast (placed.append _) acts'

/-! ## One key is one order

`first` and `second` are two requests with tokens of the same tenant. Each may be a `PUT` or a
`GET`. -/

section orders
variable {tenant : TenantName} {key : OrderKey} {firstId secondId : ReqId} {first second : Request}
  {firstResponse secondResponse : Response} {amount amount' : Amount} {outcome outcome' : Outcome}

/-- There is one amount for a key: that of the `PUT`s that are accepted, and the one that a `GET`
shows. -/
theorem one_amount (serves : Serves settings provider history exchanges)
    (firstAnswered : Answered settings history tenant firstId first firstResponse)
    (firstSays : SaysPlaced key amount first firstResponse)
    (secondAnswered : Answered settings history tenant secondId second secondResponse)
    (secondSays : SaysPlaced key amount' second secondResponse) : amount = amount' := by
  obtain ⟨wf, trace, state, pending, run, rfl, -⟩ := serves
  have wf := (wf_wire _).1 wf
  obtain ⟨_, here⟩ := (firstAnswered.placed run wf firstSays).now (hasAmount_lasts _ _) run
  obtain ⟨_, here'⟩ := (secondAnswered.placed run wf secondSays).now (hasAmount_lasts _ _) run
  rw [here] at here'
  exact congrArg Order.amount (Option.some.inj here')

/-- No order is both `paid` and `declined`. -/
theorem one_outcome (serves : Serves settings provider history exchanges)
    (firstAnswered : Answered settings history tenant firstId first firstResponse)
    (firstSays : SaysSettled key amount outcome first firstResponse)
    (secondAnswered : Answered settings history tenant secondId second secondResponse)
    (secondSays : SaysSettled key amount' outcome' second secondResponse) :
    amount = amount' ∧ outcome = outcome' := by
  obtain ⟨wf, trace, state, pending, run, rfl, -⟩ := serves
  have wf := (wf_wire _).1 wf
  obtain ⟨hasAmount, isSettled⟩ := firstAnswered.settled run wf firstSays
  obtain ⟨hasAmount', isSettled'⟩ := secondAnswered.settled run wf secondSays
  have here := order_known (hasAmount.now (hasAmount_lasts _ _) run)
    (isSettled.now (isSettled_lasts _ _) run)
  rw [order_known (hasAmount'.now (hasAmount_lasts _ _) run)
    (isSettled'.now (isSettled_lasts _ _) run)] at here
  cases here
  exact ⟨rfl, rfl⟩

/-- An order is not lost: a `GET` that arrives after an answer that says that there is one shows it,
with the same amount, or is refused. -/
theorem placed_order_stays (serves : Serves settings provider history exchanges)
    (firstAnswered : Answered settings history tenant firstId first firstResponse)
    (firstSays : SaysPlaced key amount first firstResponse)
    (after : ArrivesAfter history secondId firstId)
    (secondAnswered : Answered settings history tenant secondId second secondResponse)
    (reads : IsRead second key) :
    SaysPlaced key amount second secondResponse ∨ secondResponse.status ∈ [400, 403, 503] := by
  obtain ⟨wf, trace, state, pending, run, rfl, -⟩ := serves
  have wf := (wf_wire _).1 wf
  have learned := firstAnswered.placed run wf firstSays
  obtain ⟨answer, status, body, says⟩ := secondAnswered.read run wf reads
  unfold SaysPlaced
  rw [status, body]
  obtain ⟨past, rest, rfl, before, afterwards⟩ := acts_apart run wf (arrivesAfter_of_sent after)
  cases says with
  | refused refused => exact .inr refused.status
  | missing did acts none =>
    cases secondAnswered.acts run wf did acts
    obtain ⟨_, here⟩ :=
      (before _ learned).later (hasAmount_lasts _ _) run (afterwards _ _ _ did)
    rw [none] at here
    cases here
  | shown did acts here' =>
    cases secondAnswered.acts run wf did acts
    obtain ⟨orderState, here⟩ :=
      (before _ learned).later (hasAmount_lasts _ _) run (afterwards _ _ _ did)
    rw [here] at here'
    cases here'
    exact .inl (.inr (.inl ⟨reads, orderState, rfl⟩))

/-- What a list says that has to have the order `key`, if this order was there when the request read
the page. -/
theorem listed_of_here {trace : List (TraceItem (app settings provider))} {state : AppState}
    {pending : (app settings provider).Pending}
    (run : (app settings provider).Run trace state pending) (wf : Wf (httpEvents trace))
    (answered : Answered settings (wire (httpEvents trace)) tenant secondId second secondResponse)
    (inRange : InRange second secondResponse key)
    {fact : Order → Prop}
    (here : ∀ (action : Action) (result : Result) (stateBefore : State),
      Did trace secondId action result stateBefore →
      ∃ order : Order, stateBefore.orders !! (tenant, key) = some order ∧ fact order) :
    (∃ order : Order, order.listed key ∈ linesOf secondResponse ∧ fact order) ∨
      secondResponse.status ∈ [400, 403, 503] := by
  obtain ⟨isList, page, isPage, after, reaches⟩ := inRange
  obtain ⟨answer, status, body, says⟩ := answered.list run wf isList
  unfold linesOf at reaches ⊢
  rw [body] at reaches ⊢
  rw [status]
  change _ ∨ ∃ line ∈ linesOf answer, _ at reaches
  change (∃ order : Order, order.listed key ∈ linesOf answer ∧ _) ∨ _
  cases says with
  | refused refused => exact .inr refused.status
  | @shown page' tenant' now stateBefore rows isPage' did acts shown each =>
    left
    rw [isPage] at isPage'
    cases isPage'
    cases answered.acts run wf did acts
    obtain ⟨order, here, holds⟩ := here _ _ _ did
    change (linesOf _).length < _ ∨ _ at reaches
    rw [linesOf_page each] at reaches ⊢
    refine ⟨order, List.mem_map.2 ⟨(key, order), ?_, rfl⟩, holds⟩
    rcases shown.complete key order here after with mem | ⟨full, before⟩
    · exact mem
    rcases reaches with short | ⟨line, mem, upTo⟩
    · rw [List.length_map, full] at short; exact absurd short (Nat.lt_irrefl _)
    · obtain ⟨⟨last, order'⟩, mem', rfl⟩ := List.mem_map.1 mem
      rw [keyIn_listed ((each _ _ mem').1.notMem (by decide))] at upTo
      exact absurd (before _ mem') (List.not_lt.2 upTo)

/-- Nor is an order missing in a list: a list that arrives after an answer that says that there is
the order, and that has its key in its range, shows it with the same amount, or is refused. -/
theorem placed_order_is_listed (serves : Serves settings provider history exchanges)
    (firstAnswered : Answered settings history tenant firstId first firstResponse)
    (firstSays : SaysPlaced key amount first firstResponse)
    (after : ArrivesAfter history secondId firstId)
    (secondAnswered : Answered settings history tenant secondId second secondResponse)
    (inRange : InRange second secondResponse key) :
    SaysPlaced key amount second secondResponse ∨ secondResponse.status ∈ [400, 403, 503] := by
  obtain ⟨wf, trace, state, pending, run, rfl, -⟩ := serves
  have wf := (wf_wire _).1 wf
  have learned := firstAnswered.placed run wf firstSays
  refine (listed_of_here run wf secondAnswered inRange (fact := fun order => order.amount = amount)
    fun action result stateBefore did => ?_).imp_left ?_
  · obtain ⟨past, rest, rfl, before, afterwards⟩ := acts_apart run wf (arrivesAfter_of_sent after)
    obtain ⟨_, here⟩ := (before _ learned).later (hasAmount_lasts _ _) run (afterwards _ _ _ did)
    exact ⟨_, here, rfl⟩
  · rintro ⟨⟨_, orderState⟩, shows, rfl⟩
    exact .inr (.inr ⟨inRange.1, orderState, shows⟩)

/-- What a request finds that arrives after an answer that says that the order is settled. -/
theorem settled_before {trace : List (TraceItem (app settings provider))} {state : AppState}
    {pending : (app settings provider).Pending}
    (run : (app settings provider).Run trace state pending)
    (wf : Wf (httpEvents trace))
    (firstAnswered : Answered settings (wire (httpEvents trace)) tenant firstId first firstResponse)
    (firstSays : SaysSettled key amount outcome first firstResponse)
    (after : ArrivesAfter (wire (httpEvents trace)) secondId firstId)
    {action : Action} {result : Result} {stateBefore : State}
    (did : Did trace secondId action result stateBefore) :
    stateBefore.orders !! (tenant, key) = some ⟨amount, .settled outcome⟩ := by
  obtain ⟨hasAmount, isSettled⟩ := firstAnswered.settled run wf firstSays
  obtain ⟨past, rest, rfl, before, afterwards⟩ := acts_apart run wf (arrivesAfter_of_sent after)
  exact order_known
    ((before _ hasAmount).later (hasAmount_lasts _ _) run (afterwards _ _ _ did))
    ((before _ isSettled).later (isSettled_lasts _ _) run (afterwards _ _ _ did))

/-- A `GET` that arrives after an answer that says that the order is settled says the same, or is
refused. -/
theorem settled_order_stays (serves : Serves settings provider history exchanges)
    (firstAnswered : Answered settings history tenant firstId first firstResponse)
    (firstSays : SaysSettled key amount outcome first firstResponse)
    (after : ArrivesAfter history secondId firstId)
    (secondAnswered : Answered settings history tenant secondId second secondResponse)
    (reads : IsRead second key) :
    SaysSettled key amount outcome second secondResponse ∨
      secondResponse.status ∈ [400, 403, 503] := by
  obtain ⟨wf, trace, state, pending, run, rfl, -⟩ := serves
  have wf := (wf_wire _).1 wf
  obtain ⟨answer, status, body, says⟩ := secondAnswered.read run wf reads
  unfold SaysSettled
  rw [status, body]
  cases says with
  | refused refused => exact .inr refused.status
  | missing did acts none =>
    cases secondAnswered.acts run wf did acts
    rw [settled_before run wf firstAnswered firstSays after did] at none
    cases none
  | shown did acts here =>
    cases secondAnswered.acts run wf did acts
    rw [settled_before run wf firstAnswered firstSays after did] at here
    cases here
    exact .inl (.inr (.inl ⟨reads, rfl⟩))

/-- So does a list that arrives after it and has the key in its range. -/
theorem settled_order_is_listed (serves : Serves settings provider history exchanges)
    (firstAnswered : Answered settings history tenant firstId first firstResponse)
    (firstSays : SaysSettled key amount outcome first firstResponse)
    (after : ArrivesAfter history secondId firstId)
    (secondAnswered : Answered settings history tenant secondId second secondResponse)
    (inRange : InRange second secondResponse key) :
    SaysSettled key amount outcome second secondResponse ∨
      secondResponse.status ∈ [400, 403, 503] := by
  obtain ⟨wf, trace, state, pending, run, rfl, -⟩ := serves
  have wf := (wf_wire _).1 wf
  refine (listed_of_here run wf secondAnswered inRange
    (fact := fun order => order = ⟨amount, .settled outcome⟩) fun action result stateBefore did =>
      ⟨_, settled_before run wf firstAnswered firstSays after did, rfl⟩).imp_left ?_
  rintro ⟨_, shows, rfl⟩
  exact .inr (.inr ⟨inRange.1, shows⟩)

/-- So does a `PUT` that arrives after it, if it has the amount of the order. With another amount, it
gets 409. Both may be refused. -/
theorem settled_put_stays (serves : Serves settings provider history exchanges)
    (firstAnswered : Answered settings history tenant firstId first firstResponse)
    (firstSays : SaysSettled key amount outcome first firstResponse)
    (after : ArrivesAfter history secondId firstId)
    (secondAnswered : Answered settings history tenant secondId second secondResponse)
    (places : IsPlace second key) :
    SaysSettled key amount outcome second secondResponse ∨
      (second.body ≠ amount ∧ secondResponse.status = 409) ∨
      secondResponse.status ∈ [400, 403, 503] := by
  obtain ⟨wf, trace, state, pending, run, rfl, -⟩ := serves
  have wf := (wf_wire _).1 wf
  obtain ⟨answer, status, body, says⟩ := secondAnswered.place run wf places
  unfold SaysSettled
  rw [status, body]
  have notCharged {tenant' : TenantName} {now : Seconds} {stateBefore : State}
      (did : Did trace secondId (.place (tokenOf second) key second.body now) (.charge tenant')
        stateBefore) : False := by
    cases secondAnswered.acts run wf did (did.charge_learns run).1
    have here := settled_before run wf firstAnswered firstSays after did
    obtain ⟨_, step⟩ := did.step run
    cases step with
    | place _ none => rw [here] at none; cases none
    | placeAgain _ placed =>
      rw [here] at placed
      cases congrArg Order.state (Option.some.inj placed)
  cases says with
  | refused refused => exact .inr (.inr refused.status)
  | pending did => exact (notCharged did).elim
  | settles did _ => exact (notCharged did).elim
  | settled did acts here =>
    cases secondAnswered.acts run wf did acts
    rw [settled_before run wf firstAnswered firstSays after did] at here
    have same := Option.some.inj here
    have sameOutcome := OrderState.settled.inj (congrArg Order.state same)
    refine .inl (.inl ⟨places, (congrArg Order.amount same).symm, ?_⟩)
    rw [← sameOutcome]
    cases outcome <;> rfl
  | conflict did acts =>
    cases secondAnswered.acts run wf did acts
    have here := settled_before run wf firstAnswered firstSays after did
    obtain ⟨_, step⟩ := did.step run
    cases step with
    | placeConflict acts' here' differs =>
      rw [acts] at acts'
      cases acts'
      rw [here] at here'
      cases Option.some.inj here'
      exact .inr (.inl ⟨fun same => differs same.symm, rfl⟩)

/-- The lines of a page are in the order of their keys, all after the key where the page begins. -/
theorem GotPage.inOrder (serves : Serves settings provider history exchanges) {pageId : ReqId}
    {after : OrderKey} {limit : Nat} {lines : List Bytes}
    (got : GotPage settings history tenant pageId after limit lines) :
    (lines.Pairwise fun line later => keyIn line < keyIn later) ∧
      ∀ line ∈ lines, after < keyIn line := by
  obtain ⟨request, response, answered, isList, isPage, ok, rfl⟩ := got
  obtain ⟨wf, trace, state, pending, run, rfl, -⟩ := serves
  have wf := (wf_wire _).1 wf
  obtain ⟨answer, status, body, says⟩ := answered.list run wf isList
  rw [status] at ok
  unfold linesOf
  rw [body]
  change (linesOf answer).Pairwise _ ∧ ∀ line ∈ linesOf answer, _
  cases says with
  | refused refused => exact absurd ok (refused.status_ne (by decide))
  | @shown page' tenant' now stateBefore rows isPage' did acts shown each =>
    rw [isPage] at isPage'
    cases isPage'
    have keys {key : OrderKey} {order : Order} (mem : (key, order) ∈ rows) :
        keyIn (order.listed key) = key := keyIn_listed ((each _ _ mem).1.notMem (by decide)) order
    rw [linesOf_page each]
    refine ⟨List.pairwise_map.2 (shown.inOrder.imp_of_mem fun {row later} mem mem' before => ?_),
      fun line mem => ?_⟩
    · rw [keys mem, keys mem']; exact before
    · obtain ⟨⟨key, order⟩, mem', rfl⟩ := List.mem_map.1 mem
      rw [keys mem']; exact (shown.isHere _ _ mem').2

theorem GotAll.after (serves : Serves settings provider history exchanges) {pageId : ReqId}
    {after : OrderKey} {lines : List Bytes}
    (got : GotAll settings history tenant pageId after lines) :
    ∀ line ∈ lines, after < keyIn line := by
  induction got with
  | last page _ => exact (page.inOrder serves).2
  | next page _ _ ih =>
    intro line mem
    rcases List.mem_append.1 mem with mem | mem
    · exact (page.inOrder serves).2 line mem
    · exact List.lt_trans ((page.inOrder serves).2 _ (by simp)) (ih line mem)

/-- In all pages together each key comes once, and the keys are in their order. -/
theorem all_pages_in_order (serves : Serves settings provider history exchanges) {pageId : ReqId}
    {after : OrderKey} {lines : List Bytes}
    (got : GotAll settings history tenant pageId after lines) :
    lines.Pairwise fun line later => keyIn line < keyIn later := by
  induction got with
  | last page _ => exact (page.inOrder serves).1
  | @next _ _ _ _ lines rest lastLine page _ others ih =>
    have inPage := (page.inOrder serves).1
    refine List.pairwise_append.2 ⟨inPage, ih, fun line mem later mem' => ?_⟩
    have afterLast := others.after serves later mem'
    rcases List.mem_append.1 mem with mem | mem
    · have beforeLast := (List.pairwise_append.1 inPage).2.2 line mem lastLine (by simp)
      exact List.lt_trans beforeLast afterLast
    · rwa [List.mem_singleton.1 mem]

/-- An order of which a user of the tenant was told before the first page was asked for is in one of
the pages. -/
theorem all_pages_have (serves : Serves settings provider history exchanges) {pageId : ReqId}
    {after : OrderKey} {lines : List Bytes}
    (got : GotAll settings history tenant pageId after lines)
    (firstAnswered : Answered settings history tenant firstId first firstResponse)
    (firstSays : SaysPlaced key amount first firstResponse)
    (isLater : ArrivesAfter history pageId firstId) (inRange : after < key) :
    ∃ orderState : OrderState, Order.listed key ⟨amount, orderState⟩ ∈ lines := by
  have inPage {pageId : ReqId} {after : OrderKey} {limit : Nat} {lines : List Bytes}
      (page : GotPage settings history tenant pageId after limit lines)
      (isLater : ArrivesAfter history pageId firstId) (inRange : after < key)
      (reaches : lines.length < limit ∨ ∃ line ∈ lines, key ≤ keyIn line) :
      ∃ orderState : OrderState, Order.listed key ⟨amount, orderState⟩ ∈ lines := by
    obtain ⟨request, response, answered, isList, isPage, ok, rfl⟩ := page
    rcases placed_order_is_listed serves firstAnswered firstSays isLater answered
      ⟨isList, _, isPage, inRange, reaches⟩ with says | refused
    · rcases says with ⟨isPlace, -⟩ | ⟨isRead, -⟩ | ⟨-, shows⟩
      · exact absurd (isPlace.1.symm.trans isList.1) (by decide)
      · exact absurd (isRead.2.1.symm.trans isList.2) (by simp)
      · exact shows
    · rw [ok] at refused; exact absurd refused (by decide)
  induction got with
  | last page short => exact inPage page isLater inRange (.inl short)
  | @next _ _ _ _ lines rest lastLine page isNext others ih =>
    by_cases upTo : key ≤ keyIn lastLine
    · exact (inPage page isLater inRange (.inr ⟨lastLine, by simp, upTo⟩)).imp fun _ here =>
        List.mem_append_left _ here
    · exact (ih (isNext.trans serves.1 isLater) (List.not_le.1 upTo)).imp fun _ here =>
        List.mem_append_right _ here

end orders

/-! ## The provider -/

/-- The request to charge the order `key` of `tenant`, as the provider gets it, where `TENANT` is the name
with `%XX` for what a path cannot have:

    PUT /charges/TENANT/KEY HTTP/1.1
    host: ADDRESS
    authorization: Bearer PROVIDER_KEY
    content-type: application/json
    content-length: LENGTH

    {"amount":"AMOUNT"}
-/
def chargeAsSent (provider : Provider) (tenant : TenantName) (key : OrderKey) (amount : Amount) :
    Request where
  method := ascii "PUT"
  target := encodePath [ascii "charges", tenant, key]
  fields := [⟨ascii "host", provider.address⟩,
    ⟨ascii "authorization", ascii "Bearer " ++ provider.key⟩,
    ⟨ascii "content-type", ascii "application/json"⟩,
    ⟨ascii "content-length", Bytes.ofNat (chargeBody amount).length⟩]
  body := chargeBody amount
  proto := ascii "HTTP/1.1"

/-- `message` is the HTTP message that has the order charged. Read as RFC 9112 says, it is the request
`chargeAsSent`. And it is always the same bytes, however often the shop asks about the order. -/
structure IsCharge (provider : Provider) (tenant : TenantName) (key : OrderKey) (amount : Amount)
    (message : Bytes) : Prop where
  request : ∃ tree : Rfc9112.Request, Rfc9112.IsRequest message tree ∧
    tree.toRequest = chargeAsSent provider tenant key amount
  same : message = (chargeAsSent provider tenant key amount).bytes

/-- `received`, all that came back from the provider on a connection, has a whole HTTP response to a `PUT`
in it, as RFC 9112 says, and that says `outcome`: its status is 200 or 201, and its body is a JSON text, as
RFC 8259 says, for an object that has the member `"state":"paid"`, or `"state":"declined"`, and whatever
others. It has only one member `state`, so it does not say both (`AnswersWith.same`): `Json.IsText` holds of
no object that has a name twice. Nor does it hold of a text that is nested more than 128 deep. -/
def AnswersWith (received : Bytes) (outcome : Outcome) : Prop :=
  ∃ answer : Rfc9112.Response, IsAnswer (ascii "PUT") received answer ∧
    (answer.toResponse.status = 200 ∨ answer.toResponse.status = 201) ∧
    ∃ members : List (Bytes × Json), Json.IsText 128 answer.toResponse.body (.object members) ∧
      (ascii "state", .string outcome.text) ∈ members

/-- What came back says one outcome at most. -/
theorem AnswersWith.same {received : Bytes} {outcome outcome' : Outcome}
    (says : AnswersWith received outcome) (says' : AnswersWith received outcome') :
    outcome = outcome' := by
  obtain ⟨answer, isAnswer, understood⟩ := says
  obtain ⟨answer', isAnswer', understood'⟩ := says'
  have read := (readAnswer_iff (by decide)).2 ⟨answer, isAnswer, rfl⟩
  rw [(readAnswer_iff (by decide)).2 ⟨answer', isAnswer', rfl⟩] at read
  rw [← Option.some.inj read] at understood
  exact Option.some.inj ((outcomeOf_iff.2 understood).symm.trans (outcomeOf_iff.2 understood'))

theorem Says.answersWith {received : Bytes} {outcome : Outcome} (says : Says received outcome) :
    AnswersWith received outcome := by
  obtain ⟨response, read, understood⟩ := says
  obtain ⟨answer, isAnswer, rfl⟩ := (readAnswer_iff (by decide)).1 read
  exact ⟨answer, isAnswer, outcomeOf_iff.1 understood⟩

theorem chargeRequest_asSent (provider : Provider) (tenant : TenantName) (key : OrderKey)
    (amount : Amount) :
    (chargeRequest provider tenant key amount).asSent provider.address =
      chargeAsSent provider tenant key amount := by
  have host : Fields.values (chargeRequest provider tenant key amount).fields (ascii "host") = [] := by
    have authorization : Bytes.toLower (ascii "authorization") ≠ ascii "host" := by decide
    have contentType : Bytes.toLower (ascii "content-type") ≠ ascii "host" := by decide
    simp [chargeRequest, Fields.values, authorization, contentType]
  have length : (chargeRequest provider tenant key amount).saysLength = true := by
    have put : ((ascii "PUT" : Bytes) = ascii "PUT") := rfl
    simp [chargeRequest, Request.saysLength]
  unfold Request.asSent
  rw [host, length, ite_eq_left rfl, ite_eq_left rfl]
  rfl

set_option maxRecDepth 100000 in
/-- The shop can ask about every order, whatever its tenant is called, if the address is one and the key has
visible characters only. (`cmd/shop` does not start with another key.) -/
theorem chargeRequest_askable {provider : Provider} (isAddress : isHostPort provider.address)
    (some_key : provider.key ≠ []) (visible : ∀ byte ∈ provider.key, byte.isVisible)
    (tenant : TenantName) (key : OrderKey) (amount : Amount) :
    (chargeRequest provider tenant key amount).Askable provider.address where
  method := show ascii "PUT" ≠ [] ∧ (ascii "PUT").all Byte.isToken ∧ ascii "PUT" ≠ ascii "CONNECT" by
    decide
  target := .inl (isOriginForm_encodePath (by simp))
  fields := by
    have bearer : ∀ byte ∈ ascii "Bearer ", byte.isFieldValue := by decide
    have isValue : ∀ byte : Byte, byte.isVisible → byte.isFieldValue ∧ byte.isBlank = false := by decide
    intro field mem
    rcases List.mem_cons.1 mem with rfl | mem
    · have name : ascii "authorization" ≠ [] ∧ (ascii "authorization").all Byte.isToken ∧
          (reservedNames.contains (Bytes.toLower (ascii "authorization")) ||
            connectionNames.contains (Bytes.toLower (ascii "authorization"))) = false := by decide
      refine ⟨⟨name.1, name.2.1, List.all_eq_true.2 fun byte inside => ?_, ?_⟩, name.2.2⟩
      · rcases List.mem_append.1 inside with inside | inside
        · exact bearer byte inside
        · exact (isValue byte (visible byte inside)).1
      · refine trim_eq (fun byte first => ?_) (fun byte last => ?_)
        · cases first; decide
        · rw [List.getLast?_append, List.getLast?_eq_some_getLast some_key] at last
          cases last
          exact (isValue _ (visible _ (List.getLast_mem some_key))).2
    · rw [List.mem_singleton.1 mem]; decide
  host := by
    have host : Fields.values (chargeRequest provider tenant key amount).fields (ascii "host") = [] := by
      have authorization : Bytes.toLower (ascii "authorization") ≠ ascii "host" := by decide
      have contentType : Bytes.toLower (ascii "content-type") ≠ ascii "host" := by decide
      simp [chargeRequest, Fields.values, authorization, contentType]
    rw [Request.hostAt, host]
    exact ⟨by simp, isAddress⟩

theorem chargeCall_isCharge {provider : Provider} {tenant : TenantName} {key : OrderKey}
    {amount : Amount} (askable : (chargeRequest provider tenant key amount).Askable provider.address) :
    IsCharge provider tenant key amount (chargeCall provider tenant key amount).message := by
  have isRequest := isRequest_asSent askable
  rw [chargeRequest_asSent] at isRequest
  have same : (chargeCall provider tenant key amount).message =
      (chargeAsSent provider tenant key amount).bytes := by rw [← chargeRequest_asSent]; rfl
  exact ⟨by rw [same]; exact isRequest, same⟩

set_option maxRecDepth 100000 in
/-- The body says in JSON what the amount is. -/
theorem chargeBody_isText {amount : Amount} (isAmount : IsAmount amount) :
    Json.IsText 128 (chargeBody amount) (.object [(ascii "amount", .string amount)]) := by
  have digits := isAmount.2.2
  have plain : Json.escapeFrom 0 amount = amount := by
    clear isAmount
    induction amount with
    | nil => rfl
    | cons digit rest ih =>
      have isPlain : IsPlain digit := by
        have isDigit := digits digit List.mem_cons_self
        clear digits ih
        revert isDigit; revert digit; decide
      rw [escapeFrom_plain isPlain, ih fun byte inside => digits byte (.tail _ inside)]
      rfl
  have utf8 : Rfc3629.IsUtf8 amount := by
    refine Rfc3629.isUtf8_of_ascii (List.all_eq_true.2 fun byte inside => ?_)
    have isDigit := digits byte inside
    clear inside
    revert isDigit; revert byte; decide
  have written : chargeBody amount = (Json.object [(ascii "amount", .string amount)]).encode := by
    have text : (Json.object [(ascii "amount", .string amount)]).encode =
        ascii "{" ++ (Json.quote (ascii "amount") ++ ascii ":" ++ Json.quote amount) ++ ascii "}" := by
      simp [Json.encode, Json.encodeMembers]
    rw [text]
    unfold Json.quote
    rw [plain, show Json.escapeFrom 0 (ascii "amount") = ascii "amount" by decide]
    unfold chargeBody
    rw [show ascii "{\"amount\":\"" =
        ascii "{" ++ ascii "\"" ++ ascii "amount" ++ ascii "\"" ++ ascii ":" ++ ascii "\"" by decide,
      show ascii "\"}" = ascii "\"" ++ ascii "}" by decide]
    simp only [List.append_assoc]
  rw [written]
  refine Json.encode_isText (.object ?_ ?_ (by simp))
  · simpa using Json.WellFormed.string utf8
  · simpa using Rfc3629.isUtf8_of_ascii (text := ascii "amount") (by decide)

/-- Every connection that the shop opens is to the provider and for an order: a `PUT` of the order
has arrived. What the shop sends there is the request to charge the order, or the start of it. An order
has one amount, the one that the users of its tenant are told, so there is one message for it, however
often it is sent. That no other order has the same one is `charges_differ`. -/
theorem charges_are_for_orders (serves : Serves settings provider history exchanges) :
    ∃ amountOf : TenantName → OrderKey → Amount,
      (∀ exchange ∈ exchanges, exchange.address = provider.address ∧
        ∃ (tenant : TenantName) (key : OrderKey) (placeId : ReqId) (place : Request) (message : Bytes),
          IsCharge provider tenant key (amountOf tenant key) message ∧ exchange.sent <+: message ∧
          .req placeId place ∈ history ∧ IsPlace place key ∧ place.body = amountOf tenant key ∧
          IsKey key ∧ IsAmount place.body ∧
          LoggedIn settings history history (tokenOf place) tenant) ∧
      ∀ (tenant : TenantName) (key : OrderKey) (amount : Amount) (requestId : ReqId)
        (request : Request) (response : Response),
        Answered settings history tenant requestId request response →
          SaysPlaced key amount request response → amountOf tenant key = amount := by
  obtain ⟨wf, trace, state, pending, run, rfl, carried⟩ := serves
  have wf := (wf_wire _).1 wf
  refine ⟨fun tenant key => ((state.value.value.orders !! (tenant, key)).map Order.amount).getD [],
    fun exchange opened => ?_, fun tenant key amount requestId request response answered says => ?_⟩
  rotate_left
  · obtain ⟨_, here⟩ := (answered.placed run wf says).now (hasAmount_lasts _ _) run
    simp only [here, Option.map_some, Option.getD_some]
  obtain ⟨called, made, carries⟩ := forall₂_left carried opened
  obtain ⟨_, tenant, key, _, learned, askable, asked⟩ := call_for_order run made
  obtain ⟨_, here⟩ := learned.now (hasAmount_lasts _ _) run
  obtain ⟨placeId, _, _, _, placed, acts⟩ := order_from_place (fun _ => rfl) run here
  obtain ⟨place, arrived, method, path, nonempty, rfl, rfl, isKey, isAmount⟩ := placed.asked run
  have address := carries.address
  have message := carries.message
  rw [asked] at address message
  refine ⟨address, tenant, key, placeId, place, _, ?_, message, mem_wire_req.2 arrived,
    ⟨method, path, nonempty⟩, ?_, isKey, isAmount, loggedIn_now run wf placed acts⟩
  · simpa only [here, Option.map_some, Option.getD_some] using chargeCall_isCharge askable
  · simp only [here, Option.map_some, Option.getD_some]

theorem last_word {byte : Byte} {before before' word word' : Bytes} (isWord : byte ∉ word)
    (isWord' : byte ∉ word') (same : before ++ byte :: word = before' ++ byte :: word') :
    before = before' ∧ word = word' := by
  rcases List.append_eq_append_iff.1 same with ⟨more, rfl, rest⟩ | ⟨more, rfl, rest⟩ <;>
    cases more with
    | nil => simp_all
    | cons first more =>
      simp only [List.cons_append, List.cons.injEq] at rest
      simp_all

/-- Two orders are charged at two paths, whatever the tenants are called. So the provider can tell by the
path which order a request is for, and that it has had it before. -/
theorem charge_paths_differ {provider : Provider} {tenant tenant' : TenantName} {key key' : OrderKey}
    {amount amount' : Amount}
    (same : (chargeAsSent provider tenant key amount).target =
      (chargeAsSent provider tenant' key' amount').target) :
    tenant = tenant' ∧ key = key' := by
  have segments (tenant : TenantName) (key : OrderKey) (amount : Amount) :
      decodePath (chargeAsSent provider tenant key amount).target =
        some [ascii "charges", tenant, key] := decodePath_encodePath (by simp)
  have same := (segments tenant key amount).symm.trans ((congrArg decodePath same).trans
    (segments tenant' key' amount'))
  simpa using same

/-- The messages for two orders differ, and so do those for two amounts. -/
theorem charges_differ {provider : Provider} {tenant tenant' : TenantName} {key key' : OrderKey}
    {amount amount' : Amount} (isAmount : IsAmount amount) (isAmount' : IsAmount amount')
    (same : (chargeAsSent provider tenant key amount).bytes =
      (chargeAsSent provider tenant' key' amount').bytes) :
    tenant = tenant' ∧ key = key' ∧ amount = amount' := by
  have noQuote {amount : Amount} (isAmount : IsAmount amount) : (34 : Byte) ∉ amount :=
    fun quote => by have := isAmount.2.2 _ quote; revert this; decide
  -- a message is `start`, which has no amount but its length, then the amount and `"}`
  have parts (tenant : TenantName) (key : OrderKey) (amount : Amount) :
      ∃ start : Bytes, (chargeAsSent provider tenant key amount).bytes =
          (start ++ 34 :: amount) ++ ascii "\"}" ∧
        start = ascii "PUT " ++ (chargeAsSent provider tenant key amount).target ++
          (ascii " HTTP/1.1" ++
            (chargeAsSent provider tenant key amount).fields.flatMap (crlf ++ ·.render) ++ crlf2 ++
            ascii "{\"amount\":") := by
    refine ⟨_, ?_, rfl⟩
    rw [show (34 : Byte) :: amount = ascii "\"" ++ amount from rfl]
    unfold Request.bytes
    rw [show (chargeAsSent provider tenant key amount).body = chargeBody amount from rfl,
      show (chargeAsSent provider tenant key amount).method = ascii "PUT" from rfl,
      show (chargeAsSent provider tenant key amount).proto = ascii "HTTP/1.1" from rfl,
      show ascii "PUT " = ascii "PUT" ++ ascii " " by decide,
      show ascii " HTTP/1.1" = ascii " " ++ ascii "HTTP/1.1" by decide]
    unfold chargeBody
    rw [show ascii "{\"amount\":\"" = ascii "{\"amount\":" ++ ascii "\"" by decide]
    simp only [List.append_assoc]
  obtain ⟨start, message, isStart⟩ := parts tenant key amount
  obtain ⟨start', message', isStart'⟩ := parts tenant' key' amount'
  rw [message, message'] at same
  obtain ⟨sameStart, rfl⟩ :=
    last_word (noQuote isAmount) (noQuote isAmount') (List.append_cancel_right same)
  rw [isStart, isStart'] at sameStart
  have sameFields : (chargeAsSent provider tenant key amount).fields =
      (chargeAsSent provider tenant' key' amount).fields := rfl
  rw [sameFields] at sameStart
  have sameTarget := List.append_cancel_left (List.append_cancel_right sameStart)
  obtain ⟨rfl, rfl⟩ := charge_paths_differ (provider := provider) sameTarget
  exact ⟨rfl, rfl, rfl⟩

/-- If an answer says that an order is `paid`, or `declined`, the provider has said so about the order
with this key and this amount, for the tenant of the token. If the answer is a list, that holds for
each order that the list says it of. `history` and `exchanges` may end at any
moment, so this holds when the answer leaves: the provider has said so before. -/
theorem settled_by_provider (serves : Serves settings provider history exchanges)
    {requestId : ReqId}
    {request : Request} {key : OrderKey} {amount : Amount} {outcome : Outcome} {response : Response}
    (arrived : .req requestId request ∈ history) (answered : .resp requestId response ∈ history)
    (says : SaysSettled key amount outcome request response) :
    ∃ tenant : TenantName, LoggedIn settings history history (tokenOf request) tenant ∧
      ∀ (key : OrderKey) (amount : Amount), SaysSettled key amount outcome request response →
        ∃ exchange ∈ exchanges, exchange.address = provider.address ∧
          IsCharge provider tenant key amount exchange.sent ∧ AnswersWith exchange.received outcome := by
  obtain ⟨wf, trace, state, pending, run, rfl, carried⟩ := serves
  have wf := (wf_wire _).1 wf
  have arrived := mem_wire_req.1 arrived
  obtain ⟨answer, sent, rfl⟩ := answer_of_sent wf arrived says.notHead answered
  have says : SaysSettled key amount outcome request answer := says
  obtain ⟨tenant, ⟨_, _, _, _, did, acts⟩, -, -⟩ := says.learned run wf arrived sent
  refine ⟨tenant, loggedIn_now run wf did acts, fun key amount says => ?_⟩
  have says : SaysSettled key amount outcome request answer := says
  obtain ⟨_, ⟨_, _, _, _, did', acts'⟩, hasAmount, isSettled⟩ := says.learned run wf arrived sent
  cases same_tenant run did did' acts acts'
  have here := order_known (hasAmount.now (hasAmount_lasts _ _) run)
    (isSettled.now (isSettled_lasts _ _) run)
  obtain ⟨askable, received, says, made⟩ := settled_exchange run here
  exact ⟨_, exchange_of_called carried made, rfl, chargeCall_isCharge askable, says.answersWith⟩

end theorems

end Wandler.Shop
