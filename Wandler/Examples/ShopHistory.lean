/-
What the clients of the shop and the payment provider can rely on.

The theorems are about what clients see, `history`, and what went over the connections to the
provider, `exchanges`. They do not mention the actions and the state of the model. For a program
that serves the shop, `history` and `exchanges` are those of all its nodes together, over all their
crashes and restarts, if it is proved that they are of one run of the model (`Serves`).

* Who may see and place orders: `orders_need_login`, `no_order_after_logout`.
* Tenants are apart: `shown_order_was_placed`. That other tenants change nothing for a tenant is in
  `Wandler/Examples/ShopTenants.lean`.
* One key is one order: `one_amount`, `one_outcome`, `shown_amount`, `accepted_order_stays`,
  `settled_order_stays`, `settled_put_stays`.
* The provider: `charges_are_for_orders`, `settled_by_provider`, `shown_outcome_by_provider`.

All are about safety: a shop that answers nobody satisfies them. To read them, read
`Wandler/Examples/Shop.lean`, the first section here, and the statements.
-/
module

public import Wandler.Dial.App
public import Wandler.Examples.ShopFacts

@[expose] public section

noncomputable section

namespace Wandler.Shop

open Perennial

/-! ## Words for what clients see -/

/-- Clients see `history` while `exchanges` goes over the connections to the provider, in one run of
the shop, which had no sessions and no orders at first. -/
def Serves (settings : Settings) (history : List Event) (exchanges : List Exchange) : Prop :=
  Wf history ∧ (app settings).ProducesWithCalls WithCalls.calls history exchanges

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

/-- `user` got `token`: the answer to a login of `user` sets it as the cookie. -/
def GotToken (history : List Event) (user : UserName) (token : Token) : Prop :=
  ∃ (loginId : ReqId) (login : Request) (answer : Response),
    .req loginId login ∈ history ∧ IsLogin login user ∧
    .resp loginId answer ∈ history ∧ sessionCookie token ∈ answer.fields

/-- Nobody got `token` but users of `tenant`. So whoever sends it is a user of `tenant`, or has it
from one, or has guessed it. -/
def OnlyFor (settings : Settings) (history : List Event) (token : Token) (tenant : TenantName) :
    Prop :=
  ∀ user : UserName, GotToken history user token → settings.tenantOf user = some tenant

/-- The request `requestId` is `request`, with a token that a user of `tenant` got, and `response` is
the answer. -/
structure Answered (settings : Settings) (history : List Event) (tenant : TenantName)
    (requestId : ReqId) (request : Request) (response : Response) : Prop where
  arrived : .req requestId request ∈ history
  session : ∃ user : UserName,
    GotToken history user (tokenOf request) ∧ settings.tenantOf user = some tenant
  answered : .resp requestId response ∈ history

/-! ## From what clients see to the run -/

section proofs
variable {settings : Settings} {trace : List (TraceItem (app settings))}
  {state : WithCalls State} {pending : (app settings).Pending}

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

theorem GotToken.issued (run : (app settings).Run trace state pending) (wf : Wf (httpEvents trace))
    {user : UserName} {token : Token} (got : GotToken (wire (httpEvents trace)) user token) :
    ∃ (loginId : ReqId) (password : Password) (stateBefore : State),
      Did trace loginId (.login user password) (.issued token) stateBefore := by
  obtain ⟨loginId, login, response, arrived, isLogin, sent, cookie⟩ := got
  have arrived := mem_wire_req.1 arrived
  obtain ⟨answer, sent', rfl⟩ := answer_of_sent wf arrived isLogin.notHead sent
  obtain ⟨stateBefore, did⟩ :=
    login_answered run wf arrived isLogin.1 isLogin.2 sent' (cookie_of_sent cookie)
  exact ⟨loginId, _, stateBefore, did⟩

/-- A token with which a request has acted for `tenant` is one of `tenant`. -/
theorem onlyFor (run : (app settings).Run trace state pending) (wf : Wf (httpEvents trace))
    {requestId : ReqId} {action : Action} {result : Result} {stateBefore : State}
    (did : Did trace requestId action result stateBefore) {token : Token} {tenant : TenantName}
    (acts : stateBefore.tenantOf settings token = some tenant) :
    OnlyFor settings (wire (httpEvents trace)) token tenant := by
  intro user got
  obtain ⟨loginId, password, stateAtLogin, issued⟩ := got.issued run wf
  obtain ⟨user', session, ofTenant⟩ := State.tenantOf_eq.1 acts
  cases same_user run issued did session
  exact ofTenant

/-- A user of `tenant` acts for `tenant`. -/
theorem Answered.acts {tenant : TenantName} {requestId : ReqId} {request : Request}
    {response : Response}
    (answered : Answered settings (wire (httpEvents trace)) tenant requestId request response)
    (run : (app settings).Run trace state pending) (wf : Wf (httpEvents trace))
    {actorId : ReqId} {action : Action} {result : Result} {stateBefore : State}
    (did : Did trace actorId action result stateBefore) {tenant' : TenantName}
    (acts : stateBefore.tenantOf settings (tokenOf request) = some tenant') : tenant' = tenant := by
  obtain ⟨user, got, ofTenant⟩ := answered.session
  have := onlyFor run wf did acts user got
  rw [ofTenant] at this
  cases this
  rfl

theorem Answered.place (run : (app settings).Run trace state pending) (wf : Wf (httpEvents trace))
    {tenant : TenantName} {requestId : ReqId} {request : Request} {response : Response}
    (answered : Answered settings (wire (httpEvents trace)) tenant requestId request response)
    {key : OrderKey} (isPlace : IsPlace request key) :
    ∃ answer : Response, response.status = answer.status ∧ response.body = answer.body ∧
      PlaceAnswer settings trace requestId (tokenOf request) key request.body answer := by
  have arrived := mem_wire_req.1 answered.arrived
  obtain ⟨answer, sent, rfl⟩ := answer_of_sent wf arrived isPlace.notHead answered.answered
  exact ⟨answer, rfl, rfl, place_answered run wf arrived isPlace.1 isPlace.2.1 isPlace.2.2 sent⟩

theorem Answered.read (run : (app settings).Run trace state pending) (wf : Wf (httpEvents trace))
    {tenant : TenantName} {requestId : ReqId} {request : Request} {response : Response}
    (answered : Answered settings (wire (httpEvents trace)) tenant requestId request response)
    {key : OrderKey} (isRead : IsRead request key) :
    ∃ answer : Response, response.status = answer.status ∧ response.body = answer.body ∧
      ReadAnswer settings trace requestId (tokenOf request) key answer := by
  have arrived := mem_wire_req.1 answered.arrived
  obtain ⟨answer, sent, rfl⟩ := answer_of_sent wf arrived isRead.notHead answered.answered
  exact ⟨answer, rfl, rfl, read_answered run wf arrived isRead.1 isRead.2.1 isRead.2.2 sent⟩

theorem line_injective {outcome outcome' : Outcome} (same : outcome.line = outcome'.line) :
    outcome = outcome' := by
  cases outcome <;> cases outcome' <;> first | rfl | exact absurd same (by decide)

/-- What a `PUT` that was accepted has learned. -/
theorem Answered.learned (run : (app settings).Run trace state pending)
    (wf : Wf (httpEvents trace)) {tenant : TenantName} {requestId : ReqId} {request : Request}
    {response : Response}
    (answered : Answered settings (wire (httpEvents trace)) tenant requestId request response)
    {key : OrderKey} (isPlace : IsPlace request key) :
    (response.status ∈ [200, 202, 402] →
      Learned trace requestId (HasAmount (tenant, key) request.body)) ∧
    ∀ outcome : Outcome, response.body = outcome.line → response.status ∈ [200, 202, 402] ∧
      Learned trace requestId (IsSettled (tenant, key) outcome) := by
  obtain ⟨answer, status, body, says⟩ := answered.place run wf isPlace
  rw [status, body]
  cases says with
  | refused refused =>
    simp only [Refused, List.mem_cons, List.not_mem_nil, or_false] at refused
    rcases refused with rfl | rfl | rfl <;>
      exact ⟨fun h => absurd h (by decide), fun outcome h => by cases outcome <;> cases h⟩
  | conflict _ _ =>
    exact ⟨fun h => absurd h (by decide), fun outcome h => by cases outcome <;> cases h⟩
  | @settled _ stateBefore settledAs did session here =>
    cases answered.acts run wf did session
    have learned {fact : State → Prop} (known : fact stateBefore) :
        Learned trace requestId fact :=
      ⟨_, _, _, did, fun _ step => by cases step; exact known⟩
    refine ⟨fun _ => learned ⟨_, here⟩, fun outcome same =>
      ⟨by cases settledAs <;> decide, learned ?_⟩⟩
    have same : settledAs.line = outcome.line := by rw [← same]; cases settledAs <;> rfl
    cases line_injective same
    exact ⟨_, here⟩
  | pending did =>
    obtain ⟨session, learned⟩ := did.charge_learns run
    cases answered.acts run wf did session
    exact ⟨fun _ => learned, fun outcome h => by cases outcome <;> cases h⟩
  | @settles _ _ settledAs did settled =>
    obtain ⟨session, learned⟩ := did.charge_learns run
    cases answered.acts run wf did session
    refine ⟨fun _ => learned, fun outcome same => ⟨by cases settledAs <;> decide, ?_⟩⟩
    have same : settledAs.line = outcome.line := by rw [← same]; cases settledAs <;> rfl
    cases line_injective same
    exact settled

/-- The run until a response has left. -/
theorem run_until (run : (app settings).Run trace state pending) (wf : Wf (httpEvents trace))
    {past rest : List Event} {requestId : ReqId} {request : Request} {response : Response}
    (order : wire (httpEvents trace) = past ++ .resp requestId response :: rest)
    (arrived : .req requestId request ∈ past) (notHead : request.method ≠ ascii "HEAD") :
    ∃ (earlier later : List (TraceItem (app settings))) (answer : Response) (state' : WithCalls State)
      (pending' : (app settings).Pending),
      trace = earlier ++ later ∧ (app settings).Run earlier state' pending' ∧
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

theorem order_line_injective {order order' : Order} (same : order.line = order'.line) :
    order = order' := by
  obtain ⟨amount, orderState⟩ := order
  obtain ⟨amount', orderState'⟩ := order'
  have same := List.append_cancel_right same
  rcases orderState with _ | _ | _ <;> rcases orderState' with _ | _ | _ <;>
    simp [OrderState.text, Outcome.text, ascii] at same <;> rw [same]

/-- A settled order was settled by the provider. -/
theorem settled_exchange (run : (app settings).Run trace state pending) {tenant : TenantName}
    {key : OrderKey} {amount : Amount} {outcome : Outcome}
    (here : state.value.orders !! (tenant, key) = some ⟨amount, .settled outcome⟩) :
    (⟨chargeCall tenant key amount, .answered outcome.line⟩ : Called) ∈ state.calls := by
  obtain ⟨settleId, _, settles⟩ := settled_from_settle (fun _ => rfl) run ⟨_, here⟩
  obtain ⟨request, _, -, -, placed, made⟩ := settle_from_provider run settles
  obtain ⟨_, here'⟩ := (placed.charge_learns run).2.now (hasAmount_lasts _ _) run
  rw [here] at here'
  cases here'
  exact made

end proofs

section theorems
variable {settings : Settings} {history : List Event} {exchanges : List Exchange}

/-! ## Who may see and place orders -/

/-- Before an answer that says anything about an order, a user with a tenant has logged in with the
right password. Nobody else got the token that the request has. The answers 400, 403 and 503 say
nothing about an order. -/
theorem orders_need_login (serves : Serves settings history exchanges) {past rest : List Event}
    {requestId : ReqId} {request : Request} {key : OrderKey} {response : Response}
    (answered : history = past ++ .resp requestId response :: rest)
    (arrived : .req requestId request ∈ past) (asks : IsPlace request key ∨ IsRead request key)
    (notRefused : response.status ∉ [400, 403, 503]) :
    ∃ (loginId : ReqId) (login : Request) (user : UserName) (tenant : TenantName),
      .req loginId login ∈ past ∧ IsLogin login user ∧
      settings.passwordOf user = some login.body ∧ settings.tenantOf user = some tenant ∧
      ∀ other : UserName, GotToken history other (tokenOf request) → other = user := by
  obtain ⟨wf, trace, state, pending, run, rfl, -⟩ := serves
  have wf := (wf_wire _).1 wf
  obtain ⟨earlier, later, answer, _, _, rfl, runBefore, wfBefore, arrived', sent, status, -, inPast⟩ :=
    run_until run wf answered arrived (asks.elim IsPlace.notHead IsRead.notHead)
  have notRefused : ¬ Refused answer := fun refused => notRefused (by
    simp only [Refused, List.mem_cons, List.not_mem_nil, or_false] at refused
    rw [status]
    rcases refused with rfl | rfl | rfl <;> decide)
  obtain ⟨action, result, stateBefore, tenant, did, acts⟩ :
      ∃ (action : Action) (result : Result) (stateBefore : State) (tenant : TenantName),
        Did earlier requestId action result stateBefore ∧
        stateBefore.tenantOf settings (tokenOf request) = some tenant := by
    rcases asks with ⟨method, path, nonempty⟩ | ⟨method, path, nonempty⟩
    · cases place_answered runBefore wfBefore arrived' method path nonempty sent with
      | refused refused => exact absurd refused notRefused
      | conflict did acts => exact ⟨_, _, _, _, did, acts⟩
      | settled did acts _ => exact ⟨_, _, _, _, did, acts⟩
      | pending did => exact ⟨_, _, _, _, did, (did.charge_learns runBefore).1⟩
      | settles did _ => exact ⟨_, _, _, _, did, (did.charge_learns runBefore).1⟩
    · cases read_answered runBefore wfBefore arrived' method path nonempty sent with
      | refused refused => exact absurd refused notRefused
      | missing did acts _ => exact ⟨_, _, _, _, did, acts⟩
      | shown did acts _ => exact ⟨_, _, _, _, did, acts⟩
  obtain ⟨user, session, ofTenant⟩ := State.tenantOf_eq.1 acts
  obtain ⟨past', rest', _, _, _, rfl, runAt, -⟩ := did.before runBefore
  obtain ⟨loginId, password, _, right, login⟩ := session_from_login (fun _ => rfl) runAt session
  obtain ⟨request', arrivedLogin, method, path, rfl⟩ := login.asked runAt
  refine ⟨loginId, request', user, tenant, inPast _ _ ?_, ⟨method, path⟩, right, ofTenant, ?_⟩
  · rw [httpEvents_append]; exact List.mem_append_left _ arrivedLogin
  · intro other got
    obtain ⟨_, _, _, issued⟩ := got.issued run wf
    exact (same_user run issued (did.append later) session).symm

/-- After the answer to a logout has left, a request with the same token gets nothing and places
nothing. -/
theorem no_order_after_logout (serves : Serves settings history exchanges)
    {logoutId laterId : ReqId} {logout later : Request} {loggedOut response : Response}
    {key : OrderKey} (logoutArrived : .req logoutId logout ∈ history) (isLogout : IsLogout logout)
    (logoutAnswered : .resp logoutId loggedOut ∈ history) (succeeded : loggedOut.status = 200)
    (after : ArrivesAfter history laterId logoutId) (arrived : .req laterId later ∈ history)
    (asks : IsPlace later key ∨ IsRead later key) (sameToken : tokenOf later = tokenOf logout)
    (answered : .resp laterId response ∈ history) : response.status ∈ [400, 403, 503] := by
  obtain ⟨wf, trace, state, pending, run, rfl, -⟩ := serves
  have wf := (wf_wire _).1 wf
  have logoutArrived := mem_wire_req.1 logoutArrived
  have arrived := mem_wire_req.1 arrived
  obtain ⟨_, logoutSent, rfl⟩ := answer_of_sent wf logoutArrived isLogout.notHead logoutAnswered
  obtain ⟨answer, sent, rfl⟩ :=
    answer_of_sent wf arrived (asks.elim IsPlace.notHead IsRead.notHead) answered
  have ended := logout_answered run wf logoutArrived isLogout.1 isLogout.2 logoutSent succeeded
  obtain ⟨past, rest, rfl, before, afterwards⟩ := acts_apart run wf (arrivesAfter_of_sent after)
  have noTenant {action : Action} {result : Result} {stateBefore : State} {tenant : TenantName}
      (did : Did (past ++ rest) laterId action result stateBefore)
      (acts : stateBefore.tenantOf settings (tokenOf later) = some tenant) : False := by
    have ended := (before _ ended).later (ended_lasts _) run (afterwards _ _ _ did)
    obtain ⟨user, session, -⟩ := State.tenantOf_eq.1 acts
    rw [sameToken, ended] at session
    cases session
  have refused : Refused answer := by
    rcases asks with ⟨method, path, nonempty⟩ | ⟨method, path, nonempty⟩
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
  simp only [Refused, List.mem_cons, List.not_mem_nil, or_false] at refused
  rcases refused with rfl | rfl | rfl <;> decide

/-! ## Tenants are apart -/

/-- A `GET` shows an order of the tenant of its own token: before the answer, a `PUT` with this key
and the amount that is shown has arrived, with a token of the same tenant. -/
theorem shown_order_was_placed (serves : Serves settings history exchanges) {past rest : List Event}
    {readId : ReqId} {read : Request} {key : OrderKey} {response : Response}
    (answered : history = past ++ .resp readId response :: rest)
    (arrived : .req readId read ∈ past) (isRead : IsRead read key) (ok : response.status = 200) :
    ∃ (tenant : TenantName) (order : Order) (placeId : ReqId) (place : Request),
      OnlyFor settings history (tokenOf read) tenant ∧ response.body = order.line ∧
      .req placeId place ∈ past ∧ IsPlace place key ∧ place.body = order.amount ∧
      OnlyFor settings history (tokenOf place) tenant := by
  obtain ⟨wf, trace, state, pending, run, rfl, -⟩ := serves
  have wf := (wf_wire _).1 wf
  obtain ⟨earlier, later, answer, _, _, rfl, runBefore, wfBefore, arrived', sent, status, body,
    inPast⟩ := run_until run wf answered arrived isRead.notHead
  rw [status] at ok
  cases read_answered runBefore wfBefore arrived' isRead.1 isRead.2.1 isRead.2.2 sent with
  | refused refused =>
    simp only [Refused, List.mem_cons, List.not_mem_nil, or_false] at refused
    rcases refused with rfl | rfl | rfl <;> cases ok
  | missing _ _ _ => cases ok
  | @shown tenant _ order did acts here =>
    obtain ⟨past', rest', calls, _, _, rfl, runAt, -⟩ := did.before runBefore
    obtain ⟨placeId, token, _, placed, acts'⟩ := order_from_place (fun _ => rfl) runAt here
    obtain ⟨place, placeArrived, method, path, nonempty, rfl, amount, -, -⟩ := placed.asked runAt
    refine ⟨tenant, order, placeId, place, onlyFor run wf (did.append _) acts, body,
      inPast _ _ ?_, ⟨method, path, nonempty⟩, amount, ?_⟩
    · rw [httpEvents_append]; exact List.mem_append_left _ placeArrived
    · exact onlyFor run wf ((placed.append _).append _) acts'

/-! ## One key is one order

A `PUT` is accepted if the answer is 200, 202 or 402. `202 pending` says that the order is placed,
and that the shop does not know yet how it is settled. -/

section orders
variable {tenant : TenantName} {key : OrderKey} {firstId secondId : ReqId} {first second : Request}
  {firstResponse secondResponse : Response}

/-- All the `PUT`s with one key that a tenant is told are accepted have the same amount. -/
theorem one_amount (serves : Serves settings history exchanges)
    (firstAnswered : Answered settings history tenant firstId first firstResponse)
    (firstPlaces : IsPlace first key) (firstAccepted : firstResponse.status ∈ [200, 202, 402])
    (secondAnswered : Answered settings history tenant secondId second secondResponse)
    (secondPlaces : IsPlace second key) (secondAccepted : secondResponse.status ∈ [200, 202, 402]) :
    first.body = second.body := by
  obtain ⟨wf, trace, state, pending, run, rfl, -⟩ := serves
  have wf := (wf_wire _).1 wf
  obtain ⟨_, here⟩ := ((firstAnswered.learned run wf firstPlaces).1 firstAccepted).now
    (hasAmount_lasts _ _) run
  obtain ⟨_, here'⟩ := ((secondAnswered.learned run wf secondPlaces).1 secondAccepted).now
    (hasAmount_lasts _ _) run
  rw [here] at here'
  exact congrArg Order.amount (Option.some.inj here')

/-- No order is both `paid` and `declined`: all answers that say one of the two say the same. -/
theorem one_outcome (serves : Serves settings history exchanges) {outcome outcome' : Outcome}
    (firstAnswered : Answered settings history tenant firstId first firstResponse)
    (firstPlaces : IsPlace first key) (firstSays : firstResponse.body = outcome.line)
    (secondAnswered : Answered settings history tenant secondId second secondResponse)
    (secondPlaces : IsPlace second key) (secondSays : secondResponse.body = outcome'.line) :
    outcome = outcome' := by
  obtain ⟨wf, trace, state, pending, run, rfl, -⟩ := serves
  have wf := (wf_wire _).1 wf
  obtain ⟨_, here⟩ := ((firstAnswered.learned run wf firstPlaces).2 _ firstSays).2.now
    (isSettled_lasts _ _) run
  obtain ⟨_, here'⟩ := ((secondAnswered.learned run wf secondPlaces).2 _ secondSays).2.now
    (isSettled_lasts _ _) run
  rw [here] at here'
  cases here'
  rfl

/-- A `GET` shows the amount of the `PUT` that was accepted, whichever of the two came first. -/
theorem shown_amount (serves : Serves settings history exchanges)
    (firstAnswered : Answered settings history tenant firstId first firstResponse)
    (places : IsPlace first key) (accepted : firstResponse.status ∈ [200, 202, 402])
    (secondAnswered : Answered settings history tenant secondId second secondResponse)
    (reads : IsRead second key) (shown : secondResponse.status = 200) :
    ∃ orderState : OrderState, secondResponse.body = Order.line ⟨first.body, orderState⟩ := by
  obtain ⟨wf, trace, state, pending, run, rfl, -⟩ := serves
  have wf := (wf_wire _).1 wf
  obtain ⟨_, here⟩ := ((firstAnswered.learned run wf places).1 accepted).now
    (hasAmount_lasts _ _) run
  obtain ⟨answer, status, body, says⟩ := secondAnswered.read run wf reads
  rw [status] at shown
  rw [body]
  cases says with
  | refused refused => exact absurd shown (refused.status_ne (by decide))
  | missing _ _ _ => cases shown
  | @shown _ _ order did acts here' =>
    cases secondAnswered.acts run wf did acts
    obtain ⟨amount, orderState⟩ := order
    obtain ⟨_, here''⟩ := Learned.now (fact := HasAmount (tenant, key) amount)
      ⟨_, _, _, did, fun _ step => by cases step; exact ⟨_, here'⟩⟩ (hasAmount_lasts _ _) run
    rw [here] at here''
    cases congrArg Order.amount (Option.some.inj here'')
    exact ⟨orderState, rfl⟩

/-- An order that was accepted is not lost: a `GET` that arrives later shows it, or is refused. -/
theorem accepted_order_stays (serves : Serves settings history exchanges)
    (firstAnswered : Answered settings history tenant firstId first firstResponse)
    (places : IsPlace first key) (accepted : firstResponse.status ∈ [200, 202, 402])
    (after : ArrivesAfter history secondId firstId)
    (secondAnswered : Answered settings history tenant secondId second secondResponse)
    (reads : IsRead second key) :
    (∃ orderState : OrderState, secondResponse.body = Order.line ⟨first.body, orderState⟩) ∨
      secondResponse.status ∈ [400, 403, 503] := by
  by_cases shown : secondResponse.status = 200
  · exact .inl (shown_amount serves firstAnswered places accepted secondAnswered reads shown)
  refine .inr ?_
  obtain ⟨wf, trace, state, pending, run, rfl, -⟩ := serves
  have wf := (wf_wire _).1 wf
  have learned := (firstAnswered.learned run wf places).1 accepted
  obtain ⟨answer, status, -, says⟩ := secondAnswered.read run wf reads
  rw [status] at shown ⊢
  cases says with
  | refused refused => exact refused.status
  | shown _ _ _ => exact absurd rfl shown
  | missing did acts none =>
    cases secondAnswered.acts run wf did acts
    obtain ⟨past, rest, rfl, before, afterwards⟩ := acts_apart run wf (arrivesAfter_of_sent after)
    obtain ⟨_, here⟩ :=
      (before _ learned).later (hasAmount_lasts _ _) run (afterwards _ _ _ did)
    rw [none] at here
    cases here

/-- Once an answer has said `paid` or `declined`, a `GET` that arrives later says the same, or is
refused. -/
theorem settled_order_stays (serves : Serves settings history exchanges) {outcome : Outcome}
    (firstAnswered : Answered settings history tenant firstId first firstResponse)
    (places : IsPlace first key) (says : firstResponse.body = outcome.line)
    (after : ArrivesAfter history secondId firstId)
    (secondAnswered : Answered settings history tenant secondId second secondResponse)
    (reads : IsRead second key) :
    secondResponse.body = Order.line ⟨first.body, .settled outcome⟩ ∨
      secondResponse.status ∈ [400, 403, 503] := by
  obtain ⟨wf, trace, state, pending, run, rfl, -⟩ := serves
  have wf := (wf_wire _).1 wf
  have learned := firstAnswered.learned run wf places
  obtain ⟨accepted, settled⟩ := learned.2 _ says
  have amount := learned.1 accepted
  obtain ⟨answer, status, body, says⟩ := secondAnswered.read run wf reads
  rw [status, body]
  obtain ⟨past, rest, rfl, before, afterwards⟩ := acts_apart run wf (arrivesAfter_of_sent after)
  have here {action : Action} {result : Result} {stateBefore : State}
      (did : Did (past ++ rest) secondId action result stateBefore) :
      stateBefore.orders !! (tenant, key) = some ⟨first.body, .settled outcome⟩ :=
    order_known ((before _ amount).later (hasAmount_lasts _ _) run (afterwards _ _ _ did))
      ((before _ settled).later (isSettled_lasts _ _) run (afterwards _ _ _ did))
  cases says with
  | refused refused => exact .inr refused.status
  | missing did acts none =>
    cases secondAnswered.acts run wf did acts
    rw [here did] at none
    cases none
  | shown did acts here' =>
    cases secondAnswered.acts run wf did acts
    rw [here did] at here'
    cases here'
    exact .inl rfl

/-- And so does a `PUT` that arrives later, if it has the same amount. With another amount it gets
409, or 400 if it is no amount at all. -/
theorem settled_put_stays (serves : Serves settings history exchanges) {outcome : Outcome}
    (firstAnswered : Answered settings history tenant firstId first firstResponse)
    (firstPlaces : IsPlace first key) (says : firstResponse.body = outcome.line)
    (after : ArrivesAfter history secondId firstId)
    (secondAnswered : Answered settings history tenant secondId second secondResponse)
    (secondPlaces : IsPlace second key) :
    (secondResponse.body = outcome.line ∧ second.body = first.body) ∨
      (secondResponse.status = 409 ∧ second.body ≠ first.body) ∨
      secondResponse.status ∈ [400, 403, 503] := by
  obtain ⟨wf, trace, state, pending, run, rfl, -⟩ := serves
  have wf := (wf_wire _).1 wf
  have learned := firstAnswered.learned run wf firstPlaces
  obtain ⟨accepted, settled⟩ := learned.2 _ says
  have amount := learned.1 accepted
  obtain ⟨answer, status, body, says⟩ := secondAnswered.place run wf secondPlaces
  rw [status, body]
  obtain ⟨past, rest, rfl, before, afterwards⟩ := acts_apart run wf (arrivesAfter_of_sent after)
  have here {action : Action} {result : Result} {stateBefore : State}
      (did : Did (past ++ rest) secondId action result stateBefore) :
      stateBefore.orders !! (tenant, key) = some ⟨first.body, .settled outcome⟩ :=
    order_known ((before _ amount).later (hasAmount_lasts _ _) run (afterwards _ _ _ did))
      ((before _ settled).later (isSettled_lasts _ _) run (afterwards _ _ _ did))
  have notCharged {tenant' : TenantName} {stateBefore : State}
      (did : Did (past ++ rest) secondId (.place (tokenOf second) key second.body) (.charge tenant')
        stateBefore) : False := by
    have acts := (did.charge_learns run).1
    cases secondAnswered.acts run wf did acts
    have here := here did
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
  | settled did acts here' =>
    cases secondAnswered.acts run wf did acts
    rw [here did] at here'
    have same := Option.some.inj here'
    have sameAmount : first.body = second.body := congrArg Order.amount same
    have sameOutcome := OrderState.settled.inj (congrArg Order.state same)
    refine .inl ⟨?_, sameAmount.symm⟩
    rw [← sameOutcome]
    cases outcome <;> rfl
  | conflict did acts =>
    cases secondAnswered.acts run wf did acts
    have here := here did
    obtain ⟨_, step⟩ := did.step run
    cases step with
    | placeConflict acts' here' differs =>
      rw [acts] at acts'
      cases acts'
      rw [here] at here'
      cases Option.some.inj here'
      exact .inr (.inl ⟨rfl, fun same => differs same.symm⟩)

end orders

/-! ## The provider -/

/-- Every connection that the shop opens is to the provider and for an order: a `PUT` of the order
has arrived. What the shop sends there is the line for the order, or the start of it. An order has
one amount, so all that is ever sent for it is one line, and the provider can tell that it is the
same order. -/
theorem charges_are_for_orders (serves : Serves settings history exchanges) :
    ∃ amountOf : TenantName → OrderKey → Amount, ∀ exchange ∈ exchanges,
      exchange.address = ascii "localhost:8081" ∧
      ∃ (tenant : TenantName) (key : OrderKey) (placeId : ReqId) (place : Request),
        exchange.sent <+: (chargeCall tenant key (amountOf tenant key)).message ∧
        .req placeId place ∈ history ∧ IsPlace place key ∧ place.body = amountOf tenant key ∧
        IsKey key ∧ IsAmount place.body ∧ OnlyFor settings history (tokenOf place) tenant := by
  obtain ⟨wf, trace, state, pending, run, rfl, carried⟩ := serves
  have wf := (wf_wire _).1 wf
  refine ⟨fun tenant key => ((state.value.orders !! (tenant, key)).map Order.amount).getD [],
    fun exchange opened => ?_⟩
  obtain ⟨called, made, carries⟩ := forall₂_left carried opened
  obtain ⟨placeId, place, tenant, key, _, arrived, asks, placed, asked⟩ := call_from_place run made
  obtain ⟨acts, learned⟩ := placed.charge_learns run
  obtain ⟨_, here⟩ := learned.now (hasAmount_lasts _ _) run
  have address := carries.address
  have message := carries.message
  rw [asked] at address message
  obtain ⟨method, path, nonempty, -, -, isKey, isAmount⟩ := asks
  refine ⟨address, tenant, key, placeId, place, ?_, mem_wire_req.2 arrived,
    ⟨method, path, nonempty⟩, ?_, isKey, isAmount, onlyFor run wf placed acts⟩
  · simpa only [here, Option.map_some, Option.getD_some] using message
  · simp only [here, Option.map_some, Option.getD_some]

/-- If a `PUT` is answered `paid`, or `declined`, the provider has said so about the order with this
amount. -/
theorem settled_by_provider (serves : Serves settings history exchanges) {placeId : ReqId}
    {place : Request} {key : OrderKey} {response : Response} {outcome : Outcome}
    (arrived : .req placeId place ∈ history) (isPlace : IsPlace place key)
    (answered : .resp placeId response ∈ history) (says : response.body = outcome.line) :
    ∃ tenant : TenantName, OnlyFor settings history (tokenOf place) tenant ∧
      (⟨ascii "localhost:8081", (chargeCall tenant key place.body).message, outcome.line⟩ : Exchange)
        ∈ exchanges := by
  obtain ⟨wf, trace, state, pending, run, rfl, carried⟩ := serves
  have wf := (wf_wire _).1 wf
  have arrived := mem_wire_req.1 arrived
  obtain ⟨answer, sent, rfl⟩ := answer_of_sent wf arrived isPlace.notHead answered
  replace says : answer.body = outcome.line := says
  have settled {tenant : TenantName} (amount : HasAmount (tenant, key) place.body state.value)
      (settled : IsSettled (tenant, key) outcome state.value) :
      (⟨ascii "localhost:8081", (chargeCall tenant key place.body).message, outcome.line⟩ :
        Exchange) ∈ exchanges :=
    exchange_of_called carried (settled_exchange run (order_known amount settled))
  cases place_answered run wf arrived isPlace.1 isPlace.2.1 isPlace.2.2 sent with
  | refused refused =>
    simp only [Refused, List.mem_cons, List.not_mem_nil, or_false] at refused
    rcases refused with rfl | rfl | rfl <;> cases outcome <;> cases says
  | conflict _ _ => cases outcome <;> cases says
  | pending _ => cases outcome <;> cases says
  | @settled tenant _ settledAs did acts here =>
    have same : settledAs.line = outcome.line := by rw [← says]; cases settledAs <;> rfl
    cases line_injective same
    refine ⟨tenant, onlyFor run wf did acts, settled ?_ ?_⟩
    · exact Learned.now ⟨_, _, _, did, fun _ step => by cases step; exact ⟨_, here⟩⟩
        (hasAmount_lasts _ _) run
    · exact Learned.now ⟨_, _, _, did, fun _ step => by cases step; exact ⟨_, here⟩⟩
        (isSettled_lasts _ _) run
  | @settles tenant _ settledAs did learned =>
    have same : settledAs.line = outcome.line := by rw [← says]; cases settledAs <;> rfl
    cases line_injective same
    obtain ⟨acts, amount⟩ := did.charge_learns run
    exact ⟨tenant, onlyFor run wf did acts,
      settled (amount.now (hasAmount_lasts _ _) run) (learned.now (isSettled_lasts _ _) run)⟩

/-- If a `GET` shows that an order is `paid`, or `declined`, the provider has said so about the order
with the amount that is shown. -/
theorem shown_outcome_by_provider (serves : Serves settings history exchanges) {readId : ReqId}
    {read : Request} {key : OrderKey} {response : Response} {amount : Amount} {outcome : Outcome}
    (arrived : .req readId read ∈ history) (isRead : IsRead read key)
    (answered : .resp readId response ∈ history)
    (shows : response.body = Order.line ⟨amount, .settled outcome⟩) :
    ∃ tenant : TenantName, OnlyFor settings history (tokenOf read) tenant ∧
      (⟨ascii "localhost:8081", (chargeCall tenant key amount).message, outcome.line⟩ : Exchange)
        ∈ exchanges := by
  obtain ⟨wf, trace, state, pending, run, rfl, carried⟩ := serves
  have wf := (wf_wire _).1 wf
  have arrived := mem_wire_req.1 arrived
  obtain ⟨answer, sent, rfl⟩ := answer_of_sent wf arrived isRead.notHead answered
  replace shows : answer.body = Order.line ⟨amount, .settled outcome⟩ := shows
  cases read_answered run wf arrived isRead.1 isRead.2.1 isRead.2.2 sent with
  | refused refused =>
    simp only [Refused, List.mem_cons, List.not_mem_nil, or_false] at refused
    rcases refused with rfl | rfl | rfl <;> cases outcome <;> cases shows
  | missing _ _ _ => cases outcome <;> cases shows
  | @shown tenant _ order did acts here =>
    cases order_line_injective shows
    have learned {fact : State → Prop} (known : fact _) : Learned trace readId fact :=
      ⟨_, _, _, did, fun _ step => by cases step; exact known⟩
    have now := order_known
      ((learned (fact := HasAmount (tenant, key) amount) ⟨_, here⟩).now (hasAmount_lasts _ _) run)
      ((learned (fact := IsSettled (tenant, key) outcome) ⟨_, here⟩).now (isSettled_lasts _ _) run)
    exact ⟨tenant, onlyFor run wf did acts, exchange_of_called carried (settled_exchange run now)⟩

end theorems

end Wandler.Shop
