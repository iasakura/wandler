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
* The provider: `charges_are_for_orders`, `charge_lines_differ`, `settled_by_provider`.

All are about safety: a shop that answers nobody satisfies them. To read them, read
`Wandler/Examples/Shop.lean`, the first section here, and the statements. A run that shows that they
are about something, and what they do not say, is in `Wandler/Examples/ShopExample.lean`.
-/
module

public import Wandler.Dial.App
public import Wandler.Examples.ShopFacts

@[expose] public section

noncomputable section

namespace Wandler.Shop

open Perennial

/-! ## Words for what clients see -/

/-- Clients see `history` while `exchanges` goes over the connections that the shop opens, in one
run of the shop, which had no sessions and no orders at first. The payment provider is at the
address `provider`. -/
def Serves (settings : Settings) (provider : Bytes) (history : List Event)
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
    settings.passwordOf user = some login.body ∧ settings.tenantOf user = some tenant ∧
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
that is 200, 202 or 402: the order of the request is placed. -/
def SaysPlaced (key : OrderKey) (amount : Amount) (request : Request) (response : Response) : Prop :=
  (IsPlace request key ∧ request.body = amount ∧ response.status ∈ [200, 202, 402]) ∨
    (IsRead request key ∧ ∃ state : OrderState, response.body = Order.line ⟨amount, state⟩)

/-- The answer `response` to `request` says that the order `key` with `amount` is `outcome`, which is
`paid` or `declined`. -/
def SaysSettled (key : OrderKey) (amount : Amount) (outcome : Outcome) (request : Request)
    (response : Response) : Prop :=
  (IsPlace request key ∧ request.body = amount ∧ response.body = outcome.line) ∨
    (IsRead request key ∧ response.body = Order.line ⟨amount, .settled outcome⟩)

/-- The request `laterId` arrived after the answer to `firstId` had left. -/
def ArrivesAfter (history : List Event) (laterId firstId : ReqId) : Prop :=
  ∃ (past middle rest : List Event) (first : Response) (later : Request),
    history = past ++ .resp firstId first :: (middle ++ .req laterId later :: rest)

/-! ## From what clients see to the run -/

section proofs
variable {settings : Settings} {provider : Bytes}
  {trace : List (TraceItem (app settings provider))}
  {state : WithCalls State} {pending : (app settings provider).Pending}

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
  obtain ⟨earlier, rest, _, _, _, rfl, runAt, -⟩ := did.before runBefore
  obtain ⟨loginId, _, _, _, right, login⟩ := session_from_login (fun _ => rfl) runAt session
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
  says.elim (fun says => says.1.notHead) (fun says => says.1.notHead)

theorem SaysSettled.notHead {key : OrderKey} {amount : Amount} {outcome : Outcome}
    {request : Request} {response : Response}
    (says : SaysSettled key amount outcome request response) : request.method ≠ ascii "HEAD" :=
  says.elim (fun says => says.1.notHead) (fun says => says.1.notHead)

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

/-- A request whose answer says that there is an order has learned that there is. -/
theorem SaysPlaced.learned (says : SaysPlaced key amount request response)
    (run : (app settings provider).Run trace state pending) (wf : Wf (httpEvents trace))
    (arrived : .req requestId request ∈ httpEvents trace)
    (sent : .resp requestId response ∈ httpEvents trace) :
    ∃ tenant : TenantName, ActedFor settings trace requestId (tokenOf request) tenant ∧
      Learned trace requestId (HasAmount (tenant, key) amount) := by
  rcases says with ⟨⟨method, path, nonempty⟩, rfl, accepted⟩ |
    ⟨⟨method, path, nonempty⟩, orderState, shows⟩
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
  rcases says with ⟨⟨method, path, nonempty⟩, rfl, says⟩ | ⟨⟨method, path, nonempty⟩, shows⟩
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

end says

/-- The run until a response has left. -/
theorem run_until (run : (app settings provider).Run trace state pending)
    (wf : Wf (httpEvents trace))
    {past rest : List Event} {requestId : ReqId} {request : Request} {response : Response}
    (order : wire (httpEvents trace) = past ++ .resp requestId response :: rest)
    (arrived : .req requestId request ∈ past) (notHead : request.method ≠ ascii "HEAD") :
    ∃ (earlier later : List (TraceItem (app settings provider))) (answer : Response)
    (state' : WithCalls State)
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
  · rintro fact ⟨action, result, stateBefore, ⟨calls, here⟩, known⟩
    refine ⟨action, result, stateBefore, ⟨calls, ?_⟩, known⟩
    rcases List.mem_append.1 here with here | here
    · exact List.mem_append_left _ here
    · rcases List.mem_cons.1 here with here | here
      · cases here
      · exact absurd here (run.no_action_after_response wf _ _ _)
  · rintro action result stateBefore ⟨calls, here⟩
    refine ⟨calls, ?_⟩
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
    (here : state.value.orders !! (tenant, key) = some ⟨amount, .settled outcome⟩) :
    (⟨chargeCall provider tenant key amount, .answered outcome.line⟩ : Called) ∈ state.calls := by
  obtain ⟨settleId, _, settles⟩ := settled_from_settle (fun _ => rfl) run ⟨_, here⟩
  obtain ⟨request, _, _, -, -, placed, made⟩ := settle_from_provider run settles
  obtain ⟨_, here'⟩ := (placed.charge_learns run).2.now (hasAmount_lasts _ _) run
  rw [here] at here'
  cases here'
  exact made

end proofs

section theorems
variable {settings : Settings} {provider : Bytes} {history : List Event} {exchanges : List Exchange}

/-! ## Who may see and place orders -/

/-- Before an answer that says anything about an order, a user with a tenant has logged in with the
right password, and nobody else got the token that the request has. The answers 400, 403 and 503 say
nothing about an order. -/
theorem orders_need_login (serves : Serves settings provider history exchanges)
    {past rest : List Event}
    {requestId : ReqId} {request : Request} {key : OrderKey} {response : Response}
    (answered : history = past ++ .resp requestId response :: rest)
    (arrived : .req requestId request ∈ past) (asks : IsPlace request key ∨ IsRead request key)
    (notRefused : response.status ∉ [400, 403, 503]) :
    ∃ tenant : TenantName, LoggedIn settings history past (tokenOf request) tenant := by
  obtain ⟨wf, trace, state, pending, run, rfl, -⟩ := serves
  have wf := (wf_wire _).1 wf
  obtain ⟨earlier, later, answer, _, _, rfl, runBefore, wfBefore, arrived', sent, status, -, inPast⟩ :=
    run_until run wf answered arrived (asks.elim IsPlace.notHead IsRead.notHead)
  have notRefused : ¬ Refused answer := fun refused => notRefused (status ▸ refused.status)
  have loggedIn {action : Action} {result : Result} {now : Seconds} {stateBefore : State}
      {tenant : TenantName} (did : Did earlier requestId action result stateBefore)
      (acts : stateBefore.tenantOf settings (tokenOf request) now = some tenant) :
      ∃ tenant : TenantName, LoggedIn settings (wire (httpEvents (earlier ++ later))) past
        (tokenOf request) tenant := ⟨tenant, loggedIn run wf inPast did acts⟩
  rcases asks with ⟨method, path, nonempty⟩ | ⟨method, path, nonempty⟩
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

/-- After the answer to a logout has left, a request with the same token is told nothing. That it
places nothing either is `nothing_placed_after_logout`. -/
theorem no_order_after_logout (serves : Serves settings provider history exchanges)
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
  have noTenant {action : Action} {result : Result} {now : Seconds} {stateBefore : State}
      {tenant : TenantName} (did : Did (past ++ rest) laterId action result stateBefore)
      (acts : stateBefore.tenantOf settings (tokenOf later) now = some tenant) : False := by
    have ended := (before _ ended).later (ended_lasts _) run (afterwards _ _ _ did)
    obtain ⟨user, ends, session, -⟩ := State.tenantOf_eq.1 acts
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
  exact refused.status

/-- Nor does it place an order. This is about the actions in the run (`Did`), since a client that is
told 503 cannot know: the action has one of the two results that leave the orders as they were. -/
theorem nothing_placed_after_logout {trace : List (TraceItem (app settings provider))}
    {state : WithCalls State} {pending : (app settings provider).Pending}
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
    obtain ⟨past', rest', calls, _, _, rfl, runAt, -⟩ := did.before runBefore
    obtain ⟨placeId, token, _, _, placed, acts'⟩ := order_from_place (fun _ => rfl) runAt here
    obtain ⟨place, placeArrived, method, path, nonempty, rfl, amount, -, -⟩ := placed.asked runAt
    refine ⟨tenant, order, placeId, place, loggedIn run wf inPast did acts, body,
      inPast _ _ ?_, ⟨method, path, nonempty⟩, amount, ?_⟩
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
    exact .inl (.inr ⟨reads, orderState, rfl⟩)

/-- What a request finds that arrives after an answer that says that the order is settled. -/
theorem settled_before {trace : List (TraceItem (app settings provider))} {state : WithCalls State}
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
    exact .inl (.inr ⟨reads, rfl⟩)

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

end orders

/-! ## The provider -/

/-- Every connection that the shop opens is to the provider and for an order: a `PUT` of the order
has arrived. What the shop sends there is the line for the order, or the start of it. An order has
one amount, the one that the users of its tenant are told, so there is one line for it, however often
it is sent. That no other order has the same line is `charge_lines_differ`. -/
theorem charges_are_for_orders (serves : Serves settings provider history exchanges) :
    ∃ amountOf : TenantName → OrderKey → Amount,
      (∀ exchange ∈ exchanges, exchange.address = provider ∧
        ∃ (tenant : TenantName) (key : OrderKey) (placeId : ReqId) (place : Request),
          exchange.sent <+: (chargeCall provider tenant key (amountOf tenant key)).message ∧
          .req placeId place ∈ history ∧ IsPlace place key ∧ place.body = amountOf tenant key ∧
          IsKey key ∧ IsAmount place.body ∧
          LoggedIn settings history history (tokenOf place) tenant) ∧
      ∀ (tenant : TenantName) (key : OrderKey) (amount : Amount) (requestId : ReqId)
        (request : Request) (response : Response),
        Answered settings history tenant requestId request response →
          SaysPlaced key amount request response → amountOf tenant key = amount := by
  obtain ⟨wf, trace, state, pending, run, rfl, carried⟩ := serves
  have wf := (wf_wire _).1 wf
  refine ⟨fun tenant key => ((state.value.orders !! (tenant, key)).map Order.amount).getD [],
    fun exchange opened => ?_, fun tenant key amount requestId request response answered says => ?_⟩
  rotate_left
  · obtain ⟨_, here⟩ := (answered.placed run wf says).now (hasAmount_lasts _ _) run
    simp only [here, Option.map_some, Option.getD_some]
  obtain ⟨called, made, carries⟩ := forall₂_left carried opened
  obtain ⟨placeId, place, tenant, key, _, _, arrived, asks, placed, asked⟩ :=
    call_from_place run made
  obtain ⟨acts, learned⟩ := placed.charge_learns run
  obtain ⟨_, here⟩ := learned.now (hasAmount_lasts _ _) run
  have address := carries.address
  have message := carries.message
  rw [asked] at address message
  obtain ⟨method, path, nonempty, -, -, isKey, isAmount⟩ := asks
  refine ⟨address, tenant, key, placeId, place, ?_, mem_wire_req.2 arrived,
    ⟨method, path, nonempty⟩, ?_, isKey, isAmount, loggedIn_now run wf placed acts⟩
  · simpa only [here, Option.map_some, Option.getD_some] using message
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

/-- The lines for two orders differ, whatever the tenants are called. So the provider can tell which
order a line is for, and that it has had it before. -/
theorem charge_lines_differ {tenant tenant' : TenantName} {key key' : OrderKey}
    {amount amount' : Amount} (isKey : IsKey key) (isKey' : IsKey key') (isAmount : IsAmount amount)
    (isAmount' : IsAmount amount')
    (same : (chargeCall provider tenant key amount).message =
      (chargeCall provider tenant' key' amount').message) :
    tenant = tenant' ∧ key = key' ∧ amount = amount' := by
  have noSpace {key : OrderKey} (isKey : IsKey key) : (32 : Byte) ∉ key := fun space => by
    have := isKey.2.2 _ space; revert this; decide
  have noSpace' {amount : Amount} (isAmount : IsAmount amount) : (32 : Byte) ∉ amount :=
    fun space => by have := isAmount.2.2 _ space; revert this; decide
  have same := List.append_cancel_right same
  have words (tenant key amount : Bytes) :
      ascii "charge " ++ tenant ++ ascii " " ++ key ++ ascii " " ++ amount =
        (ascii "charge " ++ tenant ++ 32 :: key) ++ 32 :: amount := by
    rw [show ascii " " = [32] by decide]; simp only [List.append_assoc, List.cons_append,
      List.nil_append]
  rw [words, words] at same
  obtain ⟨before, sameAmount⟩ := last_word (noSpace' isAmount) (noSpace' isAmount') same
  obtain ⟨sameTenant, sameKey⟩ := last_word (noSpace isKey) (noSpace isKey') before
  exact ⟨List.append_cancel_left sameTenant, sameKey, sameAmount⟩

/-- If an answer says that an order is `paid`, or `declined`, the provider has said so about the order
with this key and this amount, for the tenant of the token. `history` and `exchanges` may end at any
moment, so this holds when the answer leaves: the provider has said so before. -/
theorem settled_by_provider (serves : Serves settings provider history exchanges)
    {requestId : ReqId}
    {request : Request} {key : OrderKey} {amount : Amount} {outcome : Outcome} {response : Response}
    (arrived : .req requestId request ∈ history) (answered : .resp requestId response ∈ history)
    (says : SaysSettled key amount outcome request response) :
    ∃ tenant : TenantName, LoggedIn settings history history (tokenOf request) tenant ∧
      { address := provider, sent := (chargeCall provider tenant key amount).message,
        received := outcome.line } ∈ exchanges := by
  obtain ⟨wf, trace, state, pending, run, rfl, carried⟩ := serves
  have wf := (wf_wire _).1 wf
  have arrived := mem_wire_req.1 arrived
  obtain ⟨answer, sent, rfl⟩ := answer_of_sent wf arrived says.notHead answered
  have says : SaysSettled key amount outcome request answer := says
  obtain ⟨tenant, ⟨_, _, _, _, did, acts⟩, hasAmount, isSettled⟩ := says.learned run wf arrived sent
  have here := order_known (hasAmount.now (hasAmount_lasts _ _) run)
    (isSettled.now (isSettled_lasts _ _) run)
  exact ⟨tenant, loggedIn_now run wf did acts, exchange_of_called carried (settled_exchange run here)⟩

end theorems

end Wandler.Shop
