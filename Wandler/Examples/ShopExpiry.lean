/-
Sessions of the shop end with time. This file has the theorems about that, of what clients see, for
every run of the model in `Wandler/Examples/Shop.lean`.

The model promises nothing of the clocks: the clock of a node may show any time, and the next moment
an earlier one. But each answer says in the field `shop-time` what the clock of its node showed to
the request. So the theorems can speak of these times:

* `accepted_in_time`: a session is used only while the clock of the node shows a time before its
  end. The end is what the clock showed at the login, plus the lifetime.
* `no_order_after_refusal`: once a request with the token of a login has got 403, the token is of no
  use, at any node, also at one whose clock is behind.

What this means in real time needs an assumption about the clocks, `ClocksWithin`: each is at most
`skew` seconds wrong. It is the only place where the shop needs one.

* `no_order_after_lifetime`: `lifetime + 2 * skew` seconds after the login the token is of no use. The
  skew counts twice, as two clocks may be wrong: that of the node of the login may be ahead, and that
  of the other node behind.

To read the theorems, read the first section, the first section of `Wandler/Examples/ShopHistory.lean`
and the statements. For the program and all its nodes they are in
`Wandler/Examples/ShopGuarantees.lean`.
-/
module

public import Wandler.Examples.ShopHistory

@[expose] public section

noncomputable section

namespace Wandler.Shop

open Perennial

/-! ## Words for what clients see -/

/-- A user got `token` with the login `loginId`, and the clock of the node showed `start` then. -/
def LoggedInAt (history : List Event) (loginId : ReqId) (token : Token) (start : Seconds) : Prop :=
  ∃ (login : Request) (user : UserName) (answer : Response),
    .req loginId login ∈ history ∧ IsLogin login user ∧ .resp loginId answer ∈ history ∧
      sessionCookie token ∈ answer.fields ∧ timeField start ∈ answer.fields

/-- The request is one that needs a session: a logout, or one that asks for an order or for a list
of orders. -/
def NeedsSession (request : Request) : Prop := IsLogout request ∨ AsksForOrders request

/-- The request `requestId` needs a session and came with `token`, and the answer was 403. -/
def TurnedAway (history : List Event) (requestId : ReqId) (token : Token) : Prop :=
  ∃ (request : Request) (answer : Response),
    .req requestId request ∈ history ∧ NeedsSession request ∧ tokenOf request = token ∧
      .resp requestId answer ∈ history ∧ answer.status = 403

/-- No clock was more than `skew` seconds wrong when a request read it. `timeOf` is the real time at
which each request did, in seconds since the start of 1970. -/
def ClocksWithin (skew : Seconds) (timeOf : ReqId → Seconds) (history : List Event) : Prop :=
  ∀ (requestId : ReqId) (answer : Response) (shown : Seconds),
    .resp requestId answer ∈ history → timeField shown ∈ answer.fields →
      shown ≤ timeOf requestId + skew ∧ timeOf requestId ≤ shown + skew

/-! ## From what clients see to the run -/

section proofs
variable {settings : Settings} {provider : Provider}
  {trace : List (TraceItem (app settings provider))}
  {state : AppState} {pending : (app settings provider).Pending}
  {requestId : ReqId} {request : Request} {answer : Response}

theorem time_of_sent {now : Seconds} (time : timeField now ∈ answer.sentFields) :
    timeField now ∈ answer.fields := by
  unfold Response.sentFields at time
  split at time
  · exact time
  · rcases List.mem_append.1 time with here | here
    · exact here
    · have same := congrArg (fun field : Field => field.name.length) (List.mem_singleton.1 here)
      exact absurd same (by simp [timeField, defaultType, ascii])

theorem sent_of_field {field : Field} (here : field ∈ answer.fields) : field ∈ answer.sentFields := by
  unfold Response.sentFields
  split
  · exact here
  · exact List.mem_append_left _ here

/-- The time that the answer to a login shows is that of the action. -/
theorem LoggedInAt.issued {loginId : ReqId} {token : Token} {start : Seconds}
    (loggedIn : LoggedInAt (wire (httpEvents trace)) loginId token start)
    (run : (app settings provider).Run trace state pending) (wf : Wf (httpEvents trace)) :
    ∃ (user : UserName) (password : Password) (stateBefore : State),
      Did trace loginId (.login user password start) (.issued token) stateBefore := by
  obtain ⟨login, user, _, arrived, isLogin, sent, cookie, time⟩ := loggedIn
  have arrived := mem_wire_req.1 arrived
  obtain ⟨answer, sent', rfl⟩ := answer_of_sent wf arrived isLogin.notHead sent
  obtain ⟨start', stateBefore, did, rfl⟩ :=
    login_answered run wf arrived isLogin.1 isLogin.2 sent' (cookie_of_sent cookie)
  have time := time_of_sent (answer := (Result.issued token).responseAt start') time
  rcases List.mem_cons.1 time with same | same
  · cases timeField_injective same
    exact ⟨user, _, stateBefore, did⟩
  · exact absurd (List.mem_singleton.1 same).symm (sessionCookie_ne_timeField token start)

/-- A request about an order that is told something has acted for a tenant, at the time that the
answer shows. -/
theorem told_acts (run : (app settings provider).Run trace state pending)
    (wf : Wf (httpEvents trace)) (arrived : .req requestId request ∈ httpEvents trace)
    (asks : AsksForOrders request)
    (sent : .resp requestId answer ∈ httpEvents trace)
    (told : answer.status ∉ [400, 403, 503]) :
    ∃ (action : Action) (result : Result) (stateBefore : State) (now : Seconds)
      (tenant : TenantName), Did trace requestId action result stateBefore ∧
      stateBefore.tenantOf settings (tokenOf request) now = some tenant ∧
      timeField now ∈ answer.fields := by
  have notRefused : ¬ Refused answer := fun refused => told refused.status
  rcases asks with ⟨key, ⟨method, path, nonempty⟩ | ⟨method, path, nonempty⟩⟩ | ⟨method, path⟩
  · cases place_answered run wf arrived method path nonempty sent with
    | refused refused => exact absurd refused notRefused
    | conflict did acts => exact ⟨_, _, _, _, _, did, acts, List.mem_cons_self⟩
    | settled did acts _ => exact ⟨_, _, _, _, _, did, acts, List.mem_cons_self⟩
    | pending did =>
      exact ⟨_, _, _, _, _, did, (did.charge_learns run).1, List.mem_cons_self⟩
    | settles did _ =>
      exact ⟨_, _, _, _, _, did, (did.charge_learns run).1, List.mem_cons_self⟩
  · cases read_answered run wf arrived method path nonempty sent with
    | refused refused => exact absurd refused notRefused
    | missing did acts _ => exact ⟨_, _, _, _, _, did, acts, List.mem_cons_self⟩
    | shown did acts _ => exact ⟨_, _, _, _, _, did, acts, List.mem_cons_self⟩
  · cases list_answered run wf arrived method path sent with
    | refused refused => exact absurd refused notRefused
    | shown _ did acts _ _ => exact ⟨_, _, _, _, _, did, acts, List.mem_cons_self⟩

/-- A request that was accepted has found a session, which was not over at the time that the answer
shows. -/
theorem accepted_acts (run : (app settings provider).Run trace state pending)
    (wf : Wf (httpEvents trace)) (arrived : .req requestId request ∈ httpEvents trace)
    (needs : NeedsSession request) (sent : .resp requestId answer ∈ httpEvents trace)
    (accepted : answer.status ∉ [400, 403, 503]) :
    ∃ (action : Action) (result : Result) (stateBefore : State) (now ends : Seconds)
      (user : UserName), Did trace requestId action result stateBefore ∧
      stateBefore.sessions !! settings.digest (tokenOf request) = some (.of user ends) ∧ now < ends ∧
      timeField now ∈ answer.fields := by
  rcases needs with ⟨method, path⟩ | asks
  · have reaches := answer_explained run wf arrived sent
    rw [procedure_logout method path] at reaches
    unfold withToken at reaches
    split at reaches
    · cases Procedure.Follows.of_respond reaches; exact absurd accepted (by decide)
    rcases once_answered reaches with rfl | ⟨now, result, stateBefore, did, rfl⟩
    · exact absurd accepted (by decide)
    obtain ⟨_, step⟩ := DidBy.step run did
    cases step with
    | logout session notOver => exact ⟨_, _, _, _, _, _, did, session, notOver, List.mem_cons_self⟩
    | _ => exact absurd accepted (by simp [Result.responseAt, Result.response])
  · obtain ⟨_, _, _, _, _, did, acts, time⟩ := told_acts run wf arrived asks sent accepted
    obtain ⟨_, _, session, notOver, -⟩ := State.tenantOf_eq.1 acts
    exact ⟨_, _, _, _, _, _, did, session, notOver, time⟩

theorem refused_of_status {result : Result} (status : result.response.status = 403) :
    result = .refused := by
  cases result with
  | refused => rfl
  | settled outcome => cases outcome <;> cases status
  | _ => cases status

/-- A request that got 403 had no token, or the shop has refused an action with its token. -/
theorem turned_away_acts (run : (app settings provider).Run trace state pending)
    (wf : Wf (httpEvents trace)) (arrived : .req requestId request ∈ httpEvents trace)
    (needs : NeedsSession request) (sent : .resp requestId answer ∈ httpEvents trace)
    (status : answer.status = 403) :
    tokenOf request = [] ∨ ∃ (action : Action) (now : Seconds) (stateBefore : State),
      action.session = some (tokenOf request, now) ∧
      Did trace requestId action .refused stateBefore := by
  have reaches := answer_explained run wf arrived sent
  have once {action : Seconds → Action}
      (uses : ∀ now : Seconds, (action now).session = some (tokenOf request, now))
      (reaches : (actOnce action).Reaches (Performed trace requestId) answer) :
      ∃ (action : Action) (now : Seconds) (stateBefore : State),
        action.session = some (tokenOf request, now) ∧
        Did trace requestId action .refused stateBefore := by
    rcases once_answered reaches with rfl | ⟨now, result, stateBefore, did, rfl⟩
    · cases status
    · cases refused_of_status status
      exact ⟨_, now, stateBefore, uses now, did⟩
  rcases needs with ⟨method, path⟩ |
    ⟨key, ⟨method, path, nonempty⟩ | ⟨method, path, nonempty⟩⟩ | ⟨method, path⟩
  · rw [procedure_logout method path] at reaches
    unfold withToken at reaches
    split at reaches
    · next isEmpty => exact .inl isEmpty
    · exact .inr (once (fun _ => rfl) reaches)
  · rw [procedure_place method path nonempty] at reaches
    unfold withToken at reaches
    split at reaches
    · next isEmpty => exact .inl isEmpty
    split at reaches
    case isFalse => cases Procedure.Follows.of_respond reaches; cases status
    unfold Procedure.Reaches at reaches
    generalize isResponse : Procedure.respond answer = rest at reaches
    cases placeAt reaches with
    | start => unfold placeProcedure atTime act at isResponse; cases isResponse
    | failed => cases isResponse; cases status
    | answered happened =>
      cases isResponse
      obtain ⟨stateBefore, did⟩ := did_of_performed happened
      cases refused_of_status status
      exact .inr ⟨_, _, stateBefore, rfl, did⟩
    | settles _ _ _ _ _ settles =>
      cases settles with
      | start => unfold Shop.answer act at isResponse; cases isResponse
      | failed => cases isResponse; cases status
      | answered happened =>
        cases isResponse
        obtain ⟨stateBefore, did⟩ := did_of_performed happened
        cases refused_of_status status
        obtain ⟨_, step⟩ := DidBy.step run did
        cases step with
        | refused refuses => exact refuses.elim
        | expired uses _ _ => cases uses
    | _ => cases isResponse
  · rw [procedure_read method path nonempty] at reaches
    unfold withToken at reaches
    split at reaches
    · next isEmpty => exact .inl isEmpty
    split at reaches
    case isFalse => cases Procedure.Follows.of_respond reaches; cases status
    exact .inr (once (fun _ => rfl) reaches)
  · rw [procedure_list method path] at reaches
    unfold withToken at reaches
    split at reaches
    · next isEmpty => exact .inl isEmpty
    split at reaches
    · exact .inr (once (fun _ => rfl) reaches)
    · cases Procedure.Follows.of_respond reaches; cases status

/-- A request about an order without a token gets 403. -/
theorem refused_without_token (run : (app settings provider).Run trace state pending)
    (wf : Wf (httpEvents trace)) (arrived : .req requestId request ∈ httpEvents trace)
    (asks : AsksForOrders request)
    (sent : .resp requestId answer ∈ httpEvents trace) (isEmpty : tokenOf request = []) :
    answer.status = 403 := by
  have reaches := answer_explained run wf arrived sent
  rcases asks with ⟨key, ⟨method, path, nonempty⟩ | ⟨method, path, nonempty⟩⟩ | ⟨method, path⟩
  · rw [procedure_place method path nonempty, withToken, ite_eq_left isEmpty] at reaches
    cases Procedure.Follows.of_respond reaches; rfl
  · rw [procedure_read method path nonempty, withToken, ite_eq_left isEmpty] at reaches
    cases Procedure.Follows.of_respond reaches; rfl
  · rw [procedure_list method path, withToken, ite_eq_left isEmpty] at reaches
    cases Procedure.Follows.of_respond reaches; rfl

/-- The session of the token has ended, or its user has no tenant and so no orders. -/
def NoUse (settings : Settings) (token : Token) (state : State) : Prop :=
  state.sessions !! settings.digest token = some .ended ∨
    ∃ (user : UserName) (ends : Seconds),
      state.sessions !! settings.digest token = some (.of user ends) ∧ settings.tenantOf user = none

theorem noUse_lasts (token : Token) : Lasts settings (NoUse settings token) := by
  rintro before after action result step (ended | ⟨user, ends, session, noTenant⟩)
  · exact .inl (ended_lasts _ _ _ _ _ step ended)
  · rcases session_lasts _ user ends _ _ _ _ step (.inl session) with session | ended
    · exact .inr ⟨user, ends, session, noTenant⟩
    · exact .inl ended

theorem NoUse.noTenant {token : Token} {state : State} (noUse : NoUse settings token state)
    (now : Seconds) (tenant : TenantName) : state.tenantOf settings token now ≠ some tenant := by
  intro acts
  obtain ⟨user, ends, session, -, ofTenant⟩ := State.tenantOf_eq.1 acts
  rcases noUse with ended | ⟨user', ends', session', noTenant⟩
  · cases ended.symm.trans session
  · cases session'.symm.trans session
    cases noTenant.symm.trans ofTenant

/-- If an action with a token that was issued is refused, the token is of no use. -/
theorem refused_learns {action : Action} {token : Token} {user : UserName} {ends now : Seconds}
    {stateBefore : State} (did : Did trace requestId action .refused stateBefore)
    (uses : action.session = some (token, now))
    (session : stateBefore.sessions !! settings.digest token = some (.of user ends) ∨
      stateBefore.sessions !! settings.digest token = some .ended) :
    Learned trace requestId (NoUse settings token) := by
  refine ⟨_, _, _, did, fun stateAfter step => ?_⟩
  rcases session with session | ended
  case inr => exact .inl (ended_lasts _ _ _ _ _ step ended)
  cases step with
  | expired uses' _ _ =>
    cases uses.symm.trans uses'
    exact .inl (GMap.lookup_insert _ _ _)
  | refused refuses =>
    cases action <;> cases uses
    · exact absurd session (refuses user ends)
    all_goals exact .inr ⟨user, ends, session, (refuses user ends session).2⟩

end proofs

/-! ## The theorems -/

section theorems
variable {settings : Settings} {provider : Provider} {history : List Event} {exchanges : List Exchange}

/-- Every token that a user got is from such a login: its answer shows a time. -/
theorem login_shows_time (serves : Serves settings provider history exchanges) {user : UserName}
    {token : Token} (got : GotToken history user token) :
    ∃ (loginId : ReqId) (start : Seconds), LoggedInAt history loginId token start := by
  obtain ⟨wf, trace, state, pending, run, rfl, -⟩ := serves
  have wf := (wf_wire _).1 wf
  obtain ⟨loginId, login, _, arrived, isLogin, sent, cookie⟩ := got
  obtain ⟨answer, sent', rfl⟩ := answer_of_sent wf (mem_wire_req.1 arrived) isLogin.notHead sent
  obtain ⟨start, _, -, rfl⟩ := login_answered run wf (mem_wire_req.1 arrived) isLogin.1 isLogin.2
    sent' (cookie_of_sent cookie)
  exact ⟨loginId, start, login, user, _, arrived, isLogin, sent, cookie,
    sent_of_field (answer := (Result.issued token).responseAt start) List.mem_cons_self⟩

/-- A session is used only before its end. If the answer to a request that needs a session is not 400,
403 or 503, it shows a time `now`, which is less than `lifetime` seconds after that of the login. -/
theorem accepted_in_time (serves : Serves settings provider history exchanges)
    {loginId requestId : ReqId} {request : Request} {response : Response} {start : Seconds}
    (loggedIn : LoggedInAt history loginId (tokenOf request) start)
    (arrived : .req requestId request ∈ history) (needs : NeedsSession request)
    (answered : .resp requestId response ∈ history)
    (accepted : response.status ∉ [400, 403, 503]) :
    ∃ now : Seconds, timeField now ∈ response.fields ∧ now < start + settings.lifetime := by
  obtain ⟨wf, trace, state, pending, run, rfl, -⟩ := serves
  have wf := (wf_wire _).1 wf
  have arrived := mem_wire_req.1 arrived
  have notHead : request.method ≠ ascii "HEAD" :=
    needs.elim IsLogout.notHead AsksForOrders.notHead
  obtain ⟨answer, sent, rfl⟩ := answer_of_sent wf arrived notHead answered
  obtain ⟨_, _, _, issued⟩ := loggedIn.issued run wf
  obtain ⟨_, _, _, now, _, _, did, session, notOver, time⟩ :=
    accepted_acts run wf arrived needs sent accepted
  obtain ⟨-, rfl⟩ := same_session run issued did session
  exact ⟨now, sent_of_field time, notOver⟩

/-- Once a token is turned away, it is of no use. A user got the token, then a request with it was
answered with 403, for example as the session was over by the clock of the node. If a request for an
order or for a list of orders arrives with this token after that, at any node, the answer is 400,
403 or 503. -/
theorem no_order_after_refusal (serves : Serves settings provider history exchanges)
    {loginId refusedId laterId : ReqId} {later : Request} {response : Response}
    {start : Seconds} (loggedIn : LoggedInAt history loginId (tokenOf later) start)
    (afterLogin : ArrivesAfter history refusedId loginId)
    (refused : TurnedAway history refusedId (tokenOf later))
    (afterRefusal : ArrivesAfter history laterId refusedId)
    (arrived : .req laterId later ∈ history) (asks : AsksForOrders later)
    (answered : .resp laterId response ∈ history) : response.status ∈ [400, 403, 503] := by
  obtain ⟨wf, trace, state, pending, run, rfl, -⟩ := serves
  have wf := (wf_wire _).1 wf
  have arrived := mem_wire_req.1 arrived
  obtain ⟨answer, sent, rfl⟩ := answer_of_sent wf arrived asks.notHead answered
  obtain ⟨first, _, firstArrived, needs, sameToken, firstAnswered, status⟩ := refused
  have firstArrived := mem_wire_req.1 firstArrived
  have notHead : first.method ≠ ascii "HEAD" :=
    needs.elim IsLogout.notHead AsksForOrders.notHead
  obtain ⟨refusal, firstSent, rfl⟩ := answer_of_sent wf firstArrived notHead firstAnswered
  rcases turned_away_acts run wf firstArrived needs firstSent status with
    isEmpty | ⟨action, now, stateBefore, uses, did⟩
  · rw [show answer.status = 403 from
      refused_without_token run wf arrived asks sent (sameToken.symm.trans isEmpty)]
    decide
  rw [sameToken] at uses
  have noUse : Learned trace refusedId (NoUse settings (tokenOf later)) := by
    obtain ⟨user, _, _, issued⟩ := loggedIn.issued run wf
    obtain ⟨past, rest, rfl, before, afterwards⟩ :=
      acts_apart run wf (arrivesAfter_of_sent afterLogin)
    exact refused_learns did uses ((before _ issued.login_learns).later (session_lasts _ user _) run
      (afterwards _ _ _ did))
  refine Classical.byContradiction fun told => ?_
  obtain ⟨_, _, _, now, tenant, did, acts, -⟩ := told_acts run wf arrived asks sent told
  obtain ⟨past, rest, rfl, before, afterwards⟩ :=
    acts_apart run wf (arrivesAfter_of_sent afterRefusal)
  exact ((before _ noUse).later (noUse_lasts _) run (afterwards _ _ _ did)).noTenant now tenant acts

/-- If no clock is more than `skew` seconds wrong, a session ends in real time, too: the answer to a
request that needs one is 400, 403 or 503 if the request has read the clock `lifetime + 2 * skew`
seconds after the login has, or later. -/
theorem no_order_after_lifetime (serves : Serves settings provider history exchanges)
    {skew : Seconds} {timeOf : ReqId → Seconds} (clocks : ClocksWithin skew timeOf history)
    {loginId requestId : ReqId} {request : Request} {response : Response} {start : Seconds}
    (loggedIn : LoggedInAt history loginId (tokenOf request) start)
    (late : timeOf loginId + settings.lifetime + 2 * skew ≤ timeOf requestId)
    (arrived : .req requestId request ∈ history) (needs : NeedsSession request)
    (answered : .resp requestId response ∈ history) : response.status ∈ [400, 403, 503] := by
  refine Classical.byContradiction fun accepted => ?_
  obtain ⟨now, time, inTime⟩ := accepted_in_time serves loggedIn arrived needs answered accepted
  have behind := (clocks requestId response now answered time).2
  obtain ⟨_, _, _, _, _, loginAnswered, _, loginTime⟩ := loggedIn
  have ahead := (clocks loginId _ start loginAnswered loginTime).1
  simp only [Seconds] at *
  omega

end theorems

end Wandler.Shop
