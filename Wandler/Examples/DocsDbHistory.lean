/-
What a client can see of examples/docsdb: theorems about the histories that the model of
`Wandler/Examples/DocsDbModel.lean` produces. They do not mention actions or states.

* `document_needs_login`: a response that shows a document leaves only after one who could read it from the start has
  logged in. `document_needs_login_shown` says so of each part of a response.
* `no_get_after_logout`: after a logout, a GET request with the same token does not succeed.
-/
module

public import Wandler.App.Moments
public import Wandler.Examples.DocsDbModel

@[expose] public section

noncomputable section

namespace Wandler.DocsDb

open Perennial
open Account (UserName Password Text)

variable {isSecure : Bool} {lifetime : Nat} {initial : State}

/-- The bodies that do not come from a document. -/
def fixedBodies : List Bytes :=
  [ascii "Forbidden\n", ascii "Logged in\n", ascii "Logged out\n", ascii "Shared\n",
    ascii "Unshared\n", ascii "Bad user name\n", ascii "Bad Request\n", ascii "Not Found\n",
    ascii "Method Not Allowed\n", ascii "Service Unavailable\n"]

/-- A request that is answered without an action does not succeed, and its answer shows no document. -/
theorem without_action {response : Response} (own : response = badName ∨ IsMuxResponse response) :
    response.status ≠ 200 ∧ response.body ∈ fixedBodies := by
  rcases own with rfl | own
  · decide
  simp only [IsMuxResponse, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at own
  rcases own with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h'] <;> decide

/-- The body of a response is one of the fixed ones, or the content of the document that was read. -/
theorem Step.body {state after : State} {action : Action} {result : Result} {request : Request}
    (step : Step lifetime state action result after) (asks : Asks request action) :
    (result.response isSecure lifetime).body ∈ fixedBodies ∨ ∃ token now doc, action = .read token doc ∧
      state.MayRead token now doc ∧ (result.response isSecure lifetime).body = state.content doc := by
  cases step with
  | account step =>
    cases step <;> first
      | exact asks.elim
      | exact .inl (by simp [Result.response, Account.Result.response, fixedBodies])
  | read may => exact .inr ⟨_, _, _, rfl, may, rfl⟩
  | expired _ =>
    cases action <;>
      exact .inl (by simp [Action.refusal, Result.response, Account.Result.response, fixedBodies])
  | _ => exact .inl (by simp [Result.response, Account.Result.response, fixedBodies])

/-- What is behind a response: the framework has refused the bytes, or the request was answered without an action, or
it took the one action that it asks for. -/
theorem explained {trace : List (TraceItem (app isSecure lifetime initial))} {state : State}
    {pending : (app isSecure lifetime initial).Pending}
    (run : (app isSecure lifetime initial).Run trace state pending) {requestId : ReqId} {response : Response}
    (sent : .resp requestId response ∈ httpEvents trace) :
    (∃ why, .bad requestId why ∈ httpEvents trace ∧ response = .refusal why) ∨
    ∃ request, .req requestId request ∈ httpEvents trace ∧
      ((response.status ≠ 200 ∧ response.body ∈ fixedBodies) ∨
        ∃ (action : Action) (result : Result) (stateBefore : State), Asks request action ∧
          .action requestId action result stateBefore ∈ trace ∧ response = result.response isSecure lifetime) := by
  rcases run.response_explained requestId response sent with refused | ⟨request, arrived, reaches⟩
  · exact .inl refused
  refine .inr ⟨request, arrived, ?_⟩
  rcases procedure_cases (isSecure := isSecure) (lifetime := lifetime) request with
    ⟨action, does, asks⟩ | ⟨fixed, does, own⟩
  · rw [show (app isSecure lifetime initial).procedure request = _ from does] at reaches
    rcases Procedure.Follows.head reaches with h | ⟨result, ⟨stateBefore, here⟩, h⟩
    · cases h
    · cases Procedure.Follows.of_respond h
      exact .inr ⟨action, result, stateBefore, asks, here, rfl⟩
  · rw [show (app isSecure lifetime initial).procedure request = _ from does] at reaches
    cases Procedure.Follows.of_respond reaches
    exact .inl (without_action own)

/-! ## Who has seen a document -/

/-- A user who could read `doc` from the start has sent a request to log in, with a password that fits the text which
the database had for them. -/
def LoginArrived (initial : State) (doc : DocName) (before : List Event) : Prop :=
  ∃ (loginId : ReqId) (login : Request) (user : UserName) (text : Text),
    user ∈ initial.readersOf doc ∧ initial.accounts.texts !! user = some text ∧
    Secret.fits text login.body = true ∧ .req loginId login ∈ before ∧
    login.method = ascii "POST" ∧ login.pathSegments = some [ascii "login", user]

/-- `document_needs_login`, for what the model answers. -/
theorem document_needs_login_of_answers (noSessions : ∀ digest, initial.accounts.sessions !! digest = none)
    {before after : List Event} {requestId : ReqId} {response : Response}
    (produces : (app isSecure lifetime initial).Produces (before ++ .resp requestId response :: after))
    (notFixed : response.body ∉ fixedBodies) (notRefused : ∀ why, response ≠ .refusal why) :
    ∃ doc, response.body = initial.content doc ∧ LoginArrived initial doc before := by
  obtain ⟨trace, state, pending, run, order⟩ := produces
  obtain ⟨earlier, later, rfl, rfl, -⟩ := httpEvents_split order
  rw [List.append_cons] at run
  obtain ⟨_, _, run⟩ := run.prefix
  rcases explained run (requestId := requestId) (response := response)
      (mem_httpEvents.2 (List.mem_append_right _ (List.mem_singleton.2 rfl))) with
    ⟨why, -, refused⟩ | ⟨request, -, fixed | ⟨action, result, stateAtRead, asks, here, rfl⟩⟩
  · exact absurd refused (notRefused why)
  · exact absurd fixed.2 notFixed
  have here : .action requestId action result stateAtRead ∈ earlier := by simpa using here
  obtain ⟨_, _, run⟩ := run.prefix
  obtain ⟨past, rest, rfl⟩ := List.append_of_mem here
  obtain ⟨_, _, _, runBefore, -, step⟩ := run.at_action
  rcases Step.body (isSecure := isSecure) step asks with fixed | ⟨_, _, doc, rfl, may, shown⟩
  · exact absurd fixed notFixed
  refine ⟨doc, shown.trans (content_initial runBefore doc), ?_⟩
  obtain ⟨loginId, user, password, text, _, _, reader, hasText, fits, login⟩ :=
    may_read_logged_in runBefore noSessions may
  obtain ⟨loginRequest, arrived, post, path, rfl⟩ := runBefore.action_allowed procedure_asks login
  refine ⟨loginId, loginRequest, user, text, reader, hasText, fits, ?_, post, path⟩
  rw [httpEvents_append]
  exact List.mem_append_left _ arrived

/-- Before the content of a document leaves, one who could read it from the start logs in with the right password. A
response that shows nothing may be the one to a `HEAD` request, which is sent without its body. So about a response
without a body, the theorem asks that it is not. -/
theorem document_needs_login (noSessions : ∀ digest, initial.accounts.sessions !! digest = none)
    {before after : List Event} {requestId : ReqId} {response : Response}
    (produces : (app isSecure lifetime initial).ProducesOnWire (before ++ .resp requestId response :: after))
    (notFixed : response.body ∉ fixedBodies) (notRefused : ∀ why, response ≠ .refusal why)
    (notHead : response.body = [] →
      ∀ request, .req requestId request ∈ before → request.method ≠ ascii "HEAD") :
    ∃ doc, response.body = initial.content doc ∧ LoginArrived initial doc before := by
  obtain ⟨answers, produces, onWire⟩ := produces
  obtain ⟨before', answer, after', rfl, rfl, sentAs, -⟩ := wire_split onWire
  -- the response has the body that the model gave, and the fields that are sent for it
  have sent : response = { answer with fields := answer.sentFields } := by
    by_cases body : response.body = []
    · rw [← sentAs, Response.onWire_of_ne]
      rw [methodIn_eq]
      cases found : requestIn before' requestId with
      | none => simp only; decide
      | some e =>
        obtain ⟨request, rfl, arrived⟩ := requestIn_some found
        exact notHead body request (mem_wire_req.2 arrived)
    · rw [← sentAs, Response.onWire_of_body (by rw [sentAs]; exact body)]
  obtain ⟨doc, content, loginId, login, user, text, reader, hasText, fits, arrived, asks⟩ :=
    document_needs_login_of_answers noSessions produces (by rwa [sent] at notFixed)
      (by rintro why rfl; exact notRefused why (by rw [sent]; cases why <;> decide))
  exact ⟨doc, by rw [sent]; exact content, loginId, login, user, text, reader, hasText, fits,
    mem_wire_req.2 arrived, asks⟩

/-- `document_needs_login`, for what a client has of a response, also of one that never becomes complete. What has left
of the body when `now` leaves, `shownOf before requestId ++ now`, is the beginning of the content of a document, unless
it may be the beginning of another body. And one who could read that document from the start has logged in with the
right password before. -/
theorem document_needs_login_shown (noSessions : ∀ digest, initial.accounts.sessions !! digest = none)
    {stream before after : List StreamEvent} {requestId : ReqId} {now : Bytes}
    (fits : PartsFit (app isSecure lifetime initial).ProducesOnWire stream)
    (sent : stream = before ++ .data requestId now :: after)
    (notFixed : ∀ fixed ∈ fixedBodies, ¬ shownOf before requestId ++ now <+: fixed)
    (notRefused : ∀ why, ¬ shownOf before requestId ++ now <+: (Response.refusal why).body) :
    ∃ doc, shownOf before requestId ++ now <+: initial.content doc ∧ LoginArrived initial doc (wholeOf before) := by
  obtain ⟨response, produces, -, begins⟩ := fits before _ after sent
  obtain ⟨doc, content, found⟩ :=
    document_needs_login (after := []) noSessions produces
      (fun fixed => notFixed _ fixed begins)
      (by rintro why rfl; exact notRefused why begins)
      (fun empty => by
        rw [empty, List.prefix_nil] at begins
        exact absurd (by rw [begins]; exact List.nil_prefix)
          (notFixed (ascii "Forbidden\n") (by simp [fixedBodies])))
  exact ⟨doc, content ▸ begins, found⟩

/-! ## What a logout does -/

/-- Once the response to a logout has left, a GET request that arrives later with the same token does not succeed. So
it is with the logout from one session, and with that from all. -/
theorem no_get_after_logout {history : List Event} {logoutId getId : ReqId} {logout get : Request}
    {loggedOut response : Response}
    (produces : (app isSecure lifetime initial).ProducesOnWire history) (wf : Wf history)
    (later : ArrivesAfter history getId logoutId)
    (asked : .req logoutId logout ∈ history) (told : .resp logoutId loggedOut ∈ history)
    (arrived : .req getId get ∈ history) (answered : .resp getId response ∈ history)
    (isLogout : logout.method = ascii "POST" ∧
      (logout.pathSegments = some [ascii "logout"] ∨ logout.pathSegments = some [ascii "logout-all"]))
    (succeeded : loggedOut.status = 200)
    (isGet : get.method = ascii "GET") (sameToken : Account.tokenOf get = Account.tokenOf logout) :
    response.status ≠ 200 := by
  intro ok
  obtain ⟨trace, explains⟩ := produces.explained wf
  obtain ⟨_, _, run⟩ := explains.run
  have acted {requestId : ReqId} {request : Request} {response : Response}
      (arrived : .req requestId request ∈ history) (notHead : request.method ≠ ascii "HEAD")
      (answered : .resp requestId response ∈ history) (ok : response.status = 200) :
      ∃ (action : Action) (result : Result) (stateBefore : State), Asks request action ∧
        .action requestId action result stateBefore ∈ trace ∧
        (result.response isSecure lifetime).status = 200 := by
    obtain ⟨answer, sent, status, -⟩ := explains.answer arrived notHead answered
    have arrived := explains.arrived_iff.1 arrived
    rcases explained run sent with ⟨why, bad, -⟩ | ⟨_, arrived', fixed | ⟨action, result, s, asks, here, rfl⟩⟩
    · exact absurd bad (not_bad_of_req explains.wf arrived why)
    · exact absurd (status.symm.trans ok) fixed.1
    · cases req_unique explains.wf arrived arrived'
      exact ⟨action, result, s, asks, here, status.symm.trans ok⟩
  -- the logout has ended the session
  obtain ⟨did, got, stateAtLogout, asksLogout, hereLogout, gotOk⟩ :=
    acted asked (by rw [isLogout.1]; decide) told succeeded
  obtain ⟨ended, isEnded, rfl, rfl⟩ : ∃ ended : Account.Action,
      (ended = .logout (Account.tokenOf logout) ∨ ended = .logoutAll (Account.tokenOf logout)) ∧
      did = .account ended ∧ got = .account .loggedOut := by
    obtain ⟨_, _, _, _, step, -⟩ := explains.at_action hereLogout
    cases step with
    | account step =>
      cases step with
      | logout _ => exact ⟨_, .inl (by rw [asksLogout.2.2]), rfl, rfl⟩
      | logoutAll _ => exact ⟨_, .inr (by rw [asksLogout.2.2]), rfl, rfl⟩
      | login _ _ _ =>
        obtain ⟨-, path, -⟩ := asksLogout
        rcases isLogout.2 with h | h <;> rw [h] at path <;> simp at path
      | register _ _ => exact asksLogout.elim
      | _ => cases gotOk
    | read _ => exact absurd (isLogout.1.symm.trans asksLogout.1) (by decide)
    | share _ | unshare _ =>
      have path := asksLogout.2.1
      rcases isLogout.2 with h | h <;> rw [h] at path <;> simp at path
    | expired _ => cases did <;> cases gotOk
    | _ => cases gotOk
  -- the GET has read a document
  obtain ⟨did, got, stateAtRead, asksRead, hereRead, gotOk⟩ := acted arrived (by rw [isGet]; decide) answered ok
  obtain ⟨now, doc, may⟩ : ∃ now doc, stateAtRead.MayRead (Account.tokenOf get) now doc := by
    obtain ⟨_, _, _, _, step, -⟩ := explains.at_action hereRead
    cases step with
    | read may => exact ⟨_, _, asksRead.2.2 ▸ may⟩
    | account step =>
      cases step <;> first
        | exact absurd (isGet.symm.trans asksRead.1) (by decide)
        | exact asksRead.elim
        | cases gotOk
    | share _ | unshare _ => exact absurd (isGet.symm.trans asksRead.1) (by decide)
    | expired _ => cases did <;> cases gotOk
    | _ => cases gotOk
  -- and it did so later
  obtain ⟨past, rest, rfl, inPast, inRest⟩ := run.apart explains.wf (explains.arrivesAfter later)
  obtain ⟨between, rest', rfl⟩ := List.append_of_mem (inRest _ _ _ hereRead)
  obtain ⟨before, after, rfl⟩ := List.append_of_mem (inPast _ _ _ hereLogout)
  rw [← List.append_assoc] at run
  obtain ⟨_, _, _, run, -⟩ := run.at_action
  rw [List.append_assoc, List.cons_append] at run
  exact no_read_after_logout isEnded run now doc (sameToken ▸ may)

end Wandler.DocsDb
