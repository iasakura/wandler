/-
The theorems of `Wandler/Examples/DocsHistory.lean` for the history that clients see, which has the
types that the server adds, and is without the bodies of the responses to `HEAD` requests
(`App.ProducesOnWire`). The theorems about the programs that serve this application use them.
-/
module

public import Wandler.App.Wire
public import Wandler.Examples.DocsHistory

@[expose] public section

namespace Wandler.Docs

variable {settings : DocSettings}

/-- `document_needs_login`, for what clients see. A response that shows nothing may be the one to a
`HEAD` request, which is sent without its body. So about a response without a body, the theorem asks
that it is not. -/
theorem document_needs_login_onWire (login : settings.loginOf = loginOf)
    (token : settings.tokenOf = tokenOf)
    (noTokens : ∀ token user, settings.initial.tokenStatus token ≠ .valid user)
    {before after : List Event} {requestId : ReqId} {response : Response}
    (produces : (docApp settings docProcedure).ProducesOnWire
      (before ++ .resp requestId response :: after))
    (notFixed : response.body ∉ fixedBodies) (notRefused : ∀ why, response ≠ .refusal why)
    (notHead : response.body = [] →
      ∀ request, .req requestId request ∈ before → request.method ≠ ascii "HEAD") :
    ∃ doc, response.body = settings.initial.content doc ∧
      ∃ (loginId : ReqId) (loginRequest : Request) (user : UserName) (password : Password),
        user ∈ settings.initial.readersOf doc ∧ settings.passwordOf user = some password ∧
        .req loginId loginRequest ∈ before ∧ loginOf loginRequest = some (user, password) := by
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
  obtain ⟨doc, content, loginId, loginRequest, user, password, reader, right, arrived, asks⟩ :=
    document_needs_login login token noTokens produces (by rwa [sent] at notFixed)
      (by rintro why rfl; exact notRefused why (by rw [sent]; cases why <;> decide))
  exact ⟨doc, by rw [sent]; exact content, loginId, loginRequest, user, password, reader, right,
    mem_wire_req.2 arrived, asks⟩

/-- `document_needs_login_onWire`, for what a client has of a response, also of one that never
becomes complete. What has left of the body when `now` leaves, `shownOf before requestId ++ now`, is
the beginning of the content of a document, unless it may be the beginning of another body. And one
who could read that document from the start has logged in with the right password before. -/
theorem document_needs_login_shown (login : settings.loginOf = loginOf)
    (token : settings.tokenOf = tokenOf)
    (noTokens : ∀ token user, settings.initial.tokenStatus token ≠ .valid user)
    {stream before after : List StreamEvent} {requestId : ReqId} {now : Bytes}
    (fits : PartsFit (docApp settings docProcedure).ProducesOnWire stream)
    (sent : stream = before ++ .data requestId now :: after)
    (notFixed : ∀ fixed ∈ fixedBodies, ¬ shownOf before requestId ++ now <+: fixed)
    (notRefused : ∀ why, ¬ shownOf before requestId ++ now <+: (Response.refusal why).body) :
    ∃ doc, shownOf before requestId ++ now <+: settings.initial.content doc ∧
      ∃ (loginId : ReqId) (loginRequest : Request) (user : UserName) (password : Password),
        user ∈ settings.initial.readersOf doc ∧ settings.passwordOf user = some password ∧
        .req loginId loginRequest ∈ wholeOf before ∧
        loginOf loginRequest = some (user, password) := by
  obtain ⟨response, produces, -, begins⟩ := fits before _ after sent
  obtain ⟨doc, content, found⟩ :=
    document_needs_login_onWire (after := []) login token noTokens produces
      (fun fixed => notFixed _ fixed begins)
      (by rintro why rfl; exact notRefused why begins)
      (fun empty => by
        rw [empty, List.prefix_nil] at begins
        exact absurd (by rw [begins]; exact List.nil_prefix)
          (notFixed (ascii "Forbidden\n") (by simp [fixedBodies])))
  exact ⟨doc, content ▸ begins, found⟩

/-- `no_get_after_logout`, for what clients see. -/
theorem no_get_after_logout_onWire
    {beforeResponse between afterArrival later : List Event}
    {logoutId getId : ReqId} {logout get : Request} {loggedOut response : Response}
    (produces : (docApp settings docProcedure).ProducesOnWire
      (beforeResponse ++ .resp logoutId loggedOut :: (between ++ .req getId get :: (afterArrival ++
        .resp getId response :: later))))
    (wf : Wf (beforeResponse ++ .resp logoutId loggedOut :: (between ++ .req getId get ::
      (afterArrival ++ .resp getId response :: later))))
    (asked : .req logoutId logout ∈ beforeResponse)
    (isLogout : logout.method = ascii "POST" ∧ logout.pathSegments = some [ascii "logout"])
    (succeeded : loggedOut.status = 200)
    (isGet : get.method = ascii "GET") (sameToken : tokenOf get = tokenOf logout) :
    response.status ≠ 200 := by
  obtain ⟨answers, produces, onWire⟩ := produces
  have wf' : Wf answers := (wf_wire answers).1 (by rw [onWire]; exact wf)
  -- the same events, in the history of what the model answered
  obtain ⟨before', loggedOut', rest, rfl, rfl, sentAs, onWire⟩ := wire_split onWire
  obtain ⟨between', rest, rfl, -, onWire⟩ := wireFrom_eq_append onWire
  obtain ⟨arrival, rest, rfl, isRequest, onWire⟩ := wireFrom_eq_cons onWire
  obtain rfl := wireEvent_eq_req isRequest
  obtain ⟨afterArrival', rest, rfl, -, onWire⟩ := wireFrom_eq_append onWire
  obtain ⟨answer, later', rfl, isResponse, -⟩ := wireFrom_eq_cons onWire
  obtain ⟨response', rfl, rfl⟩ := wireEvent_eq_resp isResponse
  rw [Response.onWire_status]
  refine no_get_after_logout produces wf' (mem_wire_req.1 asked) isLogout ?_ isGet sameToken
  rw [← succeeded, ← sentAs, Response.onWire_status]

end Wandler.Docs
