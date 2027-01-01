/-
What a client can see of the ticket app: a theorem about the HTTP histories that the model produces.
It does not mention actions, states or times.
-/
module

public import Wandler.Examples.Tickets

@[expose] public section

noncomputable section

namespace Wandler.Tickets

open Perennial

/-- An action of a request is between its arrival and its response. -/
theorem acts_between {A : App} {before during after : List (TraceItem A)} {state : A.State}
    {pending : A.Pending} {requestId : ReqId} {request : Request} {response : Response}
    (run : A.Run (before ++ .http (.req requestId request) :: (during ++
      .http (.resp requestId response) :: after)) state pending)
    (wf : Wf (httpEvents (before ++ .http (.req requestId request) :: (during ++
      .http (.resp requestId response) :: after))))
    {action : A.Action} {result : A.Result}
    (performed : Performed (before ++ .http (.req requestId request) :: (during ++
      .http (.resp requestId response) :: after)) requestId action result) :
    ∃ (start rest : List (TraceItem A)) (stateBefore : A.State),
      during = start ++ .action requestId action result stateBefore :: rest := by
  obtain ⟨stateBefore, h⟩ := performed
  have notBefore := run.no_action_before_request wf action result stateBefore
  have same : before ++ .http (.req requestId request) :: (during ++
      .http (.resp requestId response) :: after) =
    (before ++ .http (.req requestId request) :: during) ++
      .http (.resp requestId response) :: after := by simp
  rw [same] at run wf
  have notAfter := run.no_action_after_response wf action result stateBefore
  have inDuring : .action requestId action result stateBefore ∈ during := by
    simpa [notBefore, notAfter] using h
  obtain ⟨start, rest, h⟩ := List.append_of_mem inDuring
  exact ⟨start, rest, stateBefore, h⟩

section responses
variable {possible : TicketAction → Timed TicketResult → Prop} {request : Request}
  {response : Response}

theorem answer_reaches {action : TicketAction}
    (reaches : (answer action).Reaches possible response) :
    ∃ result, possible action result ∧ response = responseTo result.value := by
  rcases Procedure.Follows.head reaches with h | ⟨result, hp, h⟩
  · cases h
  · cases Procedure.Follows.of_respond h
    exact ⟨result, hp, rfl⟩

theorem entry_explained (entry : IsEntry request)
    (reaches : (ticketProcedure request).Reaches possible response) :
    ∃ result, possible (.enter (ticketOf request)) result ∧ response = responseTo result.value := by
  have notIssue : ¬ IsIssue request := by
    intro issue
    unfold IsIssue IsEntry Request.match? at *
    split at issue
    · next post =>
      split at entry
      · next get => exact absurd (post.1.symm.trans get.1) (by decide)
      · cases entry
    · cases issue
  rw [ticketProcedure, ite_eq_right notIssue, ite_eq_left entry] at reaches
  exact answer_reaches reaches

theorem issue_explained {ticket : Ticket}
    (notByEntry : ∀ (other : Ticket) (since : Time),
      ¬ possible (.enter other) ⟨since, .issued ticket⟩)
    (reaches : (ticketProcedure request).Reaches possible (issuedResponse ticket)) :
    ∃ since : Time, possible .issue ⟨since, .issued ticket⟩ := by
  have explain {action : TicketAction}
      (reaches : (answer action).Reaches possible (issuedResponse ticket)) :
      ∃ since : Time, possible action ⟨since, .issued ticket⟩ := by
    obtain ⟨⟨since, result⟩, hp, h⟩ := answer_reaches reaches
    cases result with
    | issued other =>
      have h := congrArg Response.fields h
      simp only [responseTo, issuedResponse, List.cons.injEq, Field.mk.injEq, true_and, and_true,
        List.append_cancel_left_eq, List.append_cancel_right_eq] at h
      subst h
      exact ⟨since, hp⟩
    | welcome =>
      exact absurd (show ascii "Here is your ticket\n" = ascii "Welcome\n" from
        congrArg Response.body h) (by decide)
    | refused =>
      exact absurd (show ascii "Here is your ticket\n" = ascii "Forbidden\n" from
        congrArg Response.body h) (by decide)
  unfold ticketProcedure at reaches
  split at reaches
  · exact explain reaches
  split at reaches
  · obtain ⟨since, h⟩ := explain reaches
    exact absurd h (notByEntry _ since)
  · exact absurd (show ascii "Here is your ticket\n" = ascii "Not Found\n" from
      congrArg Response.body (Procedure.respond.inj (Procedure.Follows.of_respond reaches)))
      (by decide)

/-- The app gives a ticket, or adds no field. -/
theorem response_fields (reaches : (ticketProcedure request).Reaches possible response) :
    (∃ ticket, response = issuedResponse ticket) ∨ response.fields = [] := by
  have explain {action : TicketAction} (reaches : (answer action).Reaches possible response) :
      (∃ ticket, response = issuedResponse ticket) ∨ response.fields = [] := by
    obtain ⟨⟨since, result⟩, -, rfl⟩ := answer_reaches reaches
    cases result with
    | issued ticket => exact .inl ⟨ticket, rfl⟩
    | welcome => exact .inr rfl
    | refused => exact .inr rfl
  unfold ticketProcedure at reaches
  split at reaches
  · exact explain reaches
  split at reaches
  · exact explain reaches
  · cases Procedure.Follows.of_respond reaches
    exact .inr rfl

end responses

/-- What a client gets with a ticket comes from a response that gave this ticket. -/
theorem issued_of_onWire {lifetime : Time} {history : List Event}
    (produces : (ticketApp lifetime).Produces history) {requestId : ReqId} {answer : Response}
    (sent : .resp requestId answer ∈ history) {method : Bytes} {ticket : Ticket}
    (same : answer.onWire method = (issuedResponse ticket).onWire (ascii "POST")) :
    answer = issuedResponse ticket := by
  have same : answer.sentFields = (issuedResponse ticket).sentFields := congrArg Response.fields same
  have given (ticket : Ticket) : (issuedResponse ticket).sentFields =
      (issuedResponse ticket).fields ++ [defaultType] := by
    unfold Response.sentFields
    rw [ite_eq_right]
    simp [issuedResponse, Response.noBody, Fields.values,
      show Bytes.toLower (ascii "set-cookie") ≠ ascii "content-type" by decide]
  obtain ⟨trace, state, pending, run, rfl⟩ := produces
  rcases run.response_explained requestId answer sent with ⟨why, -, rfl⟩ | ⟨_, -, reaches⟩
  · rw [given, show (Response.refusal why).sentFields = [defaultType] by cases why <;> decide]
      at same
    simpa [issuedResponse] using congrArg List.length same
  rcases response_fields reaches with ⟨other, rfl⟩ | none
  · rw [given, given] at same
    simp only [issuedResponse, List.cons_append, List.nil_append, List.cons.injEq, Field.mk.injEq,
      true_and, and_true, List.append_cancel_left_eq, List.append_cancel_right_eq] at same
    rw [same]
  · rw [given, Response.sentFields, none] at same
    have := congrArg List.length same
    split at this <;> simp [issuedResponse] at this

/-- Once a ticket that was issued has been refused, every later request with it is refused.

The client got `ticket` in a response, sent it with the request `first`, and was refused. Then it
sent the request `second` with the same ticket. -/
theorem refused_for_ever {lifetime : Time}
    {beforeTicket beforeFirst duringFirst beforeSecond duringSecond later : List Event}
    {issueId firstId secondId : ReqId} {ticket : Ticket} {first second : Request}
    {firstResponse secondResponse : Response} {history : List Event}
    (produces : (ticketApp lifetime).Produces history) (wf : Wf history)
    (order : history =
      beforeTicket ++ .resp issueId (issuedResponse ticket) :: (beforeFirst ++
        .req firstId first :: (duringFirst ++ .resp firstId firstResponse :: (beforeSecond ++
        .req secondId second :: (duringSecond ++ .resp secondId secondResponse :: later)))))
    (firstEntry : IsEntry first ∧ ticketOf first = ticket)
    (firstRefused : firstResponse.status = 403)
    (secondEntry : IsEntry second ∧ ticketOf second = ticket) :
    secondResponse = forbidden := by
  obtain ⟨trace, state, pending, run, rfl⟩ := produces
  obtain ⟨t1, rest, rfl, -, order⟩ := httpEvents_split order
  obtain ⟨t2, rest, rfl, -, order⟩ := httpEvents_split order
  obtain ⟨t3, rest, rfl, -, order⟩ := httpEvents_split order
  obtain ⟨t4, rest, rfl, -, order⟩ := httpEvents_split order
  obtain ⟨t5, t6, rfl, -, -⟩ := httpEvents_split order
  -- the action behind each of the three responses
  have entry {requestId : ReqId} {request : Request} {response : Response}
      {before during after : List (TraceItem (ticketApp lifetime))}
      (run : (ticketApp lifetime).Run (before ++ .http (.req requestId request) :: (during ++
        .http (.resp requestId response) :: after)) state pending)
      (wf : Wf (httpEvents (before ++ .http (.req requestId request) :: (during ++
        .http (.resp requestId response) :: after)))) (isEntry : IsEntry request) :
      ∃ start rest stateBefore result, during = start ++
          .action requestId (.enter (ticketOf request)) result stateBefore :: rest ∧
        response = responseTo result.value := by
    have arrived : .req requestId request ∈ httpEvents (before ++ .http (.req requestId request) ::
        (during ++ .http (.resp requestId response) :: after)) := mem_httpEvents.2 (by simp)
    rcases run.response_explained requestId response (mem_httpEvents.2 (by simp)) with
      ⟨why, bad, -⟩ | ⟨request', arrived', reaches⟩
    · exact absurd bad (not_bad_of_req wf arrived why)
    · obtain rfl := req_unique wf arrived arrived'
      obtain ⟨result, performed, shown⟩ := entry_explained isEntry reaches
      obtain ⟨start, rest, stateBefore, h⟩ := acts_between run wf performed
      exact ⟨start, rest, stateBefore, result, h, shown⟩
  -- the ticket was issued before the response that has it
  obtain ⟨since, stateAtIssue, issued⟩ : ∃ (since : Time) (stateAtIssue : Timed TicketState),
      .action issueId .issue ⟨since, .issued ticket⟩ stateAtIssue ∈ t1 := by
    rcases run.response_explained issueId (issuedResponse ticket) (mem_httpEvents.2 (by simp)) with
      ⟨why, -, bad⟩ | ⟨_, -, reaches⟩
    · exact absurd (congrArg Response.status bad)
        (by cases why <;> simp [issuedResponse, Response.refusal])
    · obtain ⟨since, stateAtIssue, h⟩ := issue_explained (fun other since ⟨_, h⟩ => by
        obtain ⟨_, _, h⟩ := List.append_of_mem h
        rw [h] at run
        obtain ⟨-, _, step⟩ := App.withClock_action run
        cases step) reaches
      refine ⟨since, stateAtIssue, ?_⟩
      have notAfter := run.no_action_after_response wf .issue ⟨since, .issued ticket⟩ stateAtIssue
      simpa [notAfter] using h
  obtain ⟨i1, i2, rfl⟩ := List.append_of_mem issued
  -- the two requests act after that, in their order
  obtain ⟨a1, a2, s1, ⟨now1, result1⟩, rfl, shown1⟩ := entry
    (before := i1 ++ .action issueId .issue ⟨since, .issued ticket⟩ stateAtIssue :: i2 ++
      .http (.resp issueId (issuedResponse ticket)) :: t2)
    (during := t3) (after := t4 ++ .http (.req secondId second) :: (t5 ++
      .http (.resp secondId secondResponse) :: t6)) (by simpa using run) (by simpa using wf)
    firstEntry.1
  obtain ⟨b1, b2, s2, ⟨now2, result2⟩, rfl, shown2⟩ := entry
    (before := i1 ++ .action issueId .issue ⟨since, .issued ticket⟩ stateAtIssue :: i2 ++
      .http (.resp issueId (issuedResponse ticket)) :: t2 ++ .http (.req firstId first) :: (a1 ++
      .action firstId (.enter (ticketOf first)) ⟨now1, result1⟩ s1 :: a2) ++
      .http (.resp firstId firstResponse) :: t4)
    (during := t5) (after := t6) (by simpa using run) (by simpa using wf) secondEntry.1
  rw [firstEntry.2, secondEntry.2] at run
  have decided1 := entry_decided (before := i1) (between := i2 ++
    .http (.resp issueId (issuedResponse ticket)) :: t2 ++ .http (.req firstId first) :: a1)
    (by simpa using run)
  have decided2 := entry_decided (before := i1) (between := i2 ++
    .http (.resp issueId (issuedResponse ticket)) :: t2 ++ .http (.req firstId first) :: (a1 ++
      .action firstId (.enter ticket) ⟨now1, result1⟩ s1 :: a2) ++
      .http (.resp firstId firstResponse) :: t4 ++ .http (.req secondId second) :: b1)
    (by simpa using run)
  have ordered := App.withClock_ordered (firstId := firstId) (secondId := secondId)
    (before := i1 ++ .action issueId .issue ⟨since, .issued ticket⟩ stateAtIssue :: i2 ++
      .http (.resp issueId (issuedResponse ticket)) :: t2 ++ .http (.req firstId first) :: a1)
    (between := a2 ++ .http (.resp firstId firstResponse) :: t4 ++
      .http (.req secondId second) :: b1) (by simpa using run)
  simp only at decided1 decided2 ordered shown1 shown2
  have late1 : ¬ now1 < since + lifetime := fun early => by
    rw [decided1, ite_eq_left early] at shown1
    rw [shown1] at firstRefused
    exact absurd firstRefused (by decide)
  rw [shown2, decided2, ite_eq_right fun early => late1 (Nat.lt_of_le_of_lt ordered early)]
  rfl

end Wandler.Tickets
