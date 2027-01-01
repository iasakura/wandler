/-
The model of cmd/expiry: a server that shows a document until the document expires.

No request makes it expire. The server does that by itself, so in the model it is a change without a
request (`App.environment`). An expired document never comes back, which is what `gone_for_good`
needs: when a client has been told that the document is gone, whoever asks later is told the same.
-/
module

public import Wandler.App.Facts

@[expose] public section

noncomputable section

namespace Wandler.Expiry

inductive Status where
  | shown
  | expired

/-- What a request does: it looks whether the document has expired. -/
inductive Action where
  | look

def shownResponse (content : Bytes) : Response := { status := 200, body := content }

def goneResponse : Response := { status := 410, body := ascii "Gone\n" }

def responseOf (content : Bytes) : Status → Response
  | .shown => shownResponse content
  | .expired => goneResponse

/-- The application that shows `content`. -/
abbrev expiryApp (content : Bytes) : App where
  State := Status
  Action := Action
  Result := Status
  initial := .shown
  step stateBefore _ result stateAfter := result = stateBefore ∧ stateAfter = stateBefore
  procedure _ := .perform .look fun status => .respond (responseOf content status)
  environment stateBefore stateAfter := stateBefore = .shown ∧ stateAfter = .expired

variable {content : Bytes}

/-- A response is the framework's own answer to bytes that it refuses, or says what its request
saw. -/
theorem response_explained {trace : List (TraceItem (expiryApp content))} {state : Status}
    {pending : (expiryApp content).Pending} (run : (expiryApp content).Run trace state pending)
    {requestId : ReqId} {response : Response}
    (sent : .resp requestId response ∈ httpEvents trace) :
    (∃ why, .bad requestId why ∈ httpEvents trace ∧ response = .refusal why) ∨
    ∃ status stateBefore : Status, .action requestId .look status stateBefore ∈ trace ∧
      response = responseOf content status := by
  have single : (expiryApp content).SingleAction (fun _ => .look)
    fun _ status => responseOf content status := fun _ => rfl
  rcases run.single_action_response single requestId response sent with
    bad | ⟨_, status, _, ⟨stateBefore, performed⟩, told⟩
  · exact .inl bad
  · exact .inr ⟨status, stateBefore, performed, told⟩

/-- Once a response that says that the document is gone has left, a request that arrives later is
told the same. -/
theorem gone_for_good
    {beforeResponse between afterArrival later : List Event}
    {goneId laterId : ReqId} {laterRequest : Request} {gone response : Response}
    (produces : (expiryApp content).Produces
      (beforeResponse ++ .resp goneId gone :: (between ++ .req laterId laterRequest ::
        (afterArrival ++ .resp laterId response :: later))))
    (wf : Wf (beforeResponse ++ .resp goneId gone :: (between ++ .req laterId laterRequest ::
      (afterArrival ++ .resp laterId response :: later))))
    (isGone : gone.status = 410) :
    response = goneResponse := by
  obtain ⟨trace, state, pending, run, order⟩ := produces
  rw [← order] at wf
  obtain ⟨t1, rest, rfl, -, order'⟩ := httpEvents_split order
  obtain ⟨t2, t3, rfl, -, sent⟩ := httpEvents_split order'
  -- the first request saw that the document had expired, before its response left
  obtain ⟨seen, performed⟩ : ∃ seen, .action goneId .look .expired seen ∈ t1 := by
    rcases response_explained run (requestId := goneId) (response := gone)
        (mem_httpEvents.2 (by simp)) with
      ⟨why, -, rfl⟩ | ⟨status, seen, performed, rfl⟩
    · cases why <;> cases isGone
    cases status with
    | shown => cases isGone
    | expired =>
      refine ⟨seen, (List.mem_append.1 performed).resolve_right fun h => ?_⟩
      rcases List.mem_cons.1 h with h | h
      · cases h
      · exact run.no_action_after_response wf _ _ _ h
  -- the second one looked after it had arrived
  rw [show t1 ++ .http (.resp goneId gone) :: (t2 ++ .http (.req laterId laterRequest) :: t3) =
    (t1 ++ .http (.resp goneId gone) :: t2) ++ .http (.req laterId laterRequest) :: t3 by simp]
    at run wf
  obtain ⟨status, seenLater, looked, rfl⟩ : ∃ status seenLater,
      .action laterId .look status seenLater ∈ t3 ∧ response = responseOf content status := by
    have sent : .http (.resp laterId response) ∈ t3 :=
      mem_httpEvents.1 (sent ▸ List.mem_append_right _ List.mem_cons_self)
    rcases response_explained run (requestId := laterId) (response := response)
        (mem_httpEvents.2 (by simp [sent])) with
      ⟨why, bad, -⟩ | ⟨status, seenLater, performed, told⟩
    · exact absurd bad (not_bad_of_req wf (r := laterRequest) (mem_httpEvents.2 (by simp)) why)
    refine ⟨status, seenLater, ?_, told⟩
    rcases List.mem_append.1 performed with h | h
    · exact absurd h (run.no_action_before_request wf _ _ _)
    · rcases List.mem_cons.1 h with h | h
      · cases h
      · exact h
  -- nothing brings the document back between the two
  obtain ⟨t4, t5, rfl⟩ := List.append_of_mem performed
  obtain ⟨t6, t7, rfl⟩ := List.append_of_mem looked
  rw [show (t4 ++ .action goneId .look .expired seen :: t5) ++ .http (.resp goneId gone) :: t2 ++
      .http (.req laterId laterRequest) :: (t6 ++ .action laterId .look status seenLater :: t7) =
    (t4 ++ [.action goneId .look .expired seen]) ++ (t5 ++ .http (.resp goneId gone) :: t2 ++
      .http (.req laterId laterRequest) :: t6) ++
      .action laterId .look status seenLater :: t7 by simp] at run
  obtain ⟨_, _, _, run, -, rfl, -⟩ := run.at_action
  have still : status = .expired := App.Run.stable (A := expiryApp content)
    (fun state : Status => state = .expired)
    (fun _ _ _ _ step expired => step.2.trans expired)
    (fun _ _ run => by obtain ⟨_, _, _, rfl, seen, same⟩ := run.snoc; exact same.trans seen.symm)
    run (fun _ _ change _ => change.2)
  rw [still]; rfl

end Wandler.Expiry
