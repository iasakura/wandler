/-
From what clients see to what the requests did.

A theorem about the clients of an application is about a history: the requests that arrived and the
answers that left. The model speaks of runs, in which requests also act. This file goes from one to the
other, for an application in which a request acts once and answers with the result:

* `App.ProducesOnWire.explained`: behind a history there is a run, `trace` (`App.Explains`).
* `App.Explains.acted`: behind an answer there is the action of its request, in some state.
* `App.Explains.at_action`: that state was reached by a run of the model, so what holds after every run
  holds of it, and the action is a step of the model.
* `App.Explains.in_order`: if a request arrives after the answer to another has left
  (`ArrivesAfter`), it acts in a state that comes after the one which the other has left. What "comes
  after" means is for the application to say, such as that a list has only grown.

`Wandler/Examples/LedgerFacts.lean` uses them.
-/
module

public import Wandler.App.Facts
public import Wandler.App.Routes
public import Wandler.App.Wire
public import Wandler.Http.RoutesFacts

@[expose] public section

namespace Wandler

/-- The request `laterId` arrived after the answer to `firstId` had left. -/
def ArrivesAfter (history : List Event) (laterId firstId : ReqId) : Prop :=
  ∃ (past middle rest : List Event) (first : Response) (later : Request),
    history = past ++ .resp firstId first :: (middle ++ .req laterId later :: rest)

/-- The only route that matches a request gets it. -/
theorem routedProcedure_only {Action Result : Type}
    {routes : List (Route (RouteProcedure Action Result))} (unambiguous : Unambiguous routes)
    {request : Request} {segments : List Bytes} (path : request.pathSegments = some segments)
    {route : Route (RouteProcedure Action Result)} (mem : route ∈ routes)
    (isMatch : route.matches request.method segments)
    (only : ∀ other ∈ routes, other.matches request.method segments → other = route) :
    routedProcedure routes request = route.handler request (route.pattern.values segments) := by
  obtain ⟨chosen, found⟩ :=
    Option.isSome_iff_exists.1 (chosenRoute_isSome unambiguous mem isMatch)
  obtain ⟨mem', isMatch', -⟩ := chosenRoute_spec found
  cases only chosen mem' isMatch'
  unfold routedProcedure routing
  simp only [path, found]

variable {A : App}

/-- `trace` is a run of `A` in which clients see `history`. -/
structure App.Explains (A : App) (trace : List (TraceItem A)) (history : List Event) : Prop where
  run : ∃ (state : A.State) (pending : A.Pending), A.Run trace state pending
  wf : Wf (httpEvents trace)
  seen : wire (httpEvents trace) = history

theorem App.ProducesOnWire.explained {history : List Event} (wf : Wf history)
    (produces : A.ProducesOnWire history) : ∃ trace, A.Explains trace history := by
  obtain ⟨answers, ⟨trace, state, pending, run, rfl⟩, rfl⟩ := produces
  exact ⟨trace, ⟨state, pending, run⟩, (wf_wire _).1 wf, rfl⟩

namespace App.Explains
variable {trace : List (TraceItem A)} {history : List Event} {requestId : ReqId}
  {request : Request} {response : Response}

theorem arrived_iff (explains : A.Explains trace history) :
    .req requestId request ∈ history ↔ .req requestId request ∈ httpEvents trace := by
  rw [← explains.seen]; exact mem_wire_req

/-- What a client gets is an answer of the run, with the same status, and with the same body unless the
request is a `HEAD`. -/
theorem answer (explains : A.Explains trace history) (arrived : .req requestId request ∈ history)
    (notHead : request.method ≠ ascii "HEAD") (sent : .resp requestId response ∈ history) :
    ∃ answer : Response, .resp requestId answer ∈ httpEvents trace ∧
      response.status = answer.status ∧ response.body = answer.body := by
  have arrived := explains.arrived_iff.1 arrived
  have wf := explains.wf
  rw [← explains.seen] at sent
  obtain ⟨past, rest, split⟩ := List.append_of_mem sent
  obtain ⟨past', answer, rest', same, -, rfl, -⟩ := wire_split split
  rw [same] at arrived wf ⊢
  refine ⟨answer, by simp, rfl, ?_⟩
  have method : methodIn past' requestId ≠ ascii "HEAD" := by
    rw [methodIn_eq]
    cases found : requestIn past' requestId with
    | none => simp only; decide
    | some event =>
      obtain ⟨request', rfl, arrived'⟩ := requestIn_some found
      cases req_unique wf arrived (List.mem_append_left _ arrived')
      exact notHead
  rw [Response.onWire_of_ne method]

/-- A request that is answered without an action. -/
theorem responded (explains : A.Explains trace history) {fixed : Response}
    (does : A.procedure request = .respond fixed) (arrived : .req requestId request ∈ history)
    (notHead : request.method ≠ ascii "HEAD") (sent : .resp requestId response ∈ history) :
    response.status = fixed.status ∧ response.body = fixed.body := by
  obtain ⟨answer, sent, status, body⟩ := explains.answer arrived notHead sent
  have arrived := explains.arrived_iff.1 arrived
  obtain ⟨_, _, run⟩ := explains.run
  rcases run.response_explained requestId answer sent with ⟨why, bad, -⟩ | ⟨_, arrived', reaches⟩
  · exact absurd bad (not_bad_of_req explains.wf arrived why)
  cases req_unique explains.wf arrived arrived'
  rw [does] at reaches
  cases Procedure.Follows.of_respond reaches
  exact ⟨status, body⟩

/-- A request that acts once has acted before its answer, and the answer is made from the result. -/
theorem acted (explains : A.Explains trace history) {action : A.Action}
    {respond : A.Result → Response}
    (does : A.procedure request = .perform action fun result => .respond (respond result))
    (arrived : .req requestId request ∈ history) (notHead : request.method ≠ ascii "HEAD")
    (sent : .resp requestId response ∈ history) :
    ∃ (result : A.Result) (stateBefore : A.State),
      .action requestId action result stateBefore ∈ trace ∧
      response.status = (respond result).status ∧ response.body = (respond result).body := by
  obtain ⟨answer, sent, status, body⟩ := explains.answer arrived notHead sent
  have arrived := explains.arrived_iff.1 arrived
  obtain ⟨_, _, run⟩ := explains.run
  rcases run.response_explained requestId answer sent with ⟨why, bad, -⟩ | ⟨_, arrived', reaches⟩
  · exact absurd bad (not_bad_of_req explains.wf arrived why)
  cases req_unique explains.wf arrived arrived'
  rw [does] at reaches
  rcases Procedure.Follows.head reaches with h | ⟨result, ⟨stateBefore, here⟩, h⟩
  · cases h
  · cases Procedure.Follows.of_respond h
    exact ⟨result, stateBefore, here, status, body⟩

/-- The state in which a request acts is one that a run of the model has reached, after requests that
are in the history, and the action is a step of the model. -/
theorem at_action (explains : A.Explains trace history) {action : A.Action} {result : A.Result}
    {stateBefore : A.State} (here : .action requestId action result stateBefore ∈ trace) :
    ∃ (past : List (TraceItem A)) (pending : A.Pending) (stateAfter : A.State),
      A.Run past stateBefore pending ∧ A.step stateBefore action result stateAfter ∧
      ∀ (otherId : ReqId) (other : Request),
        .req otherId other ∈ httpEvents past → .req otherId other ∈ history := by
  obtain ⟨_, _, run⟩ := explains.run
  obtain ⟨past, rest, rfl⟩ := List.append_of_mem here
  obtain ⟨pending, stateAfter, _, runBefore, -, step⟩ := run.at_action
  refine ⟨past, pending, stateAfter, runBefore, step, fun otherId other arrived => ?_⟩
  rw [explains.arrived_iff, httpEvents_append]
  exact List.mem_append_left _ arrived

/-- `follows` relates a state to those that come later. -/
theorem _root_.Wandler.App.Run.prefix_follows {follows : A.State → A.State → Prop}
    (refl : ∀ s, follows s s) (trans : ∀ s t u, follows s t → follows t u → follows s u)
    (steps : ∀ s a x s', A.step s a x s' → follows s s')
    (environment : ∀ s s', A.environment s s' → follows s s')
    {past rest : List (TraceItem A)} {state : A.State} {pending : A.Pending}
    (run : A.Run (past ++ rest) state pending) :
    ∃ stateBefore pendingBefore, A.Run past stateBefore pendingBefore ∧
      follows stateBefore state := by
  induction rest using snocInduction generalizing state pending with
  | nil => rw [List.append_nil] at run; exact ⟨_, _, run, refl _⟩
  | snoc rest item ih =>
    rw [← List.append_assoc] at run
    obtain ⟨_, _, run, moves⟩ := run.snoc
    obtain ⟨s, p, runPast, sofar⟩ := ih run
    refine ⟨s, p, runPast, trans _ _ _ sofar ?_⟩
    cases item with
    | http _ => cases moves; exact refl _
    | action _ _ _ _ => obtain ⟨rfl, step⟩ := moves; exact steps _ _ _ _ step
    | environment _ _ => obtain ⟨rfl, rfl, changes⟩ := moves; exact environment _ _ changes

/-- After an action of a run, the state is one that comes before the last one. -/
theorem _root_.Wandler.App.Run.action_follows {follows : A.State → A.State → Prop}
    (refl : ∀ s, follows s s) (trans : ∀ s t u, follows s t → follows t u → follows s u)
    (steps : ∀ s a x s', A.step s a x s' → follows s s')
    (environment : ∀ s s', A.environment s s' → follows s s')
    {trace : List (TraceItem A)} {state : A.State} {pending : A.Pending}
    (run : A.Run trace state pending) {action : A.Action} {result : A.Result}
    {stateBefore : A.State} (here : .action requestId action result stateBefore ∈ trace) :
    ∃ stateAfter, A.step stateBefore action result stateAfter ∧ follows stateAfter state := by
  obtain ⟨past, rest, rfl⟩ := List.append_of_mem here
  rw [List.append_cons] at run
  obtain ⟨stateAfter, _, run, sofar⟩ := run.prefix_follows refl trans steps environment
  obtain ⟨_, _, _, rfl, step⟩ := run.snoc
  exact ⟨stateAfter, step, sofar⟩

theorem arrivesAfter (explains : A.Explains trace history) {laterId firstId : ReqId}
    (after : ArrivesAfter history laterId firstId) :
    ArrivesAfter (httpEvents trace) laterId firstId := by
  rw [← explains.seen] at after
  obtain ⟨past, middle, rest, first, later, order⟩ := after
  obtain ⟨past', first', rest', same, -, -, order⟩ := wire_split order
  obtain ⟨middle', rest', rfl, -, order⟩ := wireFrom_eq_append order
  obtain ⟨event, rest', rfl, isRequest, -⟩ := wireFrom_eq_cons order
  obtain rfl := wireEvent_eq_req isRequest
  exact ⟨past', middle', rest', first', later, same⟩

/-- If a request arrives after the answer to another has left, it acts after the other, in a state that
comes after the one that the other has left. -/
theorem in_order (explains : A.Explains trace history) {follows : A.State → A.State → Prop}
    (refl : ∀ s, follows s s) (trans : ∀ s t u, follows s t → follows t u → follows s u)
    (steps : ∀ s a x s', A.step s a x s' → follows s s')
    {laterId firstId : ReqId} (after : ArrivesAfter history laterId firstId)
    {firstAction laterAction : A.Action} {firstResult laterResult : A.Result}
    {firstState laterState : A.State}
    (first : .action firstId firstAction firstResult firstState ∈ trace)
    (later : .action laterId laterAction laterResult laterState ∈ trace)
    (environment : ∀ s s', A.environment s s' → follows s s' := by
      exact fun _ _ change => change.elim) :
    ∃ stateAfter, A.step firstState firstAction firstResult stateAfter ∧
      follows stateAfter laterState := by
  have wf := explains.wf
  obtain ⟨_, _, run⟩ := explains.run
  obtain ⟨past, middle, rest, response, request, order⟩ := explains.arrivesAfter after
  obtain ⟨t1, t, rfl, -, order⟩ := httpEvents_split order
  obtain ⟨t2, t3, rfl, -, -⟩ := httpEvents_split order
  have inPast : .action firstId firstAction firstResult firstState ∈ t1 := by
    rcases List.mem_append.1 first with here | here
    · exact here
    rcases List.mem_cons.1 here with here | here
    · cases here
    · exact absurd here (run.no_action_after_response wf _ _ _)
  rw [show t1 ++ .http (.resp firstId response) :: (t2 ++ .http (.req laterId request) :: t3) =
    (t1 ++ .http (.resp firstId response) :: t2) ++ .http (.req laterId request) :: t3 by simp]
    at run wf later
  have inRest : .action laterId laterAction laterResult laterState ∈ t3 := by
    rcases List.mem_append.1 later with here | here
    · exact absurd here (run.no_action_before_request wf _ _ _)
    rcases List.mem_cons.1 here with here | here
    · cases here
    · exact here
  obtain ⟨t4, t5, rfl⟩ := List.append_of_mem inRest
  rw [← List.cons_append, ← List.append_assoc] at run
  obtain ⟨_, _, _, run, -⟩ := run.at_action
  exact run.action_follows refl trans steps environment
    (List.mem_append_left _ (List.mem_append_left _ inPast))

end App.Explains

end Wandler
