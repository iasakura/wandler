/-
A request that changes nothing.

`App.ProducesOnWire.without`: if the application answers a request without any action, then what clients see besides
this request and its answer is what the application could also have shown if the request had never been sent. So
neither the state nor any other answer depends on it.
-/
module

public import Wandler.App.Moments

@[expose] public section

namespace Wandler

/-- The request that the event is about. -/
def Event.requestId : Event → ReqId
  | .req requestId _ | .bad requestId _ | .resp requestId _ | .junk requestId => requestId

/-- The events of the history that are about other requests. -/
def without (history : List Event) (requestId : ReqId) : List Event :=
  history.filter fun event => event.requestId ≠ requestId

theorem without_append (history more : List Event) (requestId : ReqId) :
    without (history ++ more) requestId = without history requestId ++ without more requestId :=
  List.filter_append ..

theorem without_own {event : Event} {requestId : ReqId} (own : event.requestId = requestId) :
    without [event] requestId = [] := by simp [without, own]

theorem without_other {event : Event} {requestId : ReqId} (other : event.requestId ≠ requestId) :
    without [event] requestId = [event] := by simp [without, other]

theorem wireEvent_requestId (past : List Event) (event : Event) : (wireEvent past event).requestId = event.requestId := by
  cases event <;> rfl

theorem methodIn_without (history : List Event) {requestId otherId : ReqId} (other : otherId ≠ requestId) :
    methodIn (without history requestId) otherId = methodIn history otherId := by
  unfold methodIn without
  rw [List.find?_filter]
  congr 2
  funext event
  cases event <;> simp [Event.requestId]
  rintro rfl
  exact decide_eq_true other

theorem wire_without (history : List Event) (requestId : ReqId) :
    wire (without history requestId) = without (wire history) requestId := by
  induction history using snocInduction with
  | nil => rfl
  | snoc history event ih =>
    rw [wire_snoc, without_append, without_append, ← ih]
    by_cases own : event.requestId = requestId
    · rw [without_own own, without_own ((wireEvent_requestId _ _).trans own)]; simp
    · rw [without_other own, without_other (by rwa [wireEvent_requestId]), wire_snoc]
      congr 2
      cases event with
      | resp otherId response =>
        simp only [wireEvent]
        rw [methodIn_without history (show otherId ≠ requestId from own)]
      | _ => rfl

variable {A : App}

/-- The run without a request that takes no action. -/
theorem App.Run.without {trace : List (TraceItem A)} {state : A.State} {pending : A.Pending}
    (run : A.Run trace state pending) {requestId : ReqId}
    (noAction : ∀ request, .req requestId request ∈ httpEvents trace →
      ∃ response, A.procedure request = .respond response) :
    (∃ rest : List (TraceItem A), A.Run rest state (pending.set requestId none) ∧
      httpEvents rest = Wandler.without (httpEvents trace) requestId) ∧
    ∀ left, pending requestId = some left → ∃ response, left = .respond response := by
  have same (pending : A.Pending) (entry) :
      (pending.set requestId entry).set requestId none = pending.set requestId none := by
    funext otherId; unfold App.Pending.set; split <;> rfl
  have swap (pending : A.Pending) (entry) {otherId : ReqId} (other : otherId ≠ requestId) :
      (pending.set otherId entry).set requestId none = (pending.set requestId none).set otherId entry := by
    funext thirdId; unfold App.Pending.set
    by_cases h : thirdId = requestId <;> by_cases h' : thirdId = otherId <;> simp_all
  have at_other (pending : A.Pending) {otherId : ReqId} (other : otherId ≠ requestId) :
      pending.set requestId none otherId = pending otherId := by unfold App.Pending.set; simp [other]
  have at_own (pending : A.Pending) (entry) : pending.set requestId entry requestId = entry := by
    unfold App.Pending.set; simp
  have at_mine (pending : A.Pending) (entry) {otherId : ReqId} (other : otherId ≠ requestId) :
      pending.set otherId entry requestId = pending requestId := by unfold App.Pending.set; simp [Ne.symm other]
  induction run with
  | start =>
    refine ⟨⟨[], ?_, rfl⟩, nofun⟩
    rw [show (App.Pending.set (A := A) (fun _ => none) requestId none) = fun _ => none by
      funext otherId; unfold App.Pending.set; split <;> rfl]
    exact .start
  | @requestArrives trace state pending otherId request run ih =>
    obtain ⟨⟨rest, runs, events⟩, left⟩ := ih fun request mem => noAction request (by
      rw [httpEvents_append]; exact List.mem_append_left _ mem)
    rw [httpEvents_append, httpEvents_http, without_append, ← events]
    by_cases own : otherId = requestId
    · subst own
      rw [without_own (event := .req otherId request) (requestId := otherId) rfl, List.append_nil, same, at_own]
      refine ⟨⟨rest, runs, rfl⟩, fun procedure isLeft => ?_⟩
      cases isLeft
      exact noAction request (by rw [httpEvents_append, httpEvents_http]; simp)
    · rw [without_other (event := .req otherId request) own, swap _ _ own, at_mine _ _ own]
      exact ⟨⟨_, .requestArrives otherId request runs, by rw [httpEvents_append, httpEvents_http]⟩, left⟩
  | @actionHappens trace before after pending otherId action next result run isPending step ih =>
    obtain ⟨⟨rest, runs, events⟩, left⟩ := ih fun request mem => noAction request (by
      rw [httpEvents_append]; exact List.mem_append_left _ mem)
    have own : otherId ≠ requestId := by
      rintro rfl
      obtain ⟨_, h⟩ := left _ isPending
      cases h
    have silent (item : List (TraceItem A)) :
        httpEvents (item ++ [.action otherId action result before]) = httpEvents item := by
      rw [httpEvents_append]; exact List.append_nil _
    rw [silent, swap _ _ own, at_mine _ _ own]
    exact ⟨⟨_, .actionHappens runs (by rw [at_other _ own]; exact isPending) step, (silent _).trans events⟩, left⟩
  | @responseLeaves trace state pending otherId response run isPending ih =>
    obtain ⟨⟨rest, runs, events⟩, left⟩ := ih fun request mem => noAction request (by
      rw [httpEvents_append]; exact List.mem_append_left _ mem)
    rw [httpEvents_append, httpEvents_http, without_append, ← events]
    by_cases own : otherId = requestId
    · subst own
      rw [without_own (event := .resp otherId response) (requestId := otherId) rfl, List.append_nil, same, at_own]
      exact ⟨⟨rest, runs, rfl⟩, nofun⟩
    · rw [without_other (event := .resp otherId response) own, swap _ _ own, at_mine _ _ own]
      exact ⟨⟨_, .responseLeaves runs (by rw [at_other _ own]; exact isPending),
        by rw [httpEvents_append, httpEvents_http]⟩, left⟩
  | @refusedArrives trace state pending otherId why run ih =>
    obtain ⟨⟨rest, runs, events⟩, left⟩ := ih fun request mem => noAction request (by
      rw [httpEvents_append]; exact List.mem_append_left _ mem)
    rw [httpEvents_append, httpEvents_http, without_append, ← events]
    by_cases own : otherId = requestId
    · rw [without_own (event := .bad otherId why) own, List.append_nil]; exact ⟨⟨rest, runs, rfl⟩, left⟩
    · rw [without_other (event := .bad otherId why) own]
      exact ⟨⟨_, .refusedArrives otherId why runs, by rw [httpEvents_append, httpEvents_http]⟩, left⟩
  | @refusalLeaves trace state pending otherId why run isBad ih =>
    obtain ⟨⟨rest, runs, events⟩, left⟩ := ih fun request mem => noAction request (by
      rw [httpEvents_append]; exact List.mem_append_left _ mem)
    rw [httpEvents_append, httpEvents_http, without_append, ← events]
    by_cases own : otherId = requestId
    · rw [without_own (event := .resp otherId (.refusal why)) own, List.append_nil]; exact ⟨⟨rest, runs, rfl⟩, left⟩
    · rw [without_other (event := .resp otherId (.refusal why)) own]
      refine ⟨⟨_, .refusalLeaves (why := why) runs ?_, by rw [httpEvents_append, httpEvents_http]⟩, left⟩
      rw [events]
      exact List.mem_filter.2 ⟨isBad, decide_eq_true own⟩
  | @environmentActs trace before after pending run changes ih =>
    obtain ⟨⟨rest, runs, events⟩, left⟩ := ih fun request mem => noAction request (by
      rw [httpEvents_append]; exact List.mem_append_left _ mem)
    have silent (item : List (TraceItem A)) : httpEvents (item ++ [.environment before after]) = httpEvents item := by
      rw [httpEvents_append]; exact List.append_nil _
    rw [silent]
    exact ⟨⟨_, .environmentActs runs changes, (silent _).trans events⟩, left⟩

/-- **A request without an action changes nothing**: the events of the other requests are what the application also
produces if this one is never sent. -/
theorem App.ProducesOnWire.without {history : List Event} (produces : A.ProducesOnWire history) {requestId : ReqId}
    (noAction : ∀ request, .req requestId request ∈ history → ∃ response, A.procedure request = .respond response) :
    A.ProducesOnWire (Wandler.without history requestId) := by
  obtain ⟨_, ⟨trace, state, pending, run, rfl⟩, rfl⟩ := produces
  obtain ⟨⟨rest, runs, events⟩, -⟩ := run.without fun request mem => noAction request (mem_wire_req.2 mem)
  exact ⟨_, ⟨rest, state, _, runs, rfl⟩, by rw [events, wire_without]⟩

end Wandler
