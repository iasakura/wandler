/-
What had arrived when an answer left.

`ArrivedBefore history requestId request answerId` says that a request had arrived before the answer to another
left. A theorem of the form "if clients were told this, then somebody had asked for that" uses it: it says not
only that the request is in the history, but that it came first.

* `App.Explains.before_answer`: the requests that arrived before the action of `answerId` arrived before its
  answer;
* `split_order`: of two items of a run one is before the other, or they are the same.

`Wandler/Examples/BookingHistory.lean` uses them.
-/
module

public import Wandler.App.Moments

@[expose] public section

namespace Wandler

/-- The request `requestId`, which is `request`, arrived before the answer to the request `answerId` left. -/
def ArrivedBefore (history : List Event) (requestId : ReqId) (request : Request) (answerId : ReqId) : Prop :=
  ∃ (past rest : List Event) (answer : Response),
    history = past ++ .resp answerId answer :: rest ∧ .req requestId request ∈ past

theorem ArrivedBefore.arrived {history : List Event} {requestId answerId : ReqId} {request : Request}
    (before : ArrivedBefore history requestId request answerId) : .req requestId request ∈ history := by
  obtain ⟨past, rest, answer, rfl, mem⟩ := before; exact List.mem_append_left _ mem

theorem split_order {α : Type} {past rest past' rest' : List α} {item item' : α}
    (same : past ++ item :: rest = past' ++ item' :: rest') :
    past = past' ∧ item = item' ∨ (∃ between, past' = past ++ item :: between) ∨
      ∃ between, past = past' ++ item' :: between := by
  rcases List.append_eq_append_iff.1 same with ⟨more, rfl, left⟩ | ⟨more, rfl, left⟩
  · cases more with
    | nil => cases left; exact .inl ⟨by simp, rfl⟩
    | cons _ more => cases left; exact .inr (.inl ⟨more, rfl⟩)
  · cases more with
    | nil => cases left; exact .inl ⟨by simp, rfl⟩
    | cons _ more => cases left; exact .inr (.inr ⟨more, rfl⟩)

/-- The run up to an action whose request was answered: the requests that had arrived then had arrived before
the answer left. -/
theorem App.Explains.before_answer {A : App} {trace : List (TraceItem A)} {history : List Event}
    (explains : A.Explains trace history) {requestId : ReqId} {action : A.Action} {result : A.Result}
    {stateBefore : A.State} {response : Response}
    (here : .action requestId action result stateBefore ∈ trace) (sent : .resp requestId response ∈ history) :
    ∃ (past rest : List (TraceItem A)) (pending pendingAfter : A.Pending) (stateAfter : A.State),
      trace = past ++ .action requestId action result stateBefore :: rest ∧
      A.Run past stateBefore pending ∧ A.step stateBefore action result stateAfter ∧
      A.Run (past ++ [.action requestId action result stateBefore]) stateAfter pendingAfter ∧
      ∀ (otherId : ReqId) (other : Request),
        .req otherId other ∈ httpEvents past → ArrivedBefore history otherId other requestId := by
  obtain ⟨_, _, run⟩ := explains.run
  have wf := explains.wf
  obtain ⟨seenBefore, seenAfter, split⟩ := List.append_of_mem sent
  obtain ⟨before, answer, after, same, isBefore, -, -⟩ := wire_split (explains.seen.trans split)
  obtain ⟨first, last, rfl, rfl, -⟩ := httpEvents_split same
  have inFirst : .action requestId action result stateBefore ∈ first := by
    rcases List.mem_append.1 here with here | here
    · exact here
    rcases List.mem_cons.1 here with here | here
    · cases here
    · exact absurd here (run.no_action_after_response wf _ _ _)
  obtain ⟨past, rest, rfl⟩ := List.append_of_mem inFirst
  rw [List.append_assoc, List.cons_append] at run
  have run' := run
  rw [List.append_cons] at run'
  obtain ⟨stateAfter, pendingAfter, runAfter⟩ := run'.prefix
  obtain ⟨_, _, runBefore, rfl, step⟩ := runAfter.snoc
  refine ⟨past, _, _, pendingAfter, stateAfter, by rw [List.append_assoc, List.cons_append], runBefore, step,
    runAfter, fun otherId other arrived => ⟨seenBefore, seenAfter, response, split, ?_⟩⟩
  rw [← isBefore, mem_wire_req, httpEvents_append]
  exact List.mem_append_left _ arrived

end Wandler
