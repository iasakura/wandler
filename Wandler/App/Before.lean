/-
What had arrived when an answer left.

`ArrivedBefore history requestId request answerId` says that a request had arrived before the answer to another
left. A theorem of the form "if clients were told this, then somebody had asked for that" uses it: it says not
only that the request is in the history, but that it came first.

* `App.Explains.before_answer`: the requests that arrived before the action of `answerId` arrived before its
  answer;
* `App.Explains.answer_of_action`: if a request acts once, its answer is made from the result of whichever action of
  it is in the run. `App.Explains.acted` in `Wandler/App/Moments.lean` begins with the answer, this with the action;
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

/-- A request whose procedure acts once has one action in a run: whichever is found there, the request has still to be
answered from its result, or was answered from it. -/
theorem App.Run.acts_once {A : App} {trace : List (TraceItem A)} {state : A.State} {pending : A.Pending}
    (run : A.Run trace state pending) (wf : Wf (httpEvents trace)) {requestId : ReqId} {request : Request}
    {action : A.Action} {respond : A.Result → Response}
    (does : A.procedure request = .perform action fun result => .respond (respond result))
    (arrived : .req requestId request ∈ httpEvents trace) {found : A.Action} {result : A.Result}
    {stateBefore : A.State} (here : .action requestId found result stateBefore ∈ trace) :
    pending requestId = some (.respond (respond result)) ∨
      (pending requestId = none ∧
        ∀ answer, .resp requestId answer ∈ httpEvents trace → answer = respond result) := by
  induction run generalizing found result stateBefore with
  | start => cases here
  | @requestArrives trace _ _ otherId other run ih =>
    have here : .action requestId found result stateBefore ∈ trace := by simpa using here
    obtain ⟨before, after, split⟩ := List.append_of_mem here
    have earlier : ∃ request, .req requestId request ∈ httpEvents trace := by
      rw [split] at run
      obtain ⟨_, _, _, run, isPending, -⟩ := run.at_action
      obtain ⟨request, arrived, -⟩ := run.pending_follows isPending
      exact ⟨request, by rw [split, httpEvents_append]; exact List.mem_append_left _ arrived⟩
    obtain ⟨_, earlier⟩ := earlier
    rw [httpEvents_append, httpEvents_http] at wf arrived ⊢
    have differ : requestId ≠ otherId := by
      rintro rfl; exact (req_fresh wf).1 _ earlier
    have arrived : .req requestId request ∈ httpEvents trace := by simpa [differ] using arrived
    simpa [App.Pending.set, differ] using ih ((wf_snoc _ _).1 wf).1 arrived here
  | @actionHappens trace _ _ _ otherId _ next got run isPending step ih =>
    rw [httpEvents_append, httpEvents_action, List.append_nil] at wf arrived ⊢
    by_cases isOther : requestId = otherId
    · subst isOther
      rcases List.mem_append.1 here with here | here
      · rcases ih wf arrived here with isPending' | ⟨isPending', -⟩
        · rw [isPending] at isPending'; cases isPending'
        · rw [isPending] at isPending'; cases isPending'
      · cases List.mem_singleton.1 here
        obtain ⟨request', arrived', follows⟩ := run.pending_follows isPending
        cases req_unique wf arrived arrived'
        rw [does] at follows
        have isNext : next = fun result => .respond (respond result) := by
          rcases Procedure.Follows.head follows with h | ⟨_, -, h⟩
          · cases h; rfl
          · cases Procedure.Follows.of_respond h
        subst isNext
        exact .inl (by simp [App.Pending.set])
    · have here : .action requestId found result stateBefore ∈ trace := by
        rcases List.mem_append.1 here with here | here
        · exact here
        · cases List.mem_singleton.1 here; exact absurd rfl isOther
      simpa [App.Pending.set, isOther] using ih wf arrived here
  | @responseLeaves trace _ _ otherId response run isPending ih =>
    have here : .action requestId found result stateBefore ∈ trace := by simpa using here
    rw [httpEvents_append, httpEvents_http] at wf arrived ⊢
    have arrived : .req requestId request ∈ httpEvents trace := by simpa using arrived
    have known := ih ((wf_snoc _ _).1 wf).1 arrived here
    by_cases isOther : requestId = otherId
    · subst isOther
      rcases known with isPending' | ⟨isPending', -⟩
      · rw [isPending] at isPending'
        cases isPending'
        refine .inr ⟨by simp [App.Pending.set], fun answer sent => ?_⟩
        rcases List.mem_append.1 sent with sent | sent
        · rw [run.answered_done ((wf_snoc _ _).1 wf).1 sent] at isPending; cases isPending
        · cases List.mem_singleton.1 sent; rfl
      · rw [isPending] at isPending'; cases isPending'
    · simpa [App.Pending.set, isOther] using known
  | @refusedArrives trace _ _ _ _ run ih =>
    have here : .action requestId found result stateBefore ∈ trace := by simpa using here
    rw [httpEvents_append, httpEvents_http] at wf arrived ⊢
    have arrived : .req requestId request ∈ httpEvents trace := by simpa using arrived
    simpa using ih ((wf_snoc _ _).1 wf).1 arrived here
  | @refusalLeaves trace _ _ otherId why run refused ih =>
    have here : .action requestId found result stateBefore ∈ trace := by simpa using here
    rw [httpEvents_append, httpEvents_http] at wf arrived ⊢
    have arrived' : .req requestId request ∈ httpEvents trace := by simpa using arrived
    have wf' := ((wf_snoc _ _).1 wf).1
    have differ : requestId ≠ otherId := by
      rintro rfl; exact not_bad_of_req wf' arrived' why refused
    simpa [differ] using ih wf' arrived' here
  | @environmentActs trace _ _ _ run change ih =>
    have here : .action requestId found result stateBefore ∈ trace := by simpa using here
    rw [httpEvents_append, httpEvents_environment, List.append_nil] at wf arrived ⊢
    exact ih wf arrived here

/-- What the answer to a request is, if the request acts once and its action had the result `result`. -/
theorem App.Explains.answer_of_action {A : App} {trace : List (TraceItem A)} {history : List Event}
    (explains : A.Explains trace history) {requestId : ReqId} {request : Request} {response : Response}
    {action : A.Action} {respond : A.Result → Response}
    (does : A.procedure request = .perform action fun result => .respond (respond result))
    (arrived : .req requestId request ∈ history) (notHead : request.method ≠ ascii "HEAD")
    {found : A.Action} {result : A.Result} {stateBefore : A.State}
    (here : .action requestId found result stateBefore ∈ trace) (sent : .resp requestId response ∈ history) :
    response.status = (respond result).status ∧ response.body = (respond result).body := by
  obtain ⟨answer, sent, status, body⟩ := explains.answer arrived notHead sent
  obtain ⟨_, _, run⟩ := explains.run
  rcases run.acts_once explains.wf does (explains.arrived_iff.1 arrived) here with isPending | ⟨-, isAnswer⟩
  · rw [run.answered_done explains.wf sent] at isPending; cases isPending
  · rw [← isAnswer answer sent]; exact ⟨status, body⟩

/-- **What an action has made true is still true when a later request acts**, if each request that acts between the
two keeps it. Such a request had arrived before the answer to the later one, and the first one did not arrive after the
answer to it. -/
theorem App.Explains.still {A : App} {trace : List (TraceItem A)} {history : List Event}
    (explains : A.Explains trace history) {firstId laterId : ReqId}
    (after : ArrivesAfter history laterId firstId)
    {firstAction laterAction : A.Action} {firstResult laterResult : A.Result} {firstState laterState : A.State}
    (first : .action firstId firstAction firstResult firstState ∈ trace)
    (later : .action laterId laterAction laterResult laterState ∈ trace)
    {response : Response} (sent : .resp laterId response ∈ history)
    {allowed : Request → A.Action → Prop} (ok : ∀ request, (A.procedure request).AllActions (allowed request))
    {Still : A.State → Prop} (begins : ∀ state, A.step firstState firstAction firstResult state → Still state)
    (stays : ∀ (otherId : ReqId) (other : Request) (action : A.Action) (result : A.Result) (state next : A.State),
      ArrivedBefore history otherId other laterId → ¬ ArrivesAfter history firstId otherId →
      allowed other action → A.step state action result next → Still state → Still next)
    (environment : ∀ state next, A.environment state next → Still state → Still next := by
      exact fun _ _ change => change.elim) : Still laterState := by
  have wf := explains.wf
  obtain ⟨_, _, run⟩ := explains.run
  have noEarlier : ∀ otherId, ArrivesAfter history firstId otherId →
      ∃ (past rest : List (TraceItem A)) (answer : Response) (request : Request) (middle : List (TraceItem A)),
        trace = past ++ .http (.resp otherId answer) :: (middle ++ .http (.req firstId request) :: rest) := by
    intro otherId was
    obtain ⟨_, _, _, answer, request, order⟩ := explains.arrivesAfter was
    obtain ⟨t1, t, rfl, -, order⟩ := httpEvents_split order
    obtain ⟨t2, t3, rfl, -, -⟩ := httpEvents_split order
    exact ⟨t1, t3, answer, request, t2, rfl⟩
  obtain ⟨past, rest, pending, _, _, rfl, runPast, -, -, before⟩ := explains.before_answer later sent
  -- The first request acted before the later one.
  have inPast : .action firstId firstAction firstResult firstState ∈ past := by
    obtain ⟨_, _, _, answer, request, order⟩ := explains.arrivesAfter after
    obtain ⟨t1, t, same, -, order⟩ := httpEvents_split order
    obtain ⟨t2, t3, rfl, -, -⟩ := httpEvents_split order
    have inFirst : .action firstId firstAction firstResult firstState ∈ t1 := by
      rw [same] at first run wf
      rcases List.mem_append.1 first with here | here
      · exact here
      rcases List.mem_cons.1 here with here | here
      · cases here
      · exact absurd here (run.no_action_after_response wf _ _ _)
    have same' : past ++ .action laterId laterAction laterResult laterState :: rest =
        (t1 ++ .http (.resp firstId answer) :: t2) ++ .http (.req laterId request) :: t3 := by rw [same]; simp
    rcases split_order same' with ⟨-, h⟩ | ⟨between, here⟩ | ⟨between, rfl⟩
    · cases h
    · rw [same'] at run wf
      refine absurd ?_ (run.no_action_before_request wf laterAction laterResult laterState)
      rw [here]; simp
    · simp [inFirst]
  obtain ⟨start, between, rfl⟩ := List.append_of_mem inPast
  suffices ∀ (middle : List (TraceItem A)) (state : A.State) (pending : A.Pending), middle <+: between →
      A.Run (start ++ .action firstId firstAction firstResult firstState :: middle) state pending →
      Still state from this between _ _ List.prefix_rfl runPast
  intro middle
  induction middle using snocInduction with
  | nil =>
    intro state pending _ run
    obtain ⟨_, _, _, rfl, step⟩ := run.snoc
    exact begins _ step
  | snoc middle item ih =>
    intro state pending isPrefix runHere
    rw [← List.cons_append, ← List.append_assoc] at runHere
    obtain ⟨_, _, runBefore, moves⟩ := runHere.snoc
    have sofar := ih _ _ ((List.prefix_append _ _).trans isPrefix) runBefore
    cases item with
    | http _ => cases moves; exact sofar
    | environment _ _ => obtain ⟨rfl, rfl, changes⟩ := moves; exact environment _ _ changes sofar
    | action otherId action result held =>
      obtain ⟨rfl, step⟩ := moves
      obtain ⟨tail, rfl⟩ := isPrefix
      obtain ⟨other, arrived, isAllowed⟩ := App.Run.action_allowed ok runHere (requestId := otherId)
        (List.mem_append_right _ (List.mem_singleton.2 rfl))
      refine stays otherId other action result _ _ (before _ _ ?_) (fun was => ?_) isAllowed step sofar
      · rw [List.append_cons, ← List.append_assoc, ← List.append_assoc, httpEvents_append]
        exact List.mem_append_left _ (by simpa using arrived)
      · obtain ⟨t1, t3, answer, request, t2, same⟩ := noEarlier otherId was
        rw [same] at run wf
        have order : start ++ .action firstId firstAction firstResult firstState ::
              (middle ++ [.action otherId action result held] ++ tail ++
                .action laterId laterAction laterResult laterState :: rest) =
            (t1 ++ .http (.resp otherId answer) :: t2) ++ .http (.req firstId request) :: t3 := by
          simpa using same
        rcases split_order order with ⟨-, h⟩ | ⟨more, here⟩ | ⟨more, rfl⟩
        · cases h
        · rw [← List.cons_append, ← List.append_assoc] at run wf
          refine run.no_action_before_request wf firstAction firstResult firstState ?_
          rw [here]; simp
        · have isRest := (List.append_cancel_left ((List.append_assoc _ _ _).symm.trans order))
          have isRest := (List.cons.inj isRest).2
          refine run.no_action_after_response wf action result held ?_
          rw [← isRest]; simp

end Wandler
