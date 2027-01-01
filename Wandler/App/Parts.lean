/-
What clients see of a run of a model while the parts of responses leave.

A handler may send its response in parts, between its actions. Its model is the same `App`: the
procedure of a request says which actions it takes and which response it gives at the end.
`A.Shows trace stream` says what clients may have while the model behaves as `trace`: a part may
leave as soon as `A` could give, at once, a response that begins with what the client then has. So
it does not matter for the model how the handler cuts its response into parts, or whether it does.

One run explains all that has left, also of the responses that never become complete. So what two
clients have of two responses belongs together, as what they have of complete responses does.

`App.ProducesStream` is the standard for the history with the parts of responses, as
`App.ProducesOnWire` is for the history of whole messages. It says more than this one:
`App.ProducesStream.onWire` and `App.ProducesStream.partsFit`, in
`Wandler/App/StreamContract.lean`.
-/
module

public import Wandler.Framework.Wire
public import Wandler.Http.Parts

@[expose] public section

namespace Wandler

variable {A : App}

/-! ## What may leave -/

/-- After `trace`, `A` could give `response` to `requestId` at once: with actions of this request,
and without anything else that happens. -/
def App.CouldAnswer (A : App) (trace : List (TraceItem A)) (requestId : ReqId)
    (response : Response) : Prop :=
  ∃ (own : List (TraceItem A)) (state : A.State) (pending : A.Pending),
    (∀ item ∈ own, ∃ action result stateBefore,
      item = .action requestId action result stateBefore) ∧
    A.Run (trace ++ own ++ [.http (.resp requestId response)]) state pending

/-- `stream` is what clients may see while `A` behaves as `trace`. -/
inductive App.Shows (A : App) : List (TraceItem A) → List StreamEvent → Prop
  | start : A.Shows [] []
  /-- A whole message arrives or is complete. Clients see it as `wire` says. -/
  | eventHappens {trace : List (TraceItem A)} {stream : List StreamEvent} (event : Event) :
      A.Shows trace stream →
      A.Shows (trace ++ [.http event]) (stream ++ [.whole (wireEvent (httpEvents trace) event)])
  /-- `A` does something that no client sees. -/
  | unseenHappens {trace : List (TraceItem A)} {stream : List StreamEvent} (item : TraceItem A) :
      A.Shows trace stream →
      httpEvents [item] = [] →
      A.Shows (trace ++ [item]) stream
  /-- A part leaves of a response that `A` could give now, as clients get it. -/
  | partLeaves {trace : List (TraceItem A)} {stream : List StreamEvent} {requestId : ReqId}
      {response : Response} {part : StreamEvent} :
      A.Shows trace stream →
      A.CouldAnswer trace requestId response →
      NextPart stream requestId (response.onWire (methodIn (httpEvents trace) requestId)) part →
      A.Shows trace (stream ++ [part])

/-- `stream` is what clients may see of a server for `A`: one run of `A` explains all of it. -/
def App.ProducesStream (A : App) (stream : List StreamEvent) : Prop :=
  ∃ (trace : List (TraceItem A)) (state : A.State) (pending : A.Pending),
    A.Run trace state pending ∧ A.Shows trace stream

/-! ## What follows -/

variable {trace : List (TraceItem A)} {stream : List StreamEvent}

/-- Without the parts, clients see the history on the wire. -/
theorem App.Shows.wholeOf_eq (shows : A.Shows trace stream) :
    wholeOf stream = wire (httpEvents trace) := by
  induction shows with
  | start => rfl
  | eventHappens event _ ih =>
    rw [wholeOf_append, ih, httpEvents_append, httpEvents_http, wire_snoc]
    rfl
  | unseenHappens item _ unseen ih => rw [ih, httpEvents_append, unseen, List.append_nil]
  | partLeaves _ _ next ih => rw [next.wholeOf_snoc, ih]

/-- What clients have seen at an earlier moment, they saw of the same run. -/
theorem App.Shows.before {before after : List StreamEvent}
    (shows : A.Shows trace (before ++ after)) :
    ∃ traceBefore traceAfter, trace = traceBefore ++ traceAfter ∧ A.Shows traceBefore before := by
  generalize whole : before ++ after = stream at shows
  induction shows generalizing after with
  | start =>
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 whole
    exact ⟨[], [], rfl, .start⟩
  | @eventHappens trace stream event shows ih =>
    rcases List.eq_nil_or_concat after with rfl | ⟨after, last, rfl⟩
    · rw [List.append_nil] at whole
      subst whole
      exact ⟨_, [], by simp, .eventHappens event shows⟩
    · rw [List.concat_eq_append, ← List.append_assoc] at whole
      obtain ⟨rfl, -⟩ := List.append_inj' whole rfl
      obtain ⟨traceBefore, traceAfter, rfl, earlier⟩ := ih rfl
      exact ⟨traceBefore, _, List.append_assoc .., earlier⟩
  | unseenHappens item _ _ ih =>
    obtain ⟨traceBefore, traceAfter, rfl, shows⟩ := ih whole
    exact ⟨traceBefore, _, List.append_assoc .., shows⟩
  | @partLeaves trace stream requestId response part shows could next ih =>
    rcases List.eq_nil_or_concat after with rfl | ⟨after, last, rfl⟩
    · rw [List.append_nil] at whole
      subst whole
      exact ⟨_, [], by simp, .partLeaves shows could next⟩
    · rw [List.concat_eq_append, ← List.append_assoc] at whole
      obtain ⟨rfl, -⟩ := List.append_inj' whole rfl
      exact ih rfl

theorem App.ProducesStream.before {before after : List StreamEvent}
    (produces : A.ProducesStream (before ++ after)) : A.ProducesStream before := by
  obtain ⟨trace, state, pending, run, shows⟩ := produces
  obtain ⟨traceBefore, traceAfter, rfl, earlier⟩ := shows.before
  obtain ⟨_, _, run⟩ := run.prefix
  exact ⟨_, _, _, run, earlier⟩

/-- A response that `A` could give completes a history that `A` produces. -/
theorem App.CouldAnswer.produces {requestId : ReqId} {response : Response}
    (could : A.CouldAnswer trace requestId response) :
    A.Produces (httpEvents trace ++ [.resp requestId response]) := by
  obtain ⟨own, state, pending, isOwn, run⟩ := could
  refine ⟨_, _, _, run, ?_⟩
  have unseen : httpEvents own = [] := by
    refine List.filterMap_eq_nil_iff.2 fun item mem => ?_
    obtain ⟨_, _, _, rfl⟩ := isOwn item mem
    rfl
  rw [httpEvents_append, httpEvents_append, unseen, List.append_nil, httpEvents_http]

/-- The last part that clients saw. -/
theorem App.Shows.last_part {part : StreamEvent} (shows : A.Shows trace (stream ++ [part]))
    (isPart : ∀ event, part ≠ .whole event) :
    ∃ traceBefore traceAfter requestId response, trace = traceBefore ++ traceAfter ∧
      A.Shows traceBefore stream ∧ A.CouldAnswer traceBefore requestId response ∧
      NextPart stream requestId
        (response.onWire (methodIn (httpEvents traceBefore) requestId)) part := by
  generalize whole : stream ++ [part] = all at shows
  induction shows with
  | start => simp at whole
  | eventHappens event _ _ =>
    obtain ⟨-, same⟩ := List.append_inj' whole rfl
    exact absurd (List.singleton_inj.1 same) (isPart _)
  | unseenHappens item _ _ ih =>
    obtain ⟨traceBefore, traceAfter, requestId, response, rfl, rest⟩ := ih whole
    exact ⟨traceBefore, _, requestId, response, List.append_assoc .., rest⟩
  | partLeaves shows could next _ =>
    obtain ⟨rfl, same⟩ := List.append_inj' whole rfl
    cases List.singleton_inj.1 same
    exact ⟨_, [], _, _, by simp, shows, could, next⟩

/-! ## What a client has of one response -/

/-- What a client has of the content of a response is the beginning of a response that `A` could
give at some moment of the run. -/
theorem App.Shows.shown (shows : A.Shows trace stream) (requestId : ReqId) :
    shownOf stream requestId = [] ∨
    ∃ traceBefore traceAfter response, trace = traceBefore ++ traceAfter ∧
      A.CouldAnswer traceBefore requestId response ∧
      headOf stream requestId =
        some (response.onWire (methodIn (httpEvents traceBefore) requestId)).head ∧
      shownOf stream requestId <+: response.body := by
  have later {trace : List (TraceItem A)} {stream stream' : List StreamEvent} (item : TraceItem A)
      (sameHead : headOf stream' requestId = headOf stream requestId)
      (same : shownOf stream' requestId = shownOf stream requestId)
      (h : shownOf stream requestId = [] ∨
        ∃ traceBefore traceAfter response, trace = traceBefore ++ traceAfter ∧
          A.CouldAnswer traceBefore requestId response ∧
          headOf stream requestId =
            some (response.onWire (methodIn (httpEvents traceBefore) requestId)).head ∧
          shownOf stream requestId <+: response.body) :
      shownOf stream' requestId = [] ∨
        ∃ traceBefore traceAfter response, trace ++ [item] = traceBefore ++ traceAfter ∧
          A.CouldAnswer traceBefore requestId response ∧
          headOf stream' requestId =
            some (response.onWire (methodIn (httpEvents traceBefore) requestId)).head ∧
          shownOf stream' requestId <+: response.body := by
    rw [same, sameHead]
    rcases h with h | ⟨traceBefore, traceAfter, response, rfl, rest⟩
    · exact .inl h
    · exact .inr ⟨traceBefore, _, response, List.append_assoc .., rest⟩
  induction shows with
  | start => exact .inl rfl
  | eventHappens event _ ih =>
    exact later _ (by simp [headOf]) (by simp [shownOf]) ih
  | unseenHappens item _ _ ih => exact later _ rfl rfl ih
  | @partLeaves trace stream otherId response part _ could next ih =>
    by_cases same : otherId = requestId
    · subst same
      cases next with
      | head fresh =>
        rcases ih with h | ⟨_, _, _, _, _, hasHead, _⟩
        · exact .inl (by simpa [shownOf] using h)
        · rw [fresh] at hasHead; cases hasHead
      | data content _ hasHead begins =>
        refine .inr ⟨trace, [], response, by simp, could, ?_, ?_⟩
        · simp [headOf_append, hasHead]
        · rw [show shownOf (stream ++ [.data otherId content]) otherId =
            shownOf stream otherId ++ content by simp [shownOf]]
          refine begins.trans ?_
          unfold Response.onWire
          split
          · exact List.nil_prefix
          · exact List.prefix_rfl
    · have unchanged : headOf (stream ++ [part]) requestId = headOf stream requestId ∧
          shownOf (stream ++ [part]) requestId = shownOf stream requestId := by
        cases next <;> simp [headOf, shownOf, same]
      rw [unchanged.1, unchanged.2]
      exact ih

/-! ## What a handler has to know of its model

To send a part before its last action, a handler has to know that the rest of its procedure can be
done at once. -/

/-- In `state`, with `procedure` left to do for a request, `A` can give `response` at once: the
request takes its actions one after the other, and nothing else happens. -/
inductive App.Completes (A : App) :
    A.State → Procedure A.Action A.Result → Response → Prop
  | respond {state : A.State} {response : Response} : A.Completes state (.respond response) response
  | perform {stateBefore stateAfter : A.State} {action : A.Action} {result : A.Result}
      {next : A.Result → Procedure A.Action A.Result} {response : Response} :
      A.step stateBefore action result stateAfter →
      A.Completes stateAfter (next result) response →
      A.Completes stateBefore (.perform action next) response

/-- With `procedure` left to do, the client may have what is in `response`: whatever the state is,
the request can be answered at once with a response that begins with it. -/
def App.MayShow (A : App) (procedure : Procedure A.Action A.Result) (response : Response) : Prop :=
  ∀ state : A.State, ∃ whole : Response, A.Completes state procedure whole ∧
    whole.head = response.head ∧ response.body <+: whole.body

theorem App.mayShow_respond (response : Response) : A.MayShow (.respond response) response :=
  fun _ => ⟨response, .respond, rfl, List.prefix_rfl⟩

theorem App.Completes.couldAnswer {state : A.State} {procedure : Procedure A.Action A.Result}
    {response : Response} (completes : A.Completes state procedure response)
    {pending : A.Pending} {requestId : ReqId} (run : A.Run trace state pending)
    (left : pending requestId = some procedure) : A.CouldAnswer trace requestId response := by
  induction completes generalizing trace pending with
  | respond => exact ⟨[], _, _, by simp, by simpa using run.responseLeaves left⟩
  | @perform stateBefore stateAfter action result next response step _ ih =>
    obtain ⟨own, state, pending, isOwn, run⟩ :=
      ih (run.actionHappens left step) (by simp [App.Pending.set])
    refine ⟨.action requestId action result stateBefore :: own, state, pending, ?_, ?_⟩
    · rintro item (_ | ⟨_, mem⟩)
      · exact ⟨_, _, _, rfl⟩
      · exact isOwn item mem
    · simpa using run

theorem Response.onWire_head {response whole : Response} (method : Bytes)
    (head : whole.head = response.head) :
    (whole.onWire method).head = (response.onWire method).head := by
  cases response; cases whole
  cases head
  rfl

/-- A part of a response that begins another one is a part of that one. -/
theorem NextPart.of_begins {stream : List StreamEvent} {i : ReqId} {response whole : Response}
    {part : StreamEvent} (method : Bytes) (head : whole.head = response.head)
    (begins : response.body <+: whole.body)
    (next : NextPart stream i (response.onWire method) part) :
    NextPart stream i (whole.onWire method) part := by
  have sameHead := Response.onWire_head method head
  cases next with
  | head fresh => rw [← sameHead]; exact .head fresh
  | data content notEmpty hasHead beginsWith =>
    refine .data content notEmpty (by rw [sameHead]; exact hasHead) (beginsWith.trans ?_)
    unfold Response.onWire
    split
    · exact List.prefix_rfl
    · exact begins

/-! ## The moments of a run -/

/-- What the last item of a run did to what the requests have left to do. -/
theorem App.Run.last {item : TraceItem A} {state : A.State} {pending : A.Pending}
    (run : A.Run (trace ++ [item]) state pending) :
    ∃ (stateBefore : A.State) (pendingBefore : A.Pending), A.Run trace stateBefore pendingBefore ∧
      match (generalizing := false) item with
      | .action requestId action result stateThen =>
        stateThen = stateBefore ∧ A.step stateBefore action result state ∧
          ∃ next, pendingBefore requestId = some (.perform action next) ∧
            pending = pendingBefore.set requestId (some (next result))
      | .http (.req requestId request) =>
        pending = pendingBefore.set requestId (some (A.procedure request))
      | .http (.resp requestId response) =>
        (pendingBefore requestId = some (.respond response) ∧
          pending = pendingBefore.set requestId none) ∨
        (∃ why, .bad requestId why ∈ httpEvents trace) ∧ pending = pendingBefore
      | .http _ | .environment .. => pending = pendingBefore := by
  generalize whole : trace ++ [item] = all at run
  cases run with
  | start => simp at whole
  | requestArrives _ _ run | refusedArrives _ _ run =>
    obtain ⟨rfl, same⟩ := List.append_inj' whole rfl
    cases same
    exact ⟨_, _, run, rfl⟩
  | actionHappens run left step =>
    obtain ⟨rfl, same⟩ := List.append_inj' whole rfl
    cases same
    exact ⟨_, _, run, rfl, step, _, left, rfl⟩
  | responseLeaves run left =>
    obtain ⟨rfl, same⟩ := List.append_inj' whole rfl
    cases same
    exact ⟨_, _, run, .inl ⟨left, rfl⟩⟩
  | refusalLeaves run bad =>
    obtain ⟨rfl, same⟩ := List.append_inj' whole rfl
    cases same
    exact ⟨_, _, run, .inr ⟨⟨_, bad⟩, rfl⟩⟩
  | environmentActs run _ =>
    obtain ⟨rfl, same⟩ := List.append_inj' whole rfl
    cases same
    exact ⟨_, _, run, rfl⟩

/-- For each moment of what clients have seen, there is a moment of the run: `moment before` is what
`A` had done when clients had seen `before`. -/
theorem App.Shows.moments (shows : A.Shows trace stream) :
    ∃ moment : List StreamEvent → List (TraceItem A),
      (∀ before, before <+: stream → A.Shows (moment before) before) ∧
      (∀ before between, before ++ between <+: stream →
        moment before <+: moment (before ++ between)) ∧
      moment stream <+: trace := by
  -- the moments of a longer stream
  have longer {trace : List (TraceItem A)} (now : List (TraceItem A)) {stream : List StreamEvent}
      (event : StreamEvent) (goesOn : trace <+: now) (shows : A.Shows now (stream ++ [event])) :
      (∃ moment : List StreamEvent → List (TraceItem A),
        (∀ before, before <+: stream → A.Shows (moment before) before) ∧
        (∀ before between, before ++ between <+: stream →
          moment before <+: moment (before ++ between)) ∧
        moment stream <+: trace) →
      ∃ moment : List StreamEvent → List (TraceItem A),
        (∀ before, before <+: stream ++ [event] → A.Shows (moment before) before) ∧
        (∀ before between, before ++ between <+: stream ++ [event] →
          moment before <+: moment (before ++ between)) ∧
        moment (stream ++ [event]) <+: now := by
    classical
    rintro ⟨moment, atMoment, grows, last⟩
    refine ⟨fun before => if before = stream ++ [event] then now else moment before, ?_, ?_, ?_⟩
    · intro before isBefore
      rcases List.prefix_concat_iff.1 isBefore with rfl | isBefore
      · simpa using shows
      · have different : before ≠ stream ++ [event] := by
          rintro rfl
          have := isBefore.length_le
          simp only [List.length_append, List.length_singleton] at this
          omega
        simpa [different] using atMoment before isBefore
    · intro before between isBefore
      rcases List.prefix_concat_iff.1 isBefore with whole | isBefore
      · simp only [whole, ↓reduceIte]
        split
        · exact List.prefix_rfl
        · rename_i different
          have isBefore : before <+: stream := by
            rcases List.prefix_concat_iff.1 (⟨between, whole⟩ : before <+: stream ++ [event])
              with h | h
            · exact absurd h different
            · exact h
          obtain ⟨rest, rfl⟩ := isBefore
          exact ((grows before rest List.prefix_rfl).trans last).trans goesOn
      · have different : before ++ between ≠ stream ++ [event] := by
          intro h
          have := isBefore.length_le
          simp only [h, List.length_append, List.length_singleton] at this
          omega
        have different' : before ≠ stream ++ [event] := by
          rintro rfl
          have := isBefore.length_le
          simp only [List.length_append, List.length_singleton] at this
          omega
        simpa [different, different'] using grows before between isBefore
    · simp
  induction shows with
  | start =>
    refine ⟨fun _ => [], ?_, fun _ _ _ => List.prefix_rfl, List.prefix_rfl⟩
    intro before isBefore
    rw [List.prefix_nil.1 isBefore]
    exact .start
  | eventHappens event shows ih =>
    exact longer _ _ (List.prefix_append _ _) (.eventHappens event shows) ih
  | unseenHappens item _ _ ih =>
    obtain ⟨moment, atMoment, grows, last⟩ := ih
    exact ⟨moment, atMoment, grows, last.trans (List.prefix_append _ _)⟩
  | partLeaves shows could next ih =>
    exact longer _ _ List.prefix_rfl (.partLeaves shows could next) ih

end Wandler
