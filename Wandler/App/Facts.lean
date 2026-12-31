/-
What every model gives, whatever the application.

* `App.Run.response_explained`: a response is computed by the procedure of its request, from the
  results of the request's own actions. Nothing else can reach it.
* `App.Run.action_allowed`: an action has every property that the procedures give to all of theirs,
  for the request that arrived.
* `App.Run.pending_follows`, `App.Run.no_action_after_response`: a request acts after it arrives and
  before its response leaves.
* `App.Run.stable`: what no action and no change without a request undoes stays true.
-/
module

public import Wandler.App.Model
public import Wandler.Http.Progress

@[expose] public section

namespace Wandler

/-! ## Procedures -/

section procedure
variable {Action Result : Type} {possible possible' : Action → Result → Prop}
  {procedure rest : Procedure Action Result}

theorem Procedure.Follows.mono (h : ∀ a x, possible a x → possible' a x)
    (f : procedure.Follows possible rest) : procedure.Follows possible' rest := by
  induction f with
  | start => exact .start
  | perform _ hx ih => exact .perform ih (h _ _ hx)

theorem Procedure.Follows.allActions {allowed : Action → Prop} (ok : procedure.AllActions allowed)
    (f : procedure.Follows possible rest) : rest.AllActions allowed := by
  induction f with
  | start => exact ok
  | perform _ _ ih => exact ih.2 _

/-- The first action of a procedure that got anywhere. -/
theorem Procedure.Follows.head {action : Action} {next : Result → Procedure Action Result}
    (f : (Procedure.perform action next).Follows possible rest) :
    rest = .perform action next ∨
      ∃ result, possible action result ∧ (next result).Follows possible rest := by
  induction f with
  | start => exact .inl rfl
  | perform _ hx ih =>
    rcases ih with h | ⟨result, hr, h⟩
    · cases h; exact .inr ⟨_, hx, .start⟩
    · exact .inr ⟨result, hr, .perform h hx⟩

theorem Procedure.Follows.of_respond {response : Response}
    (f : (Procedure.respond response).Follows possible rest) : rest = .respond response := by
  induction f with
  | start => rfl
  | perform _ _ ih => cases ih

theorem Procedure.AllActions.mono {allowed allowed' : Action → Prop}
    (h : ∀ a, allowed a → allowed' a) {procedure : Procedure Action Result}
    (ok : procedure.AllActions allowed) : procedure.AllActions allowed' := by
  induction procedure with
  | respond _ => trivial
  | perform _ _ ih => exact ⟨h _ ok.1, fun x => ih x (ok.2 x)⟩

theorem Procedure.tag_allActions (request : Request) (procedure : Procedure Action Result) :
    (procedure.tag request).AllActions (·.1 = request) := by
  induction procedure with
  | respond _ => trivial
  | perform _ _ ih => exact ⟨rfl, ih⟩

end procedure

/-! ## Traces -/

variable {A : App}

theorem httpEvents_append (trace trace' : List (TraceItem A)) :
    httpEvents (trace ++ trace') = httpEvents trace ++ httpEvents trace' := List.filterMap_append

theorem httpEvents_http (event : Event) : httpEvents (A := A) [.http event] = [event] := rfl

theorem httpEvents_action (requestId : ReqId) (action : A.Action) (result : A.Result)
    (stateBefore : A.State) : httpEvents [.action requestId action result stateBefore] = [] := rfl

theorem httpEvents_environment (stateBefore stateAfter : A.State) :
    httpEvents (A := A) [.environment stateBefore stateAfter] = [] := rfl

theorem mem_httpEvents {trace : List (TraceItem A)} {event : Event} :
    event ∈ httpEvents trace ↔ .http event ∈ trace := by
  simp only [httpEvents, List.mem_filterMap]
  constructor
  · rintro ⟨item, h, he⟩
    cases item <;> cases he
    exact h
  · exact fun h => ⟨_, h, rfl⟩

/-- Where in the trace an HTTP event of its history is. -/
theorem httpEvents_split {trace : List (TraceItem A)} {before after : List Event} {event : Event}
    (h : httpEvents trace = before ++ event :: after) :
    ∃ traceBefore traceAfter, trace = traceBefore ++ .http event :: traceAfter ∧
      httpEvents traceBefore = before ∧ httpEvents traceAfter = after := by
  obtain ⟨first, rest, rfl, h1, h2⟩ := List.filterMap_eq_append_iff.1 h
  obtain ⟨skipped, item, last, rfl, h3, h4, h5⟩ := List.filterMap_eq_cons_iff.1 h2
  cases item <;> cases h4
  refine ⟨first ++ skipped, last, by simp, ?_, h5⟩
  rw [httpEvents_append, show httpEvents skipped = [] from List.filterMap_eq_nil_iff.2 h3,
    List.append_nil]
  exact h1

theorem Performed.append {trace : List (TraceItem A)} {requestId : ReqId} {action : A.Action}
    {result : A.Result} (trace' : List (TraceItem A))
    (h : Performed trace requestId action result) :
    Performed (trace ++ trace') requestId action result :=
  let ⟨s, h⟩ := h; ⟨s, List.mem_append_left _ h⟩

/-- The state after an item, given the state before it. -/
def TraceItem.Moves (item : TraceItem A) (stateBefore stateAfter : A.State) : Prop :=
  match item with
  | .http _ => stateAfter = stateBefore
  | .action _ performed result state =>
    state = stateBefore ∧ A.step state performed result stateAfter
  | .environment state state' =>
    state = stateBefore ∧ state' = stateAfter ∧ A.environment state state'

/-- The last step of a run. -/
theorem App.Run.snoc {trace : List (TraceItem A)} {item : TraceItem A} {state : A.State}
    {pending : A.Pending} (run : A.Run (trace ++ [item]) state pending) :
    ∃ stateBefore pendingBefore, A.Run trace stateBefore pendingBefore ∧
      item.Moves stateBefore state := by
  generalize hU : trace ++ [item] = U at run
  cases run with
  | start => simp at hU
  | actionHappens run _ hs =>
    obtain ⟨rfl, hl⟩ := List.append_inj' hU rfl
    cases hl
    exact ⟨_, _, run, rfl, hs⟩
  | environmentActs run he =>
    obtain ⟨rfl, hl⟩ := List.append_inj' hU rfl
    cases hl
    exact ⟨_, _, run, rfl, rfl, he⟩
  | requestArrives _ _ run | responseLeaves run _
  | malformedArrives _ run | malformedRefused run _ =>
    obtain ⟨rfl, hl⟩ := List.append_inj' hU rfl
    cases hl
    exact ⟨_, _, run, rfl⟩

/-- A run can be cut anywhere. -/
theorem App.Run.prefix {trace trace' : List (TraceItem A)} {state : A.State} {pending : A.Pending}
    (run : A.Run (trace ++ trace') state pending) :
    ∃ stateBefore pendingBefore, A.Run trace stateBefore pendingBefore := by
  induction trace' using snocInduction generalizing state pending with
  | nil => rw [List.append_nil] at run; exact ⟨_, _, run⟩
  | snoc _ _ ih =>
    rw [← List.append_assoc] at run
    obtain ⟨_, _, run, -⟩ := run.snoc
    exact ih run

/-- What no action and no change without a request undoes stays true. A model that allows no such
change need not say so. -/
theorem App.Run.stable (Q : A.State → Prop)
    (keep : ∀ s a x s', A.step s a x s' → Q s → Q s') {trace trace' : List (TraceItem A)}
    (here : ∀ s p, A.Run trace s p → Q s) {state : A.State} {pending : A.Pending}
    (run : A.Run (trace ++ trace') state pending)
    (keepEnvironment : ∀ s s', A.environment s s' → Q s → Q s' := by
      exact fun _ _ change => change.elim) : Q state := by
  induction trace' using snocInduction generalizing state pending with
  | nil => rw [List.append_nil] at run; exact here _ _ run
  | snoc _ _ ih =>
    rw [← List.append_assoc] at run
    obtain ⟨_, _, runBefore, hs⟩ := run.snoc
    have held := ih runBefore
    cases ‹TraceItem A› with
    | http _ => cases hs; exact held
    | action _ _ _ _ => obtain ⟨rfl, hs⟩ := hs; exact keep _ _ _ _ hs held
    | environment _ _ => obtain ⟨rfl, rfl, hs⟩ := hs; exact keepEnvironment _ _ hs held

/-! ## Where responses and actions come from -/

/-- What is left to do for a request is left of the procedure of a request that arrived, after
actions of its own. -/
theorem App.Run.pending_follows {trace : List (TraceItem A)} {state : A.State} {pending : A.Pending}
    (run : A.Run trace state pending) {requestId : ReqId} {rest : Procedure A.Action A.Result}
    (h : pending requestId = some rest) :
    ∃ request, .req requestId request ∈ httpEvents trace ∧
      (A.procedure request).Follows (Performed trace requestId) rest := by
  have grow : ∀ {trace : List (TraceItem A)} {rest} (item),
      (∃ request, .req requestId request ∈ httpEvents trace ∧
        (A.procedure request).Follows (Performed trace requestId) rest) →
      ∃ request, .req requestId request ∈ httpEvents (trace ++ [item]) ∧
        (A.procedure request).Follows (Performed (trace ++ [item]) requestId) rest :=
    fun item ⟨request, h1, h2⟩ => ⟨request, by
      rw [httpEvents_append]; exact List.mem_append_left _ h1, h2.mono fun _ _ => .append _⟩
  induction run generalizing rest with
  | start => cases h
  | requestArrives i r _ ih =>
    unfold App.Pending.set at h
    split at h
    · next hi => cases h; subst hi; exact ⟨r, by simp [httpEvents_append, httpEvents_http], .start⟩
    · exact grow _ (ih h)
  | actionHappens _ hp _ ih =>
    unfold App.Pending.set at h
    split at h
    · next hi =>
      cases h; subst hi
      obtain ⟨r, h1, h2⟩ := grow _ (ih hp)
      exact ⟨r, h1, h2.perform ⟨_, List.mem_append_right _ (List.mem_singleton.2 rfl)⟩⟩
    · exact grow _ (ih h)
  | responseLeaves _ _ ih =>
    unfold App.Pending.set at h
    split at h
    · cases h
    · exact grow _ (ih h)
  | malformedArrives _ _ ih => exact grow _ (ih h)
  | malformedRefused _ _ ih => exact grow _ (ih h)
  | environmentActs _ _ ih => exact grow _ (ih h)

/-- A response is the framework's 400 to bytes that are not a request, or what the procedure of its
request computes from the results of the request's own actions. -/
theorem App.Run.response_explained {trace : List (TraceItem A)} {state : A.State}
    {pending : A.Pending} (run : A.Run trace state pending)
    (requestId : ReqId) (response : Response)
    (sent : .resp requestId response ∈ httpEvents trace) :
    (.bad requestId ∈ httpEvents trace ∧ response = .badRequest) ∨
    ∃ request : Request,
      .req requestId request ∈ httpEvents trace ∧
      (A.procedure request).Reaches (Performed trace requestId) response := by
  obtain ⟨before, after, rfl⟩ := List.append_of_mem (mem_httpEvents.1 sent)
  rw [List.append_cons] at run
  have inBefore : ∀ e, e ∈ httpEvents before →
      e ∈ httpEvents (before ++ .http (.resp requestId response) :: after) := fun e h => by
    rw [httpEvents_append]; exact List.mem_append_left _ h
  obtain ⟨_, _, run⟩ := run.prefix
  generalize hU : before ++ [TraceItem.http (.resp requestId response)] = U at run
  cases run with
  | start => simp at hU
  | responseLeaves run hp =>
    obtain ⟨rfl, hl⟩ := List.append_inj' hU rfl
    cases hl
    obtain ⟨r, h1, h2⟩ := run.pending_follows hp
    exact .inr ⟨r, inBefore _ h1, h2.mono fun _ _ => .append _⟩
  | malformedRefused _ hb =>
    obtain ⟨rfl, hl⟩ := List.append_inj' hU rfl
    cases hl
    exact .inl ⟨inBefore _ hb, rfl⟩
  | _ => cases (List.append_inj' hU rfl).2

/-- Where an action happened: its request had arrived, and `step` allowed it in the state before. -/
theorem App.Run.at_action {before after : List (TraceItem A)}
    {state : A.State} {pending : A.Pending}
    {requestId : ReqId} {action : A.Action} {result : A.Result} {stateBefore : A.State}
    (run : A.Run (before ++ .action requestId action result stateBefore :: after) state pending) :
    ∃ pendingBefore stateAfter next, A.Run before stateBefore pendingBefore ∧
      pendingBefore requestId = some (.perform action next) ∧
      A.step stateBefore action result stateAfter := by
  rw [List.append_cons] at run
  obtain ⟨_, _, run⟩ := run.prefix
  generalize hU : before ++ [TraceItem.action requestId action result stateBefore] = U at run
  cases run with
  | start => simp at hU
  | actionHappens run hp hs =>
    obtain ⟨rfl, hl⟩ := List.append_inj' hU rfl
    cases hl
    exact ⟨_, _, _, run, hp, hs⟩
  | _ => cases (List.append_inj' hU rfl).2

/-- An action belongs to a request that arrived, and has every property that the request's procedure
gives to all its actions. -/
theorem App.Run.action_allowed {allowed : Request → A.Action → Prop}
    (ok : ∀ request : Request, (A.procedure request).AllActions (allowed request))
    {trace : List (TraceItem A)} {state : A.State} {pending : A.Pending}
    (run : A.Run trace state pending)
    {requestId : ReqId} {action : A.Action} {result : A.Result} {stateBefore : A.State}
    (performed : .action requestId action result stateBefore ∈ trace) :
    ∃ request : Request, .req requestId request ∈ httpEvents trace ∧ allowed request action := by
  obtain ⟨before, after, rfl⟩ := List.append_of_mem performed
  obtain ⟨_, _, _, run, hp, -⟩ := run.at_action
  obtain ⟨r, h1, h2⟩ := run.pending_follows hp
  exact ⟨r, by rw [httpEvents_append]; exact List.mem_append_left _ h1, (h2.allActions (ok r)).1⟩

/-- When every request takes one action, its response is computed from the result of that action. -/
theorem App.Run.single_action_response {actionOf : Request → A.Action}
    {responseOf : Request → A.Result → Response} (single : A.SingleAction actionOf responseOf)
    {trace : List (TraceItem A)} {state : A.State} {pending : A.Pending}
    (run : A.Run trace state pending) (requestId : ReqId) (response : Response)
    (sent : .resp requestId response ∈ httpEvents trace) :
    (.bad requestId ∈ httpEvents trace ∧ response = .badRequest) ∨
    ∃ (request : Request) (result : A.Result),
      .req requestId request ∈ httpEvents trace ∧
      Performed trace requestId (actionOf request) result ∧
      response = responseOf request result := by
  rcases run.response_explained requestId response sent with h | ⟨request, h1, h2⟩
  · exact .inl h
  · unfold Procedure.Reaches at h2
    rw [single request] at h2
    rcases h2.head with h | ⟨result, hr, h⟩
    · cases h
    · cases h.of_respond
      exact .inr ⟨request, result, h1, hr, rfl⟩

/-- With `App.withRequest`, the request that an action carries is the one that arrived. -/
theorem App.withRequest_request {State Action Result : Type} {initial : State}
    {step : State → Request → Action → Result → State → Prop}
    {procedure : Request → Procedure Action Result} {environment : State → State → Prop}
    {trace : List (TraceItem (App.withRequest initial step procedure environment))}
    {state : State} {pending : (App.withRequest initial step procedure environment).Pending}
    (run : (App.withRequest initial step procedure environment).Run trace state pending)
    {requestId : ReqId} {request : Request} {action : Action} {result : Result}
    {stateBefore : State}
    (performed : .action requestId (request, action) result stateBefore ∈ trace) :
    .req requestId request ∈ httpEvents trace := by
  obtain ⟨_, h, rfl⟩ := run.action_allowed
    (allowed := fun (request : Request) (tagged : Request × Action) => tagged.1 = request)
    (fun request => (procedure request).tag_allActions request) performed
  exact h

/-! ## A request acts between its arrival and its response -/

theorem asked_append (c : Conn) (H H' : List Event) :
    asked c (H ++ H') = asked c H + asked c H' := List.countP_append

/-- A request that arrived is below the count. -/
theorem seq_lt_asked {H : List Event} (wf : Wf H) {i : ReqId}
    (h : (∃ r, .req i r ∈ H) ∨ .bad i ∈ H) : i.seq < asked i.conn H := by
  induction H using snocInduction with
  | nil => simp at h
  | snoc H e ih =>
    obtain ⟨wf, ha⟩ := (wf_snoc _ _).1 wf
    rw [asked_append]
    by_cases hold : (∃ r, .req i r ∈ H) ∨ .bad i ∈ H
    · have := ih wf hold; omega
    · have he : (∃ r, e = .req i r) ∨ e = .bad i := by
        simp only [List.mem_append, List.mem_singleton] at h
        rcases h with ⟨r, h | h⟩ | h | h
        · exact absurd (.inl ⟨r, h⟩) hold
        · exact .inl ⟨r, h.symm⟩
        · exact absurd (.inr h) hold
        · exact .inr h.symm
      have h1 : i.seq = asked i.conn H ∧ asked i.conn [e] = 1 := by
        rcases he with ⟨r, rfl⟩ | rfl <;> exact ⟨ha.1, by simp [asked]⟩
      omega

/-- A request arrives at most once. -/
theorem req_fresh {H : List Event} {i : ReqId} {r : Request} (wf : Wf (H ++ [.req i r])) :
    (∀ r', .req i r' ∉ H) ∧ .bad i ∉ H := by
  obtain ⟨wf, ha⟩ := (wf_snoc _ _).1 wf
  have hs : i.seq = asked i.conn H := ha.1
  exact ⟨fun r' h => by have := seq_lt_asked wf (.inl ⟨r', h⟩); omega,
    fun h => by have := seq_lt_asked wf (.inr h); omega⟩

/-- A request id belongs to one request. -/
theorem req_unique {H : List Event} (wf : Wf H) {i : ReqId} {r r' : Request}
    (h : .req i r ∈ H) (h' : .req i r' ∈ H) : r = r' := by
  induction H using snocInduction with
  | nil => simp at h
  | snoc H e ih =>
    simp only [List.mem_append, List.mem_singleton] at h h'
    rcases h with h | rfl <;> rcases h' with h' | h'
    · exact ih ((wf_snoc _ _).1 wf).1 h h'
    · subst h'; exact absurd h ((req_fresh wf).1 r)
    · exact absurd h' ((req_fresh wf).1 r')
    · cases h'; rfl

theorem not_bad_of_req {H : List Event} (wf : Wf H) {i : ReqId} {r : Request} (h : .req i r ∈ H) :
    .bad i ∉ H := by
  induction H using snocInduction with
  | nil => simp at h
  | snoc H e ih =>
    have wf' := ((wf_snoc _ _).1 wf).1
    have ha := ((wf_snoc _ _).1 wf).2
    simp only [List.mem_append, List.mem_singleton] at h ⊢
    rintro (hb | rfl)
    · rcases h with h | rfl
      · exact ih wf' h hb
      · exact (req_fresh wf).2 hb
    · rcases h with h | h
      · have := seq_lt_asked wf' (.inl ⟨r, h⟩)
        have hs : i.seq = asked i.conn H := ha.1
        omega
      · cases h

theorem answered_le_asked {H : List Event} (wf : Wf H) (c : Conn) : answered c H ≤ asked c H := by
  induction H using snocInduction with
  | nil => simp [answered]
  | snoc H e ih =>
    obtain ⟨wf, ha⟩ := (wf_snoc _ _).1 wf
    have ih := ih wf
    rw [answered_append, asked_append]
    cases e with
    | req i r => simp only [answered, asked, List.countP_singleton] at ih ⊢; simp; omega
    | bad i => simp only [answered, asked, List.countP_singleton] at ih ⊢; simp; omega
    | junk i => exact absurd ha (by simp [Allowed])
    | resp i v =>
      by_cases hc : i.conn = c
      · subst hc
        have h1 : i.seq = answered i.conn H := ha.1
        have h2 : i.seq < asked i.conn H := ha.2
        have h3 : answered i.conn [.resp i v] = 1 := by simp [answered]
        omega
      · have h3 : answered c [.resp i v] = 0 := by simp [answered, hc]
        omega

/-- Nothing is left to do for a request that has its response. -/
theorem App.Run.answered_done {trace : List (TraceItem A)} {state : A.State} {pending : A.Pending}
    (run : A.Run trace state pending) (wf : Wf (httpEvents trace)) {requestId : ReqId}
    {response : Response} (sent : .resp requestId response ∈ httpEvents trace) :
    pending requestId = none := by
  induction run with
  | start => cases sent
  | requestArrives i r run ih =>
    rw [httpEvents_append, httpEvents_http] at wf sent
    have wf' := ((wf_snoc _ _).1 wf).1
    have sent' := (List.mem_append.1 sent).resolve_right (by simp)
    unfold App.Pending.set
    split
    · next hi =>
      subst hi
      have h1 := (answered_iff wf' requestId).2 ⟨_, sent'⟩
      have h2 := answered_le_asked wf' requestId.conn
      have h3 : requestId.seq = asked requestId.conn _ := ((wf_snoc _ _).1 wf).2.1
      omega
    · exact ih wf' sent'
  | actionHappens run hp _ ih =>
    rw [httpEvents_append, httpEvents_action, List.append_nil] at wf sent
    have := ih wf sent
    unfold App.Pending.set
    split
    · next hi => subst hi; rw [hp] at this; cases this
    · exact this
  | responseLeaves run _ ih =>
    rw [httpEvents_append, httpEvents_http] at wf sent
    unfold App.Pending.set
    split
    · rfl
    · next hi =>
      exact ih ((wf_snoc _ _).1 wf).1 ((List.mem_append.1 sent).resolve_right (by simp [hi]))
  | malformedArrives _ run ih =>
    rw [httpEvents_append, httpEvents_http] at wf sent
    exact ih ((wf_snoc _ _).1 wf).1 ((List.mem_append.1 sent).resolve_right (by simp))
  | @malformedRefused _ _ pending i run hb ih =>
    rw [httpEvents_append, httpEvents_http] at wf sent
    have wf' := ((wf_snoc _ _).1 wf).1
    rcases List.mem_append.1 sent with sent | sent
    · exact ih wf' sent
    · cases List.mem_singleton.1 sent
      cases hp : pending requestId with
      | none => rfl
      | some rest =>
        obtain ⟨r, h, -⟩ := run.pending_follows hp
        exact absurd hb (not_bad_of_req wf' h)
  | environmentActs _ _ ih =>
    rw [httpEvents_append, httpEvents_environment, List.append_nil] at wf sent
    exact ih wf sent

/-- A request does not act before it arrives. -/
theorem App.Run.no_action_before_request {before after : List (TraceItem A)} {state : A.State}
    {pending : A.Pending} {requestId : ReqId} {request : Request}
    (run : A.Run (before ++ .http (.req requestId request) :: after) state pending)
    (wf : Wf (httpEvents (before ++ .http (.req requestId request) :: after)))
    (action : A.Action) (result : A.Result) (stateBefore : A.State) :
    .action requestId action result stateBefore ∉ before := by
  intro h
  obtain ⟨_, _, run⟩ := run.prefix
  obtain ⟨first, middle, rfl⟩ := List.append_of_mem h
  obtain ⟨_, _, _, run, hp, -⟩ := run.at_action
  obtain ⟨r, arrived, -⟩ := run.pending_follows hp
  rw [httpEvents_append, httpEvents_append] at wf
  rw [show httpEvents (TraceItem.http (.req requestId request) :: after) =
    .req requestId request :: httpEvents after from rfl, List.append_cons] at wf
  exact (req_fresh ((wf_append _ _).1 wf).1).1 r (List.mem_append_left _ arrived)

/-- A request does not act after its response has left. With `App.Run.at_action`, its actions are
between its arrival and its response. -/
theorem App.Run.no_action_after_response {before after : List (TraceItem A)} {state : A.State}
    {pending : A.Pending} {requestId : ReqId} {response : Response}
    (run : A.Run (before ++ .http (.resp requestId response) :: after) state pending)
    (wf : Wf (httpEvents (before ++ .http (.resp requestId response) :: after)))
    (action : A.Action) (result : A.Result) (stateBefore : A.State) :
    .action requestId action result stateBefore ∉ after := by
  intro h
  obtain ⟨middle, last, rfl⟩ := List.append_of_mem h
  rw [show before ++ .http (.resp requestId response) ::
      (middle ++ .action requestId action result stateBefore :: last) =
      (before ++ .http (.resp requestId response) :: middle) ++
        .action requestId action result stateBefore :: last by simp] at run wf
  obtain ⟨_, _, _, run, hp, -⟩ := run.at_action
  rw [httpEvents_append] at wf
  have := run.answered_done ((wf_append _ _).1 wf).1
    (mem_httpEvents.2 (List.mem_append_right _ (List.mem_cons_self)))
  rw [hp] at this; cases this

end Wandler
