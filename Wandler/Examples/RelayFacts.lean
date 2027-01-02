/-
Facts about the model of `Wandler/Examples/Relay.lean`: the words for what clients see and for what the network
carried to the other server, which the theorems of `Wandler/Examples/RelayGuarantees.lean` use, and their proofs
about every run of the model. Nothing here is about Go or the database.

`Good target trace state` is what holds at every moment (`App.Run.good`):

* every call to another server delivers an item that is there;
* an item that is noted as delivered was taken by the other server: its call has an answer with the status
  200;
* no two items have one name;
* every item was handed in by a request;
* an item that a request was told is delivered is noted as delivered.

The proof is by `App.Run.sound_trace` (`Wandler/App/JobsSound.lean`): `Ok` says what is to hold of each step
where it is taken, and `deliver_sound` follows a delivery step by step, with what it has learned before.

The last section reads these off a history that clients see, and off what the network carried:
`sends_handed_in`, `same_name_same_value` and `told_delivered_was_taken`.
-/
module

public import Wandler.App.JobsSound
public import Wandler.App.Moments
public import Wandler.Dial.App
public import Wandler.Examples.Relay
public import Wandler.Json.Automation

@[expose] public section

namespace Wandler.Relay

/-- The call that delivers `item` to the server at `target`. -/
def delivery (target : Bytes) (item : Item) : Call := httpCall target (question item)

/-- The other server has taken an item: what came back for the call is a response with the status 200. -/
def Took (answer : Bytes) : Prop :=
  ∃ response : Response, readAnswer (ascii "POST") answer = some response ∧ response.status = 200

/-- What holds at every moment of a run, of what has happened, the state and the calls. -/
structure Good (target : Bytes) (trace : List (TraceItem (app target))) (state : WithCalls State) :
    Prop where
  /-- Every call delivers an item that is there. -/
  calls : ∀ called ∈ state.calls, ∃ item ∈ state.value.items, called.call = delivery target item
  /-- An item that is noted as delivered was taken by the other server. -/
  delivered : ∀ name ∈ state.value.delivered, ∃ (value answer : Bytes),
    (⟨delivery target ⟨name, value⟩, .answered answer⟩ : Called) ∈ state.calls ∧ Took answer
  /-- No two items have one name. -/
  names : state.value.items.Pairwise fun item other => item.name ≠ other.name
  /-- Every item was handed in by a request. -/
  handed : ∀ item ∈ state.value.items,
    ∃ requestId : ReqId, Performed trace requestId (.own (.put item)) (.own .accepted)
  /-- An item that a request was told is delivered is noted as delivered. -/
  told : ∀ (requestId : ReqId) (name : Bytes),
    Performed trace requestId (.own (.get name)) (.own .delivered) → name ∈ state.value.delivered

/-- What is to hold of a step where it is taken: a call delivers an item that is there, an item is noted as
delivered when the other server has taken it, and only a request hands in an item. -/
def Ok (target : Bytes) (byJob : Bool) (state : WithCalls State) :
    CallAction Action → CallResult Result → WithCalls State → Prop
  | .start call, _, _ => ∃ item ∈ state.value.items, call = delivery target item
  | .own (.mark name), _, _ => ∃ (value answer : Bytes),
    (⟨delivery target ⟨name, value⟩, .answered answer⟩ : Called) ∈ state.calls ∧ Took answer
  | .own (.put _), _, _ => byJob = false
  | _, _, _ => True

/-- How the state and the calls only ever change: items stay, answers stay, and each call keeps its number. -/
structure Later (before after : WithCalls State) : Prop where
  items : ∀ item ∈ before.value.items, item ∈ after.value.items
  delivered : ∀ name ∈ before.value.delivered, name ∈ after.value.delivered
  answered : ∀ (call : Call) (answer : Bytes),
    (⟨call, .answered answer⟩ : Called) ∈ before.calls → ⟨call, .answered answer⟩ ∈ after.calls
  numbered : ∀ (number : Nat) (called : Called), before.calls[number]? = some called →
    ∃ status, after.calls[number]? = some ⟨called.call, status⟩

theorem Later.refl (state : WithCalls State) : Later state state :=
  ⟨fun _ mem => mem, fun _ mem => mem, fun _ _ mem => mem, fun _ called here => ⟨called.status, here⟩⟩

theorem Later.trans (first second third : WithCalls State) (one : Later first second)
    (two : Later second third) : Later first third where
  items item mem := two.items item (one.items item mem)
  delivered name mem := two.delivered name (one.delivered name mem)
  answered call answer mem := two.answered call answer (one.answered call answer mem)
  numbered number called here :=
    let ⟨status, there⟩ := one.numbered number called here
    two.numbered number ⟨called.call, status⟩ there

/-- A call that has its answer is not the one that ends now. -/
theorem answered_mem_set {calls : List Called} {call waiting : Call} {answer : Bytes} {number : Nat}
    {new : Called} (mem : (⟨call, .answered answer⟩ : Called) ∈ calls)
    (isWaiting : calls[number]? = some ⟨waiting, .waiting⟩) :
    (⟨call, .answered answer⟩ : Called) ∈ calls.set number new := by
  obtain ⟨other, here⟩ := List.getElem?_of_mem mem
  refine List.mem_of_getElem? (i := other) ?_
  rw [List.getElem?_set_ne fun same => ?_]
  · exact here
  · subst same
    rw [here] at isWaiting
    cases isWaiting

/-- Every step moves to a later state. -/
theorem later_of_step {before after : WithCalls State} {action : CallAction Action}
    {result : CallResult Result} (acts : CallStep Step before action result after) :
    Later before after := by
  cases acts with
  | own allowed =>
    refine ⟨fun item mem => ?_, fun name mem => ?_, fun _ _ mem => mem,
      fun _ called here => ⟨called.status, here⟩⟩
    · cases allowed <;> first | exact mem | exact List.mem_cons_of_mem _ mem
    · cases allowed <;> first | exact mem | exact List.mem_cons_of_mem _ mem
  | started =>
    exact ⟨fun _ mem => mem, fun _ mem => mem, fun _ _ mem => List.mem_append_left _ mem,
      fun number called here =>
        ⟨called.status, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 here).1]; exact here⟩⟩
  | noConnection => exact Later.refl _
  | @answered _ calls ended _ _ waiting | @noAnswer _ calls ended _ waiting =>
    refine ⟨fun _ mem => mem, fun _ mem => mem, fun _ _ mem => answered_mem_set mem waiting,
      fun number called here => ?_⟩
    by_cases same : ended = number
    · subst same
      rw [waiting] at here
      cases here
      exact ⟨_, List.getElem?_set_self (List.getElem?_eq_some_iff.1 waiting).1⟩
    · exact ⟨called.status, by rw [List.getElem?_set_ne same]; exact here⟩

/-- A step that is `Ok` keeps the first three parts of `Good`, and an item that is there after it was there
before, or the step is the action that hands it in. -/
theorem Good.step {target : Bytes} {trace : List (TraceItem (app target))} {byJob : Bool}
    {before after : WithCalls State} {action : CallAction Action} {result : CallResult Result}
    (good : Good target trace before) (acts : CallStep Step before action result after)
    (isOk : Ok target byJob before action result after) :
    (∀ called ∈ after.calls, ∃ item ∈ after.value.items, called.call = delivery target item) ∧
    (∀ name ∈ after.value.delivered, ∃ (value answer : Bytes),
      (⟨delivery target ⟨name, value⟩, .answered answer⟩ : Called) ∈ after.calls ∧ Took answer) ∧
    (after.value.items.Pairwise fun item other => item.name ≠ other.name) ∧
    ∀ item ∈ after.value.items, item ∈ before.value.items ∨
      (action = .own (.put item) ∧ result = .own .accepted ∧ byJob = false) := by
  cases acts with
  | own allowed =>
    cases allowed with
    | @put item isNew =>
      refine ⟨fun called made => ?_, good.delivered, ?_, fun other mem => ?_⟩
      · obtain ⟨there, mem, isIt⟩ := good.calls called made
        exact ⟨there, List.mem_cons_of_mem _ mem, isIt⟩
      · exact List.pairwise_cons.2 ⟨fun other mem same => isNew other mem same.symm, good.names⟩
      · rcases List.mem_cons.1 mem with rfl | mem
        · exact .inr ⟨rfl, rfl, isOk⟩
        · exact .inl mem
    | @mark name =>
      refine ⟨good.calls, fun noted mem => ?_, good.names, fun _ mem => .inl mem⟩
      rcases List.mem_cons.1 mem with rfl | mem
      · exact isOk
      · exact good.delivered noted mem
    | putAgain _ | putOther _ _ _ | getPending _ _ | getDelivered _ _ | getMissing _ | pick _ | health
    | unavailable =>
      exact ⟨good.calls, good.delivered, good.names, fun _ mem => .inl mem⟩
  | started =>
    refine ⟨fun called made => ?_, fun name mem => ?_, good.names, fun _ mem => .inl mem⟩
    · rcases List.mem_append.1 made with made | made
      · exact good.calls called made
      · cases List.mem_singleton.1 made
        exact isOk
    · obtain ⟨value, answer, made, took⟩ := good.delivered name mem
      exact ⟨value, answer, List.mem_append_left _ made, took⟩
  | noConnection => exact ⟨good.calls, good.delivered, good.names, fun _ mem => .inl mem⟩
  | answered waiting | noAnswer waiting =>
    refine ⟨fun called made => ?_, fun name mem => ?_, good.names, fun _ mem => .inl mem⟩
    · rcases List.mem_or_eq_of_mem_set made with made | rfl
      · exact good.calls called made
      · exact good.calls ⟨_, .waiting⟩ (List.mem_of_getElem? waiting)
    · obtain ⟨value, answer, made, took⟩ := good.delivered name mem
      exact ⟨value, answer, answered_mem_set made waiting, took⟩

/-! ## The procedures take only steps that are `Ok` -/

/-- A request that takes one action, which is not to note a delivery. -/
theorem act_sound {target : Bytes} (action : Action) (notMark : ∀ name, action ≠ .mark name)
    (state : WithCalls State) : (act action).Sound Step Later (Ok target) false state := by
  intro now _ result stateAfter acts
  refine ⟨?_, ?_⟩
  · cases action <;> first | trivial | rfl | exact absurd rfl (notMark _)
  · cases result <;> trivial

theorem requests_sound (target : Bytes) (request : Request) (state : WithCalls State) :
    (routedProcedure routes request).Sound Step Later (Ok target) false state := by
  rcases routedProcedure_cases routes request with ⟨route, mem, values, -, isIt⟩ | ⟨response, -, isIt⟩
  · rw [isIt]
    simp only [routes, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · dsimp only
      split
      · split
        · exact act_sound _ (by intro _ h; cases h) _
        · trivial
      · trivial
    · exact act_sound _ (by intro _ h; cases h) _
    · exact act_sound _ (by intro _ h; cases h) _
  · rw [isIt]; trivial

/-- A delivery: it asks for an item that it has found, and notes the delivery when the answer to its own call
has the status 200. -/
theorem deliver_sound (target name : Bytes) (state : WithCalls State) :
    (deliver target name).Sound Step Later (Ok target) true state := by
  intro now _ result stateAfter acts
  refine ⟨trivial, ?_⟩
  cases acts with
  | own allowed =>
    cases allowed with
    | unavailable => trivial
    | @pick item found =>
      -- the delivery has found `item`: it asks the other server
      refine Procedure.sound_askHttp Later.refl Later.trans (fun _ _ _ _ _ acts _ => later_of_step acts)
        (fun before after number called isLater here => isLater.numbered number called here)
        target (question ⟨item.name, item.value⟩) _
        (fun then_ _ _ isLater _ => ⟨item, isLater.items item found, rfl⟩) (fun _ _ _ _ _ => trivial)
        (fun _ _ => trivial) fun then_ answer response isLater made read => ?_
      show (if response.status = 200 then Procedure.act (.mark item.name) fun _ => .done
        else .done).Sound Step Later (Ok target) true then_
      split
      · next is200 =>
        -- the answer is 200: it notes the delivery
        intro last isLast marked stateLast marks
        refine ⟨⟨item.value, answer, isLast.answered _ _ made, response, read, is200⟩, ?_⟩
        cases marked <;> trivial
      · trivial

/-! ## Every run -/

section runs
variable {target : Bytes} {trace : List (TraceItem (app target))}
  {state : WithCalls (WithJobs State Bytes (CallResult Result))} {pending : (app target).Pending}

/-- `Good` holds at every moment of every run. -/
theorem _root_.Wandler.App.Run.good (run : (app target).Run trace state pending) :
    Good target trace state.withoutJobs := by
  refine App.Run.sound_trace (inv := Good target) (ok := Ok target) Later.refl Later.trans
    (fun _ _ _ _ _ acts _ => later_of_step acts) ?_ ?_ ?_ ?_ ?_ (requests_sound target)
    (deliver_sound target) run
  · exact ⟨fun _ h => (nomatch h), fun _ h => (nomatch h), .nil, fun _ h => (nomatch h),
      fun _ _ ⟨_, h⟩ => (nomatch h)⟩
  · intro trace state event good
    refine ⟨good.calls, good.delivered, good.names, fun item mem => ?_, fun requestId name ⟨before, here⟩ => ?_⟩
    · obtain ⟨requestId, performed⟩ := good.handed item mem
      exact ⟨requestId, performed.append _⟩
    · rcases List.mem_append.1 here with here | here
      · exact good.told requestId name ⟨before, here⟩
      · cases List.mem_singleton.1 here
  · intro trace before requestId action result stateAfter good acts isOk
    obtain ⟨calls, delivered, names, items⟩ := good.step acts isOk
    refine ⟨calls, delivered, names, fun item mem => ?_, fun otherId name ⟨other, here⟩ => ?_⟩
    · rcases items item mem with was | ⟨rfl, rfl, -⟩
      · obtain ⟨other, performed⟩ := good.handed item was
        exact ⟨other, performed.append _⟩
      · exact ⟨requestId, before, List.mem_append_right _ (List.mem_singleton.2 rfl)⟩
    · rcases List.mem_append.1 here with here | here
      · exact (later_of_step acts).delivered name (good.told otherId name ⟨other, here⟩)
      · cases List.mem_singleton.1 here
        -- this `GET` was told so: the step found the name among the delivered ones
        cases acts with
        | own allowed =>
          generalize isAction : Action.get name = action at allowed
          generalize isResult : Result.delivered = result at allowed
          cases allowed with
          | getDelivered _ noted => cases isAction; exact noted
          | _ => first | cases isResult | cases isAction
  · intro trace stateBefore action result stateAfter before after good acts isOk
    obtain ⟨calls, delivered, names, items⟩ := good.step acts isOk
    refine ⟨calls, delivered, names, fun item mem => ?_, fun requestId name ⟨other, here⟩ => ?_⟩
    · rcases items item mem with was | ⟨-, -, isRequest⟩
      · obtain ⟨other, performed⟩ := good.handed item was
        exact ⟨other, performed.append _⟩
      · cases isRequest
    · rcases List.mem_append.1 here with here | here
      · exact (later_of_step acts).delivered name (good.told requestId name ⟨other, here⟩)
      · cases List.mem_singleton.1 here
  · intro trace state before after good
    refine ⟨good.calls, good.delivered, good.names, fun item mem => ?_, fun requestId name ⟨other, here⟩ => ?_⟩
    · obtain ⟨requestId, performed⟩ := good.handed item mem
      exact ⟨requestId, performed.append _⟩
    · rcases List.mem_append.1 here with here | here
      · exact good.told requestId name ⟨other, here⟩
      · cases List.mem_singleton.1 here

end runs

/-! ## Words for what clients see, and for what the network carried to the other server -/

/-- `PUT /items/NAME` with a body that has the value of the item: see `valueOf?`. -/
def IsPut (request : Request) (item : Item) : Prop :=
  request.method = ascii "PUT" ∧ request.pathSegments = some [ascii "items", item.name] ∧
    IsName item.name ∧ valueOf? request = some item.value

/-- `GET /items/NAME` -/
def IsGet (request : Request) (name : Bytes) : Prop :=
  request.method = ascii "GET" ∧ request.pathSegments = some [ascii "items", name] ∧ name ≠ []

/-- A client handed in the item: a `PUT` for it arrived. -/
def HandedIn (history : List Event) (item : Item) : Prop :=
  ∃ (requestId : ReqId) (request : Request), .req requestId request ∈ history ∧ IsPut request item

/-- The body of the response is a JSON text, by RFC 8259, and `json` is what it says. -/
def Says (response : Response) (json : Json) : Prop :=
  Json.IsText Json.maxDepth response.body json

/-- A client was told that the item `name` is delivered: the answer to its `GET` is 200 and says
`{"value":"delivered"}`. -/
def ToldDelivered (history : List Event) (name : Bytes) : Prop :=
  ∃ (getId : ReqId) (get : Request) (response : Response), .req getId get ∈ history ∧ IsGet get name ∧
    .resp getId response ∈ history ∧ response.status = 200 ∧
    Says response (valueJson (ascii "delivered"))

/-- On this connection, a node sent the item to the server at `target`, or the start of it, and nothing
else: what it sent is the start of the request `question item`, as HTTP/1.1 writes it. -/
def Sends (target : Bytes) (exchange : Exchange) (item : Item) : Prop :=
  exchange.address = target ∧ exchange.sent <+: (delivery target item).message

/-- On this connection, a node sent the whole item to the server at `target`, and the server took it: what
came back is a response with the status 200. -/
def Taken (target : Bytes) (exchange : Exchange) (item : Item) : Prop :=
  exchange.address = target ∧ exchange.sent = (delivery target item).message ∧ Took exchange.received

/-! ## What a request does -/

section requests
variable {request : Request} {name : Bytes}

theorem routes_unambiguous : Unambiguous routes := by
  simp only [Unambiguous, routes, List.pairwise_cons]
  simp [ascii]; decide

/-- What `act` is, with the response as a function of the result. -/
def respondOf : CallResult Result → Response
  | .own result => result.response
  | _ => { status := 200, body := [] }

theorem act_eq (action : Action) :
    act action = .perform (.own action) fun result => .respond (respondOf result) := by
  unfold act Procedure.act
  congr 1
  funext result
  cases result <;> rfl

theorem procedure_get (isGet : IsGet request name) : routedProcedure routes request = act (.get name) := by
  obtain ⟨method, path, nonempty⟩ := isGet
  refine (routedProcedure_only (route := routes[1]'(by simp [routes])) routes_unambiguous path
    (by simp) ?_ ?_).trans ?_
  · simp [routes, Route.matches, Pattern.matches, PatternSegment.matches, method, nonempty]
  · simp [routes, Route.matches, Pattern.matches, PatternSegment.matches, method, ascii]
  · simp [routes, Pattern.values, segmentOf, Param.values]

/-- Only a `PUT` of an item hands it in. -/
def Allowed (request : Request) : CallAction Action → Prop
  | .own (.put item) => IsPut request item
  | _ => True

theorem procedure_allowed (request : Request) :
    (routedProcedure routes request).AllActions (Allowed request) := by
  have once {action : Action} (allowed : Allowed request (.own action)) :
      (act action).AllActions (Allowed request) :=
    ⟨allowed, fun result => by cases result <;> trivial⟩
  rcases routedProcedure_cases routes request with
    ⟨route, mem, values, ⟨method, segments, path, isMatch, rfl⟩, does⟩ | ⟨response, -, does⟩
  · rw [does]
    simp only [routes, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · obtain ⟨name, rfl, -, value⟩ := Pattern.matches_constant_named isMatch
      dsimp only; rw [value]
      split
      · next described =>
        split
        · next isName => exact once ⟨method, path, isName, described⟩
        · trivial
      · trivial
    · exact once trivial
    · exact once trivial
  · rw [does]; trivial

end requests

/-- What a `GET` may get. -/
theorem Step.get_cases {state stateAfter : State} {name : Bytes} {result : Result}
    (step : Step state (.get name) result stateAfter) :
    result = .delivered ∨ result = .pending ∨ result = .missing ∨ result = .unavailable := by
  generalize isAction : Action.get name = action at step
  cases step with
  | getDelivered _ _ => exact .inl rfl
  | getPending _ _ => exact .inr (.inl rfl)
  | getMissing _ => exact .inr (.inr (.inl rfl))
  | unavailable => exact .inr (.inr (.inr rfl))
  | _ => cases isAction

/-! ## What holds of every history, and of what the network carried -/

section histories
variable {target : Bytes} {history : List Event} {exchanges : List Exchange}

/-- **Only what was handed in is sent.** On every connection that was opened to another server, an item was
sent that a client had handed in, or the start of it, to the server at `target`, and nothing else. -/
theorem sends_handed_in
    (produces : (app target).ProducesWithCalls WithCalls.calls history exchanges)
    {exchange : Exchange} (opened : exchange ∈ exchanges) :
    ∃ item : Item, Sends target exchange item ∧ HandedIn history item := by
  obtain ⟨trace, state, pending, run, onWire, carried⟩ := produces
  have good := run.good
  obtain ⟨called, made, carries⟩ := forall₂_left carried opened
  obtain ⟨item, mem, isIt⟩ := good.calls called made
  obtain ⟨requestId, before, here⟩ := good.handed item mem
  obtain ⟨request, arrived, isPut⟩ := run.action_allowed procedure_allowed here
  refine ⟨item, ⟨?_, ?_⟩, requestId, request, ?_, isPut⟩
  · rw [carries.address, isIt]; rfl
  · rw [← isIt]; exact carries.message
  · rw [← onWire]; exact mem_wire_req.2 arrived

/-- **One value for a name.** What was sent on two connections is explained by two items that have the same
value if they have the same name. -/
theorem same_name_same_value
    (produces : (app target).ProducesWithCalls WithCalls.calls history exchanges)
    {exchange exchange' : Exchange} (opened : exchange ∈ exchanges) (opened' : exchange' ∈ exchanges) :
    ∃ item item' : Item, Sends target exchange item ∧ Sends target exchange' item' ∧
      (item.name = item'.name → item.value = item'.value) := by
  obtain ⟨trace, state, pending, run, -, carried⟩ := produces
  have good := run.good
  obtain ⟨called, made, carries⟩ := forall₂_left carried opened
  obtain ⟨called', made', carries'⟩ := forall₂_left carried opened'
  obtain ⟨item, mem, isIt⟩ := good.calls called made
  obtain ⟨item', mem', isIt'⟩ := good.calls called' made'
  refine ⟨item, item', ⟨?_, ?_⟩, ⟨?_, ?_⟩, fun sameName => ?_⟩
  · rw [carries.address, isIt]; rfl
  · rw [← isIt]; exact carries.message
  · rw [carries'.address, isIt']; rfl
  · rw [← isIt']; exact carries'.message
  · -- no two items have one name
    have distinct := good.names
    rw [List.pairwise_iff_getElem] at distinct
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mem
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mem'
    rcases Nat.lt_trichotomy i j with lt | eq | gt
    · exact absurd sameName (distinct i j hi hj lt)
    · subst eq; rfl
    · exact absurd sameName.symm (distinct j i hj hi gt)

/-- **"Delivered" is said only of what the other server took.** If a client was told that the item `name`
is delivered, then on some connection an item with this name was sent whole to the server at `target`, and
what came back there is a response with the status 200. -/
theorem told_delivered_was_taken (wf : Wf history)
    (produces : (app target).ProducesWithCalls WithCalls.calls history exchanges)
    {name : Bytes} (told : ToldDelivered history name) :
    ∃ (value : Bytes), ∃ exchange ∈ exchanges, Taken target exchange ⟨name, value⟩ := by
  obtain ⟨trace, state, pending, run, onWire, carried⟩ := produces
  have explains : (app target).Explains trace history :=
    ⟨⟨state, pending, run⟩, (wf_wire _).1 (by rw [onWire]; exact wf), onWire⟩
  obtain ⟨getId, get, response, arrived, isGet, answered, status, says⟩ := told
  -- The `GET` has taken its action, and its answer is made from the result.
  obtain ⟨result, before, here, sameStatus, sameBody⟩ := explains.acted (respond := respondOf)
    ((procedure_get isGet).trans (act_eq _)) arrived (by rw [isGet.1]; decide) answered
  obtain ⟨_, _, _, -, step, -⟩ := explains.at_action here
  cases step with
  | own allowed =>
    rcases allowed.1.get_cases with rfl | rfl | rfl | rfl
    · -- The result was "delivered": the item is noted so, and the call for it has its answer.
      obtain ⟨value, answer, made, took⟩ := run.good.delivered _ (run.good.told getId _ ⟨_, here⟩)
      obtain ⟨number, isCall⟩ := List.getElem?_of_mem made
      obtain ⟨exchange, opened, carries⟩ := forall₂_nth carried isCall
      obtain ⟨whole, received⟩ := carries.answer answer rfl
      exact ⟨value, exchange, List.mem_of_getElem? opened, carries.address, whole,
        by rw [received]; exact took⟩
    · -- The answer says "pending", and so not "delivered".
      exfalso
      unfold Says at says
      rw [sameBody] at says
      have pending : Json.IsText Json.maxDepth (respondOf (.own .pending)).body
          (valueJson (ascii "pending")) := by
        refine Response.json_read (depth := Json.maxDepth) ?_
        show (valueJson _).WellFormed (127 + 1)
        json_wellFormed [valueJson]
      have same := pending.unique says
      simp [valueJson, ascii] at same
    · rw [sameStatus] at status; cases status
    · rw [sameStatus] at status; cases status

end histories

end Wandler.Relay
