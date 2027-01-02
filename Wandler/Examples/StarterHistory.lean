/-
What clients see of the application of `Wandler/Examples/Starter.lean`: the words for it, which the theorems of
`Wandler/Examples/StarterGuarantees.lean` use, and proofs about histories that the model produces. Nothing here is about
Go or the database.
-/
module

public import Wandler.App.Before
public import Wandler.Examples.Starter
public import Wandler.Json.Automation
public import Wandler.Json.Strings

@[expose] public section

noncomputable section

namespace Wandler.Starter

/-! ## Words for what clients see -/

/-- `PUT /items/NAME` with a body that has the value: see `valueOf?`. -/
def IsPut (request : Request) (name value : Bytes) : Prop :=
  request.method = ascii "PUT" ∧ request.pathSegments = some [ascii "items", name] ∧ IsName name ∧
    valueOf? request = some value

/-- `GET /items/NAME` -/
def IsGet (request : Request) (name : Bytes) : Prop :=
  request.method = ascii "GET" ∧ request.pathSegments = some [ascii "items", name] ∧ name ≠ []

/-- The body of the response is a JSON text, by RFC 8259, and `json` is what it says. -/
def Says (response : Response) (json : Json) : Prop :=
  Json.IsText Json.maxDepth response.body json

/-- A client was told that the value is kept for the name: the answer to its `PUT`, the request `putId`, is 200. -/
def ToldKept (history : List Event) (putId : ReqId) (name value : Bytes) : Prop :=
  ∃ (put : Request) (response : Response), .req putId put ∈ history ∧ IsPut put name value ∧
    .resp putId response ∈ history ∧ response.status = 200

/-- Until the answer to the request `getId` left, no `PUT` for the name had arrived but the request `putId`, and those
that were answered before `putId` arrived. -/
def NoOtherPut (history : List Event) (putId getId : ReqId) (name : Bytes) : Prop :=
  ∀ (otherId : ReqId) (other : Request) (value : Bytes),
    ArrivedBefore history otherId other getId → IsPut other name value →
      otherId = putId ∨ ArrivesAfter history putId otherId

/-! ## What a request does -/

section requests
variable {request : Request} {name value : Bytes}

theorem routes_unambiguous : Unambiguous routes := by
  simp only [Unambiguous, routes, List.pairwise_cons]
  simp [ascii]; decide

theorem procedure_put (isPut : IsPut request name value) :
    routedProcedure routes request = act (.put ⟨name, value⟩) := by
  obtain ⟨method, path, isName, described⟩ := isPut
  refine (routedProcedure_only (route := routes[0]'(by simp [routes])) routes_unambiguous path
    (by simp) ?_ ?_).trans ?_
  · simp [routes, Route.matches, Pattern.matches, PatternSegment.matches, method, isName.ne_nil]
  · simp [routes, Route.matches, method, ascii]
  · simp [routes, Pattern.values, segmentOf, Param.values, described, isName]

theorem procedure_get (isGet : IsGet request name) : routedProcedure routes request = act (.get name) := by
  obtain ⟨method, path, nonempty⟩ := isGet
  refine (routedProcedure_only (route := routes[1]'(by simp [routes])) routes_unambiguous path
    (by simp) ?_ ?_).trans ?_
  · simp [routes, Route.matches, Pattern.matches, PatternSegment.matches, method, nonempty]
  · simp [routes, Route.matches, Pattern.matches, PatternSegment.matches, method, ascii]
  · simp [routes, Pattern.values, segmentOf, Param.values]

/-- Only a `PUT` of an item puts it. -/
def Allowed (request : Request) : Action → Prop
  | .put item => IsPut request item.name item.value
  | _ => True

theorem procedure_allowed (request : Request) :
    (routedProcedure routes request).AllActions (Allowed request) := by
  have once {action : Action} (allowed : Allowed request action) :
      (act action).AllActions (Allowed request) := ⟨allowed, fun _ => trivial⟩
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

/-- A value that a client sends is a Unicode text, so it can be in a JSON text again. -/
theorem IsPut.utf8 (isPut : IsPut request name value) : Rfc3629.IsUtf8 value := by
  obtain ⟨-, -, -, described⟩ := isPut
  unfold valueOf? at described
  obtain ⟨json, isJson, described⟩ := Option.bind_eq_some_iff.1 described
  exact Request.utf8_of_get isJson described

end requests

/-! ## What holds of every history -/

/-- The items have this value for the name, and no other. -/
def Keeps (items : Items) (name value : Bytes) : Prop := ∀ other, ⟨name, other⟩ ∈ items ↔ other = value

/-- A value that a client was told is kept is what a later `GET` answers, until another `PUT` for the name. -/
theorem kept_is_answered {history : List Event} (wf : Wf history) (produces : app.ProducesOnWire history)
    {putId getId : ReqId} {name value : Bytes} {get : Request} {response : Response}
    (told : ToldKept history putId name value) (isLater : ArrivesAfter history getId putId)
    (arrived : .req getId get ∈ history) (isGet : IsGet get name) (answered : .resp getId response ∈ history)
    (served : response.status ≠ 503) (noOther : NoOtherPut history putId getId name) :
    response.status = 200 ∧ Says response (valueJson value) := by
  obtain ⟨trace, explains⟩ := App.ProducesOnWire.explained wf produces
  obtain ⟨put, answer, putArrived, isPut, putAnswered, ok⟩ := told
  -- Both requests have taken their action.
  obtain ⟨putResult, before, first, putStatus, -⟩ := explains.acted (respond := Result.response)
    (procedure_put isPut) putArrived (by rw [isPut.1]; decide) putAnswered
  obtain ⟨getResult, items, later, status, body⟩ := explains.acted (respond := Result.response)
    (procedure_get isGet) arrived (by rw [isGet.1]; decide) answered
  -- What the `PUT` has made true is still true when the `GET` acts.
  have keeps : Keeps items name value := by
    refine explains.still (Still := (Keeps · name value)) isLater first later answered procedure_allowed (fun after step => ?_)
      (fun otherId other action result items next hasArrived notEarlier allowed step keeps => ?_)
    · cases step with
      | put => intro other; simp [Items.put]
      | unavailable => rw [ok] at putStatus; cases putStatus
    · cases step with
      | @put item =>
        have isPut' : IsPut other item.name item.value := allowed
        intro new
        by_cases same : item.name = name
        · subst same
          rcases noOther otherId other item.value hasArrived isPut' with rfl | earlier
          · cases req_unique wf hasArrived.arrived putArrived
            have := isPut.2.2.2.symm.trans isPut'.2.2.2
            cases Option.some.inj this
            obtain ⟨_, _⟩ := item
            simp [Items.put]
          · exact absurd earlier notEarlier
        · rw [← keeps new]
          obtain ⟨_, _⟩ := item
          simp [Items.put, same, Ne.symm same]
      | _ => exact keeps
  -- So the `GET` has found the value.
  obtain ⟨_, _, _, -, step, -⟩ := explains.at_action later
  generalize isAction : Action.get name = action at step
  cases step with
  | @get item mem =>
    cases isAction
    cases (keeps item.value).1 mem
    refine ⟨status, ?_⟩
    unfold Says
    rw [body]
    refine Response.json_read (depth := Json.maxDepth) ?_
    have := isPut.utf8
    show (valueJson _).WellFormed (127 + 1)
    json_wellFormed [valueJson]
  | getMissing missing => cases isAction; exact absurd rfl (missing _ ((keeps value).2 rfl))
  | unavailable => exact absurd status served
  | _ => cases isAction

end Wandler.Starter
