/-
What clients of `Wandler/Examples/Counts.lean` can rely on, for the model.

The first section has the words in which the theorems speak of requests and answers. The theorems are about
what the model produces (`App.ProducesOnWire`, `App.EarlyRight`). That what clients see of the program is among
it is in `Wandler/Examples/CountsServer.lean`, and `Wandler/Examples/CountsGuarantees.lean` puts the two
together and says what each theorem means.
-/
module

public import Wandler.App.Moments
public import Wandler.App.UploadApp
public import Wandler.Examples.Counts
public import Wandler.Json.Automation

@[expose] public section

noncomputable section

namespace Wandler.Counts

/-! ## Words for what clients see -/

/-- `PUT /files/NAME` -/
def IsPut (request : Request) (name : FileName) : Prop :=
  request.method = ascii "PUT" ∧ request.pathSegments = some [ascii "files", name] ∧ name ≠ []

/-- `GET /files/NAME` -/
def IsGet (request : Request) (name : FileName) : Prop :=
  request.method = ascii "GET" ∧ request.pathSegments = some [ascii "files", name] ∧ name ≠ []

/-- The answer to the request `requestId`, which is `request` and has arrived to its end, is `response`. -/
structure Answered (history : List Event) (requestId : ReqId) (request : Request)
    (response : Response) : Prop where
  arrived : .req requestId request ∈ history
  answered : .resp requestId response ∈ history

/-- A client has put the file under the name `name`, as the body of the request `putId`, and was told that it is
counted: the answer has the status 200. -/
def Counted (history : List Event) (putId : ReqId) (put : Request) (name : FileName) : Prop :=
  IsPut put name ∧ ∃ response : Response, Answered history putId put response ∧ response.status = 200

/-- The body of the response is a JSON text, by RFC 8259, and says `{"lines": …, "bytes": …}` with these
numbers. -/
def Says (response : Response) (numbers : Numbers) : Prop :=
  Json.IsText Json.maxDepth response.body numbers.toJson

/-! ## JSON -/

theorem Numbers.toJson_wellFormed (numbers : Numbers) (depth : Nat) :
    numbers.toJson.WellFormed (depth + 1) := by
  json_wellFormed [Numbers.toJson]

/-- What a client reads in an answer with these numbers is these numbers. -/
theorem says_numbers {status : Nat} {numbers : Numbers} {response : Response}
    (body : response.body = (Response.json status numbers.toJson).body) : Says response numbers := by
  unfold Says; rw [body]; exact Response.json_read (numbers.toJson_wellFormed 127)

theorem int_injective {n m : Int} (same : Json.int n = Json.int m) : n = m :=
  Option.some.inj ((Json.int?_int n).symm.trans ((congrArg Json.int? same).trans (Json.int?_int m)))

theorem Numbers.toJson_injective {numbers other : Numbers} (same : numbers.toJson = other.toJson) :
    numbers = other := by
  simp only [Numbers.toJson, Json.object.injEq, List.cons.injEq, Prod.mk.injEq, true_and,
    and_true] at same
  cases numbers; cases other
  cases Int.ofNat.inj (int_injective same.1); cases Int.ofNat.inj (int_injective same.2); rfl

/-- A response says one thing. -/
theorem Says.unique {response : Response} {numbers other : Numbers} (says : Says response numbers)
    (says' : Says response other) : numbers = other :=
  Numbers.toJson_injective (Json.IsText.unique says says')

/-! ## What a request does -/

section requests
variable {request : Request} {name : FileName}

theorem routes_unambiguous : Unambiguous routes := by
  simp only [Unambiguous, routes, List.pairwise_cons]
  simp [ascii]; decide

theorem procedure_put (isPut : IsPut request name) :
    routedProcedure routes request =
      if ¬ IsName name then .respond badName
      else if request.body.length ≤ maxFile then act (.put name request.body)
      else .respond tooLong := by
  obtain ⟨method, path, nonempty⟩ := isPut
  refine (routedProcedure_only (route := routes[0]'(by simp [routes])) routes_unambiguous path
    (by simp) ?_ ?_).trans ?_
  · simp [routes, Route.matches, Pattern.matches, PatternSegment.matches, method, nonempty]
  · simp [routes, Route.matches, method, ascii]
  · have value : segmentOf (Pattern.values [.constant (ascii "files"), .named (ascii "name")]
        [ascii "files", name]) (ascii "name") = name := by
      simp [Pattern.values, segmentOf, Param.values]
    simp only [routes, List.getElem_cons_zero, value]

theorem procedure_get (isGet : IsGet request name) :
    routedProcedure routes request =
      if request.body.length ≤ maxBody then act (.get name) else .respond tooLongForMux := by
  obtain ⟨method, path, nonempty⟩ := isGet
  refine (routedProcedure_only (route := routes[1]'(by simp [routes])) routes_unambiguous path
    (by simp) ?_ ?_).trans ?_
  · simp [routes, Route.matches, Pattern.matches, PatternSegment.matches, method, nonempty]
  · simp [routes, Route.matches, Pattern.matches, PatternSegment.matches, method, ascii]
  · simp [routes, takesUpTo, Pattern.values, segmentOf, Param.values]

/-- Only a `PUT` with this content puts a file there. -/
def Allowed (request : Request) : Action → Prop
  | .put name content => IsPut request name ∧ request.body = content
  | _ => True

/-- What a request may do: it is answered at once with an error, or it acts once, as `Allowed` says. -/
theorem procedure_cases (request : Request) :
    (∃ response : Response, routedProcedure routes request = .respond response ∧
      (response.status = 400 ∨ response.status = 404 ∨ response.status = 405 ∨
        response.status = 413)) ∨
    ∃ action : Action, routedProcedure routes request = act action ∧ Allowed request action := by
  rcases routedProcedure_cases routes request with
    ⟨route, mem, values, ⟨method, segments, path, isMatch, rfl⟩, does⟩ | ⟨response, refused, does⟩
  · rw [does]
    simp only [routes, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · obtain ⟨name, rfl, nonempty, value⟩ := Pattern.matches_constant_named isMatch
      dsimp only; rw [value]
      split
      · exact .inl ⟨_, rfl, .inl rfl⟩
      split
      · exact .inr ⟨_, rfl, ⟨method, path, nonempty⟩, rfl⟩
      · exact .inl ⟨_, rfl, .inr (.inr (.inr rfl))⟩
    · dsimp only [takesUpTo]
      split
      · exact .inr ⟨_, rfl, trivial⟩
      · exact .inl ⟨_, rfl, .inr (.inr (.inr rfl))⟩
    · dsimp only [takesUpTo]
      split
      · exact .inr ⟨_, rfl, trivial⟩
      · exact .inl ⟨_, rfl, .inr (.inr (.inr rfl))⟩
  · refine .inl ⟨response, does, ?_⟩
    simp only [IsMuxResponse, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at refused
    rcases refused with h | h | h
    · exact .inl h.1
    · exact .inr (.inl h.1)
    · exact .inr (.inr (.inl h.1))

theorem procedure_allowed (request : Request) :
    (routedProcedure routes request).AllActions (Allowed request) := by
  rcases procedure_cases request with ⟨_, does, -⟩ | ⟨action, does, allowed⟩
  · rw [does]; trivial
  · rw [does]; exact ⟨allowed, fun _ => trivial⟩

end requests

/-! ## Runs -/

section runs
variable {trace : List (TraceItem app)} {history : List Event}

theorem step_suffix {files after : Files} {action : Action} {result : Result}
    (step : Step files action result after) : files <:+ after := by
  cases step with
  | put => exact List.suffix_cons _ _
  | _ => exact List.suffix_rfl

/-- Each file in the state of a run was put by a request that has arrived to its end, with the whole body of the
request as its content. `older` are the files before it. -/
theorem of_run {files : Files} {pending : app.Pending} (run : app.Run trace files pending) :
    ∀ (newer older : Files) (name : FileName) (content : Bytes),
      files = newer ++ (name, content) :: older →
      ∃ (putId : ReqId) (put : Request), .req putId put ∈ httpEvents trace ∧ IsPut put name ∧
        put.body = content ∧
        .action putId (.put name content) (.numbers (numbersOf content)) older ∈ trace := by
  induction trace using snocInduction generalizing files pending with
  | nil =>
    generalize hU : ([] : List (TraceItem app)) = U at run
    cases run with
    | start => intro newer older name content same; simp at same
    | _ => simp at hU
  | snoc trace last ih =>
    obtain ⟨before, _, runBefore, moves⟩ := run.snoc
    have asked (newer older : Files) (name : FileName) (content : Bytes)
        (same : before = newer ++ (name, content) :: older) :
        ∃ (putId : ReqId) (put : Request), .req putId put ∈ httpEvents (trace ++ [last]) ∧
          IsPut put name ∧ put.body = content ∧
          .action putId (.put name content) (.numbers (numbersOf content)) older ∈ trace ++ [last] := by
      obtain ⟨putId, put, arrived, isPut, body, here⟩ := ih runBefore newer older name content same
      exact ⟨putId, put, by rw [httpEvents_append]; exact List.mem_append_left _ arrived, isPut, body,
        List.mem_append_left _ here⟩
    cases last with
    | http _ => cases moves; exact asked
    | environment _ _ => exact moves.2.2.elim
    | action requestId action result _ =>
      obtain ⟨rfl, step⟩ := moves
      have allowed := App.Run.action_allowed procedure_allowed run (requestId := requestId)
        (List.mem_append_right _ (List.mem_singleton.2 rfl))
      cases step with
      | put =>
        obtain ⟨put, arrived, isPut, body⟩ := allowed
        intro newer older name content same
        cases newer with
        | nil =>
          simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at same
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := same
          exact ⟨requestId, put, arrived, isPut, body,
            List.mem_append_right _ (List.mem_singleton.2 rfl)⟩
        | cons file newer =>
          rw [List.cons_append, List.cons.injEq] at same
          exact asked newer older name content same.2
      | _ => exact asked

theorem not_head {method : Bytes} {request : Request} (same : request.method = method)
    (other : method ≠ ascii "HEAD") : request.method ≠ ascii "HEAD" := same ▸ other

/-- Behind the answer 200 to a `PUT`. -/
theorem acted_put (explains : app.Explains trace history) {putId : ReqId} {put : Request}
    {response : Response} {name : FileName} (isPut : IsPut put name)
    (answered : Answered history putId put response) (ok : response.status = 200) :
    (∃ files : Files, .action putId (.put name put.body) (.numbers (numbersOf put.body)) files ∈ trace) ∧
      response.body = (Response.json 200 (numbersOf put.body).toJson).body := by
  have notHead := not_head isPut.1 (by decide)
  have does := procedure_put isPut
  have refused {answer : Response} (does : routedProcedure routes put = .respond answer)
      (other : answer.status ≠ 200) : False :=
    other ((explains.responded does answered.arrived notHead answered.answered).1.symm.trans ok)
  split at does
  · exact (refused does (by decide)).elim
  split at does
  · obtain ⟨result, files, here, status, body⟩ :=
      explains.acted (respond := Result.response) does answered.arrived notHead answered.answered
    obtain ⟨_, _, _, _, step, _⟩ := explains.at_action here
    rw [ok] at status
    cases step with
    | put => exact ⟨⟨files, here⟩, body⟩
    | unavailable => cases status
  · exact (refused does (by decide)).elim

/-- Behind an answer to a `GET`, unless its body is too long or the database has failed. -/
theorem acted_get (explains : app.Explains trace history) {getId : ReqId} {get : Request}
    {response : Response} {name : FileName} (isGet : IsGet get name)
    (answered : Answered history getId get response)
    (fine : response.status = 200 ∨ response.status = 404) :
    ∃ (result : Result) (files : Files), .action getId (.get name) result files ∈ trace ∧
      match files.lookup name with
      | some content => response.status = 200 ∧
          response.body = (Response.json 200 (numbersOf content).toJson).body
      | none => response.status = 404 := by
  have notHead := not_head isGet.1 (by decide)
  have does := procedure_get isGet
  split at does
  · obtain ⟨result, files, here, status, body⟩ :=
      explains.acted (respond := Result.response) does answered.arrived notHead answered.answered
    obtain ⟨_, _, _, _, step, _⟩ := explains.at_action here
    refine ⟨result, files, here, ?_⟩
    cases step with
    | get found => rw [found]; exact ⟨status, body⟩
    | getMissing found => rw [found]; exact status
    | unavailable => rw [status] at fine; rcases fine with h | h <;> cases h
  · have status := (explains.responded does answered.arrived notHead answered.answered).1
    rw [status] at fine; rcases fine with h | h <;> cases h

/-- The files that a request sees, and those that were there when it arrived. -/
theorem in_order (explains : app.Explains trace history) {laterId firstId : ReqId}
    (after : ArrivesAfter history laterId firstId) {firstAction laterAction : Action}
    {firstResult laterResult : Result} {firstFiles laterFiles : Files}
    (first : .action firstId firstAction firstResult firstFiles ∈ trace)
    (later : .action laterId laterAction laterResult laterFiles ∈ trace) :
    ∃ left : Files, Step firstFiles firstAction firstResult left ∧ left <:+ laterFiles :=
  explains.in_order (A := app) (follows := fun files later : Files => files <:+ later)
    (fun _ => List.suffix_rfl) (fun _ _ _ => List.IsSuffix.trans) (fun _ _ _ _ => step_suffix) after
    first later

end runs

/-! ## Histories -/

section histories
variable {history : List Event} (wf : Wf history) (produces : app.ProducesOnWire history)
  {putId getId : ReqId} {put get : Request} {response : Response} {name : FileName}
include wf produces

theorem put_says (isPut : IsPut put name) (answered : Answered history putId put response)
    (ok : response.status = 200) : Says response (numbersOf put.body) := by
  obtain ⟨trace, explains⟩ := App.ProducesOnWire.explained wf produces
  exact says_numbers (acted_put explains isPut answered ok).2

/-- The numbers that a client gets are those of a whole file, and of none that was replaced before the client
asked. -/
theorem get_says (isGet : IsGet get name) (answered : Answered history getId get response)
    (ok : response.status = 200) :
    ∃ (putId : ReqId) (put : Request), .req putId put ∈ history ∧ IsPut put name ∧
      Says response (numbersOf put.body) ∧
      ∀ (laterId : ReqId) (later : Request), Counted history laterId later name →
        ArrivesAfter history getId laterId → ¬ ArrivesAfter history laterId putId := by
  obtain ⟨trace, explains⟩ := App.ProducesOnWire.explained wf produces
  obtain ⟨_, files, here, isResult⟩ := acted_get explains isGet answered (.inl ok)
  obtain ⟨_, _, whole⟩ := explains.run
  obtain ⟨past, rest, rfl⟩ := List.append_of_mem here
  obtain ⟨_, _, _, run, -, -⟩ := whole.at_action
  cases found : files.lookup name with
  | none => rw [found] at isResult; rw [isResult] at ok; cases ok
  | some content =>
  rw [found] at isResult
  obtain ⟨newer, older, rfl, none⟩ := List.lookup_eq_some_iff.1 found
  obtain ⟨putId, put, arrived, isPut, rfl, acted⟩ := of_run run newer older name content rfl
  refine ⟨putId, put, ?_, isPut, says_numbers isResult.2, ?_⟩
  · rw [explains.arrived_iff, httpEvents_append]; exact List.mem_append_left _ arrived
  rintro laterId later ⟨isLater, _, answered', ok'⟩ after after'
  obtain ⟨⟨between, here'⟩, -⟩ := acted_put explains isLater answered' ok'
  obtain ⟨_, step, more⟩ := in_order explains after here' here
  obtain ⟨_, step', more'⟩ := in_order explains after' (List.mem_append_left _ acted) here'
  cases step; cases step'
  -- then the later file is before this one in the list, among those with other names
  obtain ⟨between', rfl⟩ := more'
  obtain ⟨newest, same⟩ := more
  rw [show newest ++ (name, later.body) :: (between' ++ (name, put.body) :: older) =
    (newest ++ (name, later.body) :: between') ++ (name, put.body) :: older by simp] at same
  rw [← List.append_cancel_right same] at none
  have := none (name, later.body) (by simp)
  simp at this

/-- After a client was told that a file is counted, there is a file. -/
theorem get_found (isGet : IsGet get name) (answered : Answered history getId get response)
    (counted : Counted history putId put name) (after : ArrivesAfter history getId putId) :
    response.status ≠ 404 := by
  intro missing
  obtain ⟨trace, explains⟩ := App.ProducesOnWire.explained wf produces
  obtain ⟨_, files, here, isResult⟩ := acted_get explains isGet answered (.inr missing)
  obtain ⟨isPut, _, answered', ok'⟩ := counted
  obtain ⟨⟨before, here'⟩, -⟩ := acted_put explains isPut answered' ok'
  obtain ⟨_, step, more⟩ := in_order explains after here' here
  cases step
  cases found : files.lookup name with
  | some _ => rw [found] at isResult; rw [isResult.1] at missing; cases missing
  | none =>
    have := List.lookup_eq_none_iff.1 found _ (more.subset (List.mem_cons_self ..))
    simp at this

omit wf produces in
/-- What a client gets before its request has arrived to its end belongs to an error. -/
theorem early_refused {uploads : List UploadEvent} (right : app.EarlyRight uploads) {i : ReqId}
    {left : Seen} (sent : .early i left ∈ uploads) :
    left.head.status = 400 ∨ left.head.status = 404 ∨ left.head.status = 405 ∨
      left.head.status = 413 := by
  obtain ⟨r, answer, -, answers, leftOf⟩ := right i left sent
  have does := answers r ⟨rfl, List.prefix_rfl⟩
  rw [leftOf.1]
  rcases procedure_cases r with ⟨_, does', refused⟩ | ⟨_, does', -⟩
  · cases does.symm.trans does'; exact refused
  · cases does.symm.trans does'

end histories

end Wandler.Counts
