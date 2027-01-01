/-
The model of an example application that speaks JSON: a list of the items that a store has.

`POST /items` adds an item, which the body of the request describes, and `GET /items` answers with
all of them. An action is one step, so each `GET` sees the items that there are at one moment.

Two theorems say what clients can rely on, in terms of JSON values (RFC 8259):

* `added_item_is_listed`: an item that the server has confirmed is in every later list.
* `listed_items_were_added`: each item of a list is as a client has described it before.
-/
module

public import Wandler.App.Facts
public import Wandler.Http.Request
public import Wandler.Json.Http

@[expose] public section

noncomputable section

namespace Wandler.Stock

/-! ## The model -/

structure Item where
  name : Bytes
  quantity : Int
deriving Repr, DecidableEq

/-- `{"name": …, "quantity": …}` -/
def Item.toJson (item : Item) : Json :=
  .object [(ascii "name", .string item.name), (ascii "quantity", .int item.quantity)]

/-- The item that a client describes: an object with a string as `name`, and as `quantity` an
integer that is not negative and fits into 64 bits. Other members do not matter. -/
def itemOf? (json : Json) : Option Item :=
  match (json.get (ascii "name")).string?, (json.get (ascii "quantity")).int64? with
  | some name, some quantity => if 0 ≤ quantity then some ⟨name, quantity⟩ else none
  | _, _ => none

inductive StockAction where
  | add (item : Item)
  | list

/-- The items after an action on `items`. -/
def StockAction.after (action : StockAction) (items : List Item) : List Item :=
  match action with
  | .add item => items ++ [item]
  | .list => items

/-- `POST /items` -/
def IsAdd (request : Request) : Prop :=
  request.match? (ascii "POST") (ascii "/items") = some []

/-- `GET /items` -/
def IsList (request : Request) : Prop :=
  request.match? (ascii "GET") (ascii "/items") = some []

instance (request : Request) : Decidable (IsAdd request) := by unfold IsAdd; infer_instance

instance (request : Request) : Decidable (IsList request) := by unfold IsList; infer_instance

/-- `{"error": message}` -/
def errorResponse (status : Nat) (message : Bytes) : Response :=
  .json status (.object [(ascii "error", .string message)])

def badItem : Response :=
  errorResponse 400 (ascii "the body must be a JSON object with a name and a quantity")

def notFound : Response := errorResponse 404 (ascii "not found")

def addedResponse (item : Item) : Response := .json 201 item.toJson

def listResponse (items : List Item) : Response := .json 200 (.array (items.map Item.toJson))

/-- What `ServeHTTP` in examples/stock/stock.go does with a request. -/
def stockProcedure (request : Request) : Procedure StockAction (List Item) :=
  if IsAdd request then
    match request.json.bind itemOf? with
    | some item => .perform (.add item) fun _ => .respond (addedResponse item)
    | none => .respond badItem
  else if IsList request then .perform .list fun items => .respond (listResponse items)
  else .respond notFound

/-- The application. Its state is the list of the items, in the order in which they were added. An
action returns the items that there were before it. -/
abbrev stockApp : App where
  State := List Item
  Action := StockAction
  Result := List Item
  initial := []
  step stateBefore action result stateAfter :=
    result = stateBefore ∧ stateAfter = action.after stateBefore
  procedure := stockProcedure

/-! ## Values -/

theorem get_wellFormed {depth : Nat} {json : Json} (h : json.WellFormed depth) (name : Bytes) :
    ∃ depth, (json.get name).WellFormed depth := by
  rw [Json.get]
  cases found : json.lookup name with
  | none => exact ⟨0, .null⟩
  | some value =>
    cases h with
    | object values _ _ =>
      obtain ⟨before, after, rfl, _⟩ := List.lookup_eq_some_iff.1 found
      exact ⟨_, values (name, value) (by simp)⟩
    | _ => cases found

/-- What a description of `item` says. -/
theorem itemOf_eq_some {json : Json} {item : Item} (h : itemOf? json = some item) :
    json.get (ascii "name") = .string item.name ∧
      (json.get (ascii "quantity")).int? = some item.quantity := by
  rw [itemOf?] at h
  split at h
  · next name quantity hname hquantity =>
    split at h
    · cases h
      refine ⟨?_, (Option.filter_eq_some_iff.1 hquantity).1⟩
      generalize json.get (ascii "name") = value at hname
      cases value with
      | string => cases hname; rfl
      | _ => cases hname
    · cases h
  · cases h

/-- The name of an item that a client describes is in UTF-8, as JSON needs. -/
theorem itemOf_utf8 {request : Request} {item : Item} (h : request.json.bind itemOf? = some item) :
    Rfc3629.IsUtf8 item.name := by
  obtain ⟨json, hjson, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, wellFormed⟩ := get_wellFormed (Request.json_eq_some.1 hjson).2.wellFormed (ascii "name")
  rw [(itemOf_eq_some h).1] at wellFormed
  cases wellFormed with
  | string utf8 => exact utf8

theorem Item.toJson_wellFormed {item : Item} (h : Rfc3629.IsUtf8 item.name) (depth : Nat) :
    item.toJson.WellFormed (depth + 1) := by
  refine .object ?_ ?_ (show [ascii "name", ascii "quantity"].Nodup by decide)
  · intro member hmember
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmember
    rcases hmember with rfl | rfl
    · exact .string h
    · exact Json.int_wellFormed _ _
  · intro member hmember
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmember
    rcases hmember with rfl | rfl
    · exact Rfc3629.isUtf8_of_ascii (text := ascii "name") (by decide)
    · exact Rfc3629.isUtf8_of_ascii (text := ascii "quantity") (by decide)

theorem addedResponse_isText {item : Item} (h : Rfc3629.IsUtf8 item.name) :
    Json.IsText Json.maxDepth (addedResponse item).body item.toJson :=
  Response.json_read (item.toJson_wellFormed h _)

theorem listResponse_isText {items : List Item} (h : ∀ item ∈ items, Rfc3629.IsUtf8 item.name) :
    Json.IsText Json.maxDepth (listResponse items).body (.array (items.map Item.toJson)) := by
  refine Response.json_read (.array fun element helement => ?_)
  obtain ⟨item, hitem, rfl⟩ := List.mem_map.1 helement
  exact item.toJson_wellFormed (h item hitem) _

/-! ## Runs -/

section runs
variable {trace : List (TraceItem stockApp)} {state : List Item} {pending : stockApp.Pending}

/-- An item that was added stays. -/
theorem stays {before after : List (TraceItem stockApp)} {requestId : ReqId} {item : Item}
    {result stateBefore : List Item}
    (run : stockApp.Run (before ++ .action requestId (.add item) result stateBefore :: after) state
      pending) : item ∈ state := by
  rw [List.append_cons] at run
  refine App.Run.stable (A := stockApp) (fun state : List Item => item ∈ state) ?_ ?_ run
  · rintro _ action _ _ ⟨-, rfl⟩ h
    cases action with
    | add _ => exact List.mem_append_left _ h
    | list => exact h
  · intro _ _ run
    obtain ⟨_, _, _, -, -, rfl⟩ := run.snoc
    exact List.mem_append_right _ (List.mem_singleton.2 rfl)

/-- What the actions of a request are. -/
def Allowed (request : Request) : StockAction → Prop
  | .add item => IsAdd request ∧ request.json.bind itemOf? = some item
  | .list => IsList request

theorem stockProcedure_allowed (request : Request) :
    (stockProcedure request).AllActions (Allowed request) := by
  unfold stockProcedure
  split
  · next isAdd =>
    split
    · next item described => exact ⟨⟨isAdd, described⟩, fun _ => trivial⟩
    · trivial
  split
  · next isList => exact ⟨isList, fun _ => trivial⟩
  · trivial

/-- Every item was described by a request. -/
theorem added_before (run : stockApp.Run trace state pending) {item : Item} (h : item ∈ state) :
    ∃ addId add, .req addId add ∈ httpEvents trace ∧ IsAdd add ∧
      add.json.bind itemOf? = some item := by
  induction trace using snocInduction generalizing state pending with
  | nil =>
    generalize hU : ([] : List (TraceItem stockApp)) = U at run
    cases run with
    | start => cases h
    | _ => simp at hU
  | snoc trace last ih =>
    obtain ⟨before, _, runBefore, moves⟩ := run.snoc
    have old (h : item ∈ before) : ∃ addId add, .req addId add ∈ httpEvents (trace ++ [last]) ∧
        IsAdd add ∧ add.json.bind itemOf? = some item := by
      obtain ⟨addId, add, arrived, described⟩ := ih runBefore h
      exact ⟨addId, add, by rw [httpEvents_append]; exact List.mem_append_left _ arrived, described⟩
    cases last with
    | http _ => cases moves; exact old h
    | environment _ _ => exact moves.2.2.elim
    | action requestId action result _ =>
      obtain ⟨rfl, -, rfl⟩ := moves
      cases action with
      | list => exact old h
      | add added =>
        rcases List.mem_append.1 h with h | h
        · exact old h
        · obtain rfl := List.mem_singleton.1 h
          obtain ⟨add, arrived, described⟩ := App.Run.action_allowed (allowed := Allowed)
            stockProcedure_allowed run (List.mem_append_right _ (List.mem_singleton.2 rfl))
          exact ⟨requestId, add, arrived, described⟩

/-- What a request with a response performed. -/
inductive Explained (trace : List (TraceItem stockApp)) (requestId : ReqId) (request : Request) :
    Response → Prop
  | added {item : Item} {result : List Item} : IsAdd request →
      request.json.bind itemOf? = some item → Performed trace requestId (.add item) result →
      Explained trace requestId request (addedResponse item)
  | listed {items : List Item} : IsList request → Performed trace requestId .list items →
      Explained trace requestId request (listResponse items)
  | error {response : Response} : ¬ IsList request → response.status = 400 ∨ response.status = 404 →
      Explained trace requestId request response

theorem IsAdd.method {request : Request} (isAdd : IsAdd request) :
    request.method = ascii "POST" := by
  unfold IsAdd Request.match? at isAdd
  split at isAdd
  · next post => exact post.1
  · cases isAdd

theorem IsAdd.not_isList {request : Request} (isAdd : IsAdd request) : ¬ IsList request := by
  intro isList
  unfold IsList Request.match? at isList
  split at isList
  · next get => exact absurd (isAdd.method.symm.trans get.1) (by decide)
  · cases isList

theorem explained {requestId : ReqId} {request : Request} {response : Response}
    (reaches : (stockProcedure request).Reaches (Performed trace requestId) response) :
    Explained trace requestId request response := by
  unfold stockProcedure at reaches
  split at reaches
  · next isAdd =>
    split at reaches
    · next described =>
      rcases Procedure.Follows.head reaches with h | ⟨result, performed, h⟩
      · cases h
      · cases Procedure.Follows.of_respond h
        exact .added isAdd described performed
    · cases Procedure.Follows.of_respond reaches
      exact .error isAdd.not_isList (.inl rfl)
  split at reaches
  · next isList =>
    rcases Procedure.Follows.head reaches with h | ⟨result, performed, h⟩
    · cases h
    · cases Procedure.Follows.of_respond h
      exact .listed isList performed
  · next notList =>
    cases Procedure.Follows.of_respond reaches
    exact .error notList (.inr rfl)

/-- What is behind a response: `trace` is what happened before it. -/
theorem response_explained {rest : List (TraceItem stockApp)} {requestId : ReqId} {response : Response}
    (run : stockApp.Run (trace ++ .http (.resp requestId response) :: rest) state pending) :
    (∃ why, .bad requestId why ∈ httpEvents trace ∧ response = .refusal why) ∨
    ∃ request, .req requestId request ∈ httpEvents trace ∧
      Explained trace requestId request response := by
  rw [List.append_cons] at run
  obtain ⟨_, _, run⟩ := run.prefix
  rcases run.response_explained requestId response (mem_httpEvents.2 (by simp)) with
    ⟨why, bad, h⟩ | ⟨request, arrived, reaches⟩
  · exact .inl ⟨why, by simpa [httpEvents_append, httpEvents_http] using bad, h⟩
  · refine .inr ⟨request, by simpa [httpEvents_append, httpEvents_http] using arrived, explained ?_⟩
    exact reaches.mono fun _ _ ⟨stateBefore, h⟩ => ⟨stateBefore, by simpa using h⟩

end runs

/-! ## Histories -/

/-- The response to `GET /items` is a list. Each of its items was described by a request before. -/
theorem list_explained {history before later : List Event} (produces : stockApp.Produces history)
    (wf : Wf history) {listId : ReqId} {list : Request} {listed : Response}
    (order : history = before ++ .resp listId listed :: later) (arrived : .req listId list ∈ before)
    (isList : IsList list) :
    ∃ items : List Item, listed = listResponse items ∧
      ∀ item ∈ items, ∃ addId add, .req addId add ∈ before ∧ IsAdd add ∧
        add.json.bind itemOf? = some item := by
  obtain ⟨trace, state, pending, run, rfl⟩ := produces
  obtain ⟨t1, t2, rfl, rfl, -⟩ := httpEvents_split order
  rw [order] at wf
  have wf := ((wf_append _ _).1 wf).1
  rcases response_explained run with ⟨why, bad, -⟩ | ⟨request, arrived', explained⟩
  · exact absurd bad (not_bad_of_req wf arrived why)
  obtain rfl := req_unique wf arrived arrived'
  cases explained with
  | added isAdd _ _ => exact absurd isList isAdd.not_isList
  | error notList _ => exact absurd isList notList
  | @listed items _ performed =>
    refine ⟨items, rfl, fun item h => ?_⟩
    obtain ⟨stateBefore, performed⟩ := performed
    obtain ⟨a, b, rfl⟩ := List.append_of_mem performed
    rw [List.append_assoc, List.cons_append] at run
    obtain ⟨_, _, _, run, -, rfl, -⟩ := run.at_action
    obtain ⟨addId, add, arrived, described⟩ := added_before run h
    exact ⟨addId, add, by rw [httpEvents_append]; exact List.mem_append_left _ arrived, described⟩

/-- An item that the server has confirmed is in every list that is asked for later, on any
connection. -/
theorem list_has_added {history before between during later : List Event}
    (produces : stockApp.Produces history) (wf : Wf history) {addId listId : ReqId} {list : Request}
    {added listed : Response}
    (order : history = before ++ .resp addId added :: (between ++ .req listId list :: (during ++
      .resp listId listed :: later)))
    (created : added.status = 201) (isList : IsList list) :
    ∃ (add : Request) (item : Item) (items : List Item),
      .req addId add ∈ before ∧ IsAdd add ∧ add.json.bind itemOf? = some item ∧
      added = addedResponse item ∧ listed = listResponse items ∧ item ∈ items ∧
      ∀ other ∈ items, Rfc3629.IsUtf8 other.name := by
  obtain ⟨trace, state, pending, run, rfl⟩ := produces
  obtain ⟨t1, rest, rfl, rfl, order'⟩ := httpEvents_split order
  obtain ⟨t2, rest, rfl, -, order'⟩ := httpEvents_split order'
  obtain ⟨t3, t4, rfl, -, -⟩ := httpEvents_split order'
  clear order
  rcases response_explained run with ⟨why, -, rfl⟩ | ⟨add, arrived, explained⟩
  · cases why <;> cases created
  cases explained with
  | listed _ _ => cases created
  | error _ status => rw [created] at status; simp at status
  | @added item before isAdd described performed =>
    -- the list is that of the state after the item was added
    have same : t1 ++ .http (.resp addId (addedResponse item)) :: (t2 ++ .http (.req listId list) ::
        (t3 ++ .http (.resp listId listed) :: t4)) =
      (t1 ++ .http (.resp addId (addedResponse item)) :: t2) ++ .http (.req listId list) ::
        (t3 ++ .http (.resp listId listed) :: t4) := by simp
    rw [same] at run wf
    have notBefore := run.no_action_before_request wf
    have same : (t1 ++ .http (.resp addId (addedResponse item)) :: t2) ++ .http (.req listId list) ::
        (t3 ++ .http (.resp listId listed) :: t4) =
      (t1 ++ .http (.resp addId (addedResponse item)) :: t2 ++ .http (.req listId list) :: t3) ++
        .http (.resp listId listed) :: t4 := by simp
    rw [same] at run wf
    rw [httpEvents_append] at wf
    have wf := ((wf_append _ _).1 wf).1
    have arrivedList : .req listId list ∈ httpEvents
        (t1 ++ .http (.resp addId (addedResponse item)) :: t2 ++ .http (.req listId list) :: t3) :=
      mem_httpEvents.2 (by simp)
    rcases response_explained run with ⟨why, bad, -⟩ | ⟨request, arrived', explained⟩
    · exact absurd bad (not_bad_of_req wf arrivedList why)
    obtain rfl := req_unique wf arrivedList arrived'
    cases explained with
    | added isAdd _ _ => exact absurd isList isAdd.not_isList
    | error notList _ => exact absurd isList notList
    | @listed items _ performedList =>
      refine ⟨add, item, items, arrived, isAdd, described, rfl, rfl, ?_⟩
      obtain ⟨stateBefore, performedList⟩ := performedList
      have inDuring : .action listId .list items stateBefore ∈ t3 := by
        have := notBefore .list items stateBefore
        simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or] at this performedList
        rcases performedList with (h | h) | h
        · exact absurd h this.1
        · exact absurd h this.2
        · exact h
      obtain ⟨a, b, rfl⟩ := List.append_of_mem inDuring
      obtain ⟨stateAtAdd, performed⟩ := performed
      obtain ⟨c, d, rfl⟩ := List.append_of_mem performed
      simp only [List.append_assoc, List.cons_append] at run
      have same : c ++ .action addId (.add item) before stateAtAdd :: (d ++
          .http (.resp addId (addedResponse item)) :: (t2 ++ .http (.req listId list) :: (a ++
          .action listId .list items stateBefore :: (b ++
          .http (.resp listId (listResponse items)) :: t4)))) =
        (c ++ .action addId (.add item) before stateAtAdd :: (d ++
          .http (.resp addId (addedResponse item)) :: (t2 ++ .http (.req listId list) :: a))) ++
          .action listId .list items stateBefore :: (b ++
          .http (.resp listId (listResponse items)) :: t4) := by simp
      rw [same] at run
      obtain ⟨_, _, _, run, -, rfl, -⟩ := run.at_action
      refine ⟨stays run, fun other h => ?_⟩
      obtain ⟨_, _, _, _, described⟩ := added_before run h
      exact itemOf_utf8 described

end Wandler.Stock
