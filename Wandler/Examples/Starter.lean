/-
The application of examples/starter/starter.go as a model: a value for each name.

* `PUT /items/NAME` keeps a value for a name, in place of the one that was there.
* `GET /items/NAME` answers with the value.

This file is the whole model, and has no proofs. What clients can rely on is stated in
`Wandler/Examples/StarterGuarantees.lean`.
-/
module

public import Wandler.App.Routes
public import Wandler.Http.Input
public import Wandler.Http.Request
public import Wandler.Json.Http

@[expose] public section

noncomputable section

namespace Wandler.Starter

/-! ## The state -/

structure Item where
  name : Bytes
  value : Bytes
deriving DecidableEq

/-- The state: the items, no two with one name. -/
abbrev Items : Type := List Item

/-- `item` takes the place of the item with the same name, if there is one. -/
def Items.put (items : Items) (item : Item) : Items :=
  item :: items.filter fun other => other.name ≠ item.name

/-! ## The actions -/

inductive Action where
  | put (item : Item)
  | get (name : Bytes)
  /-- A load balancer asks whether to send requests here. -/
  | health

inductive Result where
  /-- There is an item with this value, which was put now or before. -/
  | kept (value : Bytes)
  /-- There is no item with this name. -/
  | missing
  | healthy
  /-- The database has failed, or the server is about to end. -/
  | unavailable

/-- What the actions do. Every action may be `unavailable` at any time, and then nothing has happened. -/
inductive Step (items : Items) : (action : Action) → (result : Result) → (itemsAfter : Items) → Prop
  | put {item : Item} : Step items (.put item) (.kept item.value) (items.put item)
  | get {item : Item} : item ∈ items → Step items (.get item.name) (.kept item.value) items
  | getMissing {name : Bytes} : (∀ item ∈ items, item.name ≠ name) → Step items (.get name) .missing items
  | health : Step items .health .healthy items
  | unavailable {action : Action} : Step items action .unavailable items

/-! ## The responses -/

/-- `{"value": …}` -/
def valueJson (value : Bytes) : Json := .object [(ascii "value", .string value)]

def Result.response : Result → Response
  | .kept value => .json 200 (valueJson value)
  | .missing => errorResponse 404 (ascii "there is no such item")
  | .healthy => healthResponse true
  | .unavailable => errorResponse 503 (ascii "try again")

def badItem : Response := errorResponse 400
  (ascii "the body must be a JSON object with a text as value, and the name letters and digits")

/-! ## What a request does -/

/-- The value that the body of the request has: a JSON object with a text as `value`. Other members do not
matter. -/
def valueOf? (request : Request) : Option Bytes := do
  let json ← request.json
  (json.get (ascii "value")).string?

/-- Act once, and answer with the result. -/
abbrev act (action : Action) : Procedure Action Result :=
  .perform action fun result => .respond result.response

/-- The routes, and what each does. -/
def routes : List (Route (RouteProcedure Action Result)) :=
  [ { method := ascii "PUT"
      pattern := [.constant (ascii "items"), .named (ascii "name")]
      handler := fun request values =>
        match valueOf? request with
        | some value =>
          if IsName (segmentOf values (ascii "name")) then act (.put ⟨segmentOf values (ascii "name"), value⟩)
          else .respond badItem
        | none => .respond badItem },
    { method := ascii "GET"
      pattern := [.constant (ascii "items"), .named (ascii "name")]
      handler := fun _ values => act (.get (segmentOf values (ascii "name"))) },
    { method := ascii "GET"
      pattern := [.constant (ascii "health")]
      handler := fun _ _ => act .health } ]

/-- The application. At first there is no item. -/
abbrev app : App where
  State := Items
  Action := Action
  Result := Result
  initial := []
  step := Step
  procedure := routedProcedure routes

end Wandler.Starter
