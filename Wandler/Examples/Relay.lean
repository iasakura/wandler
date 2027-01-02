/-
The application of examples/relay/relay.go as a model: items that clients hand in, and that the server hands on
to another server.

* `PUT /items/NAME` takes a value as the item with a name, unless the name has another value.
* `GET /items/NAME` says whether the item is delivered.
* With no request, the server delivers: it asks the other server with `POST /items/NAME`, and notes that the
  item is delivered if the answer has the status 200. A delivery is a job (`Wandler/App/Jobs.lean`).

This file is the whole model, and has no proofs. What clients and the other server can rely on is stated in
`Wandler/Examples/RelayGuarantees.lean`.
-/
module

public import Wandler.App.AskHttp
public import Wandler.App.Jobs
public import Wandler.App.Routes
public import Wandler.Http.Input
public import Wandler.Http.Request
public import Wandler.Json.Http

@[expose] public section

noncomputable section

namespace Wandler.Relay

/-! ## The state -/

structure Item where
  name : Bytes
  value : Bytes
deriving DecidableEq

/-- The state: the items, no two with one name, and the names of those that are delivered. -/
structure State where
  items : List Item
  delivered : List Bytes

/-! ## The actions -/

inductive Action where
  /-- A client hands in an item. -/
  | put (item : Item)
  | get (name : Bytes)
  /-- A delivery looks for the value of the item. -/
  | pick (name : Bytes)
  /-- A delivery notes that the item is delivered. -/
  | mark (name : Bytes)
  /-- A load balancer asks whether to send requests here. -/
  | health

inductive Result where
  /-- The item is there, handed in now or before with the same value. -/
  | accepted
  /-- The name has another value. -/
  | conflict
  | pending
  | delivered
  /-- There is no item with this name. -/
  | missing
  /-- The value of the item to deliver. -/
  | picked (value : Bytes)
  | marked
  | healthy
  /-- The database has failed, or the server is about to end. -/
  | unavailable

/-- What the actions do. Every action may be `unavailable` at any time, and then nothing has happened. -/
inductive Step (state : State) : (action : Action) → (result : Result) → (stateAfter : State) → Prop
  | put {item : Item} : (∀ other ∈ state.items, other.name ≠ item.name) →
      Step state (.put item) .accepted { state with items := item :: state.items }
  | putAgain {item : Item} : item ∈ state.items → Step state (.put item) .accepted state
  | putOther {item other : Item} : other ∈ state.items → other.name = item.name →
      other.value ≠ item.value → Step state (.put item) .conflict state
  | getPending {item : Item} : item ∈ state.items → item.name ∉ state.delivered →
      Step state (.get item.name) .pending state
  | getDelivered {item : Item} : item ∈ state.items → item.name ∈ state.delivered →
      Step state (.get item.name) .delivered state
  | getMissing {name : Bytes} : (∀ item ∈ state.items, item.name ≠ name) →
      Step state (.get name) .missing state
  | pick {item : Item} : item ∈ state.items → Step state (.pick item.name) (.picked item.value) state
  | mark {name : Bytes} :
      Step state (.mark name) .marked { state with delivered := name :: state.delivered }
  | health : Step state .health .healthy state
  | unavailable {action : Action} : Step state action .unavailable state

/-! ## The responses -/

/-- `{"value": …}` -/
def valueJson (value : Bytes) : Json := .object [(ascii "value", .string value)]

def Result.response : Result → Response
  | .accepted => .json 202 (valueJson (ascii "accepted"))
  | .conflict => errorResponse 409 (ascii "the name has another value")
  | .pending => .json 200 (valueJson (ascii "pending"))
  | .delivered => .json 200 (valueJson (ascii "delivered"))
  | .missing => errorResponse 404 (ascii "there is no such item")
  | .healthy => healthResponse true
  | .picked _ | .marked | .unavailable => errorResponse 503 (ascii "try again")

def badItem : Response := errorResponse 400
  (ascii "the body must be a JSON object with a text as value, and the name letters and digits")

/-! ## What a request does, and what a delivery does -/

/-- What a request or a delivery has left to do. -/
abbrev Steps : Type := Procedure (CallAction Action) (CallResult Result)

/-- The value that the body of the request has: a JSON object with a text as `value`. Other members do not
matter. -/
def valueOf? (request : Request) : Option Bytes := do
  let json ← request.json
  (json.get (ascii "value")).string?

/-- Act once, and answer with the result. -/
abbrev act (action : Action) : Steps :=
  .act action fun result => .respond result.response

/-- The request that delivers an item to the other server. -/
def question (item : Item) : Request where
  method := ascii "POST"
  target := ascii "/items/" ++ item.name
  fields := []
  body := item.value

/-- A delivery of the item `name` to the server at `target`: look for its value, ask the other server, and
note that the item is delivered if that server answers with the status 200. Without an answer, or with
another one, nothing is noted. -/
def deliver (target : Bytes) (name : Bytes) : Steps :=
  .act (.pick name) fun
    | .picked value =>
      .askHttp target (question ⟨name, value⟩) fun
        | some response => if response.status = 200 then .act (.mark name) fun _ => .done else .done
        | none => .done
    | _ => .done

/-- The routes, and what each does. -/
def routes : List (Route (RouteProcedure (CallAction Action) (CallResult Result))) :=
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

/-- The application that delivers to the server at `target`. At first there is no item. A delivery of any
name may begin at any time: the program begins one when it has taken an item, and later again if the item is not
noted as delivered. -/
abbrev app (target : Bytes) : App :=
  App.withJobs (⟨[], []⟩ : State) Step (routedProcedure routes) (deliver target)

end Wandler.Relay
