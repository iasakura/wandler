/-
The model of an example application: bookings of rooms, of which no two in one room overlap.

    PUT /rooms/ROOM/bookings/ID      books: {"start": 900, "end": 1000, "name": "Anna", "secret": "…"}
    DELETE /rooms/ROOM/bookings/ID   cancels the booking: {"secret": "…"}
    GET /rooms/ROOM/bookings?after=N&limit=M
                                     the first M bookings that end after the time N and are not cancelled
    GET /health                      200 or 503: whether a load balancer should send requests here

The client chooses ID. If it gets no answer, or 503, it sends the same `PUT` or `DELETE` again: the same ID is
the same booking, which is made once and cancelled once.

The state of the model is the list of all bookings that were made, and the list of those that were cancelled.
Both only grow. A booking stands if it was made and not cancelled (`State.standing`). That the program, which
keeps a calendar of the standing bookings in the database, agrees with this is what is proved. Each request
takes one action, which is one step.

Nobody's secret is in the state, but its digest (`Secret.digest`), which is a function of the secret of which
nothing else is known.

This file is the whole model, and has no proofs. What clients can rely on is stated in
`Wandler/Examples/BookingGuarantees.lean`.
-/
module

public import Wandler.App.Routes
public import Wandler.Http.Request
public import Wandler.Json.Http
public import Wandler.Secret.Impl

@[expose] public section

noncomputable section

namespace Wandler.Rooms

abbrev RoomName : Type := Bytes
abbrev BookingId : Type := Bytes

/-! ## The state -/

/-- A booking, as everybody may see it. It is for the times from `start` on and before `stop`. -/
structure Booking where
  id : BookingId
  start : Nat
  stop : Nat
  name : Bytes
deriving DecidableEq

/-- The two bookings have a time in common. -/
def Booking.Overlaps (booking other : Booking) : Prop :=
  ∃ time : Nat, (booking.start ≤ time ∧ time < booking.stop) ∧ (other.start ≤ time ∧ time < other.stop)

/-- A booking that was made: in which room, and the digest of the secret that cancels it. -/
structure Made where
  room : RoomName
  booking : Booking
  digest : Bytes
deriving DecidableEq

structure State where
  /-- All bookings that were ever made, the oldest first. -/
  made : List Made
  /-- Those of them that were cancelled. -/
  cancelled : List (RoomName × BookingId)

/-- The bookings of the room that were made and not cancelled. -/
def State.standing (state : State) (room : RoomName) : List Booking :=
  (state.made.filter fun made => made.room = room ∧ (room, made.booking.id) ∉ state.cancelled).map
    Made.booking

/-- The same bookings, in the order in which they start. -/
def State.calendar (state : State) (room : RoomName) : List Booking :=
  (state.standing room).mergeSort fun booking later => booking.start ≤ later.start

/-- Some bookings of a room: the first `limit` of those that end after the time `after`. -/
structure Page where
  after : Nat
  limit : Nat

/-- What is on the page, of the bookings `all` of a room. -/
def Page.of (page : Page) (all : List Booking) : List Booking :=
  (all.filter fun booking => page.after < booking.stop).take page.limit

/-! ## The actions -/

inductive Action where
  | book (wanted : Made)
  /-- Cancel a booking, with a secret that has this digest. -/
  | cancel (room : RoomName) (id : BookingId) (digest : Bytes)
  | list (room : RoomName) (page : Page)
  /-- A load balancer asks whether to send requests here. -/
  | health

inductive Result where
  /-- The booking is made, now or before, and stands. -/
  | booked (booking : Booking)
  /-- Another booking with the same ID was made. -/
  | used
  /-- The booking was made, and then cancelled. -/
  | gone
  /-- A booking that stands overlaps the one that is wanted. -/
  | taken
  /-- The booking is cancelled, now or before. -/
  | cancelled
  /-- No booking with this ID was made. -/
  | missing
  /-- The booking was made with another secret. -/
  | refused
  | listed (bookings : List Booking)
  | healthy
  /-- The database has failed, or the server is about to end. -/
  | unavailable

/-- What the actions do in the state `state`. Every action may be `unavailable` at any time, and then nothing
has happened. -/
inductive Step (state : State) : (action : Action) → (result : Result) → (after : State) → Prop
  /-- The first `PUT` with this ID, if no booking that stands is in the way. -/
  | book {wanted : Made} :
      (∀ other ∈ state.made, other.room = wanted.room → other.booking.id ≠ wanted.booking.id) →
      (∀ other ∈ state.standing wanted.room, ¬ wanted.booking.Overlaps other) →
      Step state (.book wanted) (.booked wanted.booking) { state with made := state.made ++ [wanted] }
  /-- The same `PUT` again. -/
  | bookAgain {wanted : Made} :
      wanted ∈ state.made → (wanted.room, wanted.booking.id) ∉ state.cancelled →
      Step state (.book wanted) (.booked wanted.booking) state
  | bookGone {wanted : Made} :
      wanted ∈ state.made → (wanted.room, wanted.booking.id) ∈ state.cancelled →
      Step state (.book wanted) .gone state
  | bookUsed {wanted other : Made} :
      other ∈ state.made → other.room = wanted.room → other.booking.id = wanted.booking.id →
      other ≠ wanted → Step state (.book wanted) .used state
  | bookTaken {wanted : Made} {other : Booking} :
      other ∈ state.standing wanted.room → wanted.booking.Overlaps other →
      Step state (.book wanted) .taken state
  /-- The first `DELETE` with a secret that has the digest of the booking. -/
  | cancel {made : Made} :
      made ∈ state.made → (made.room, made.booking.id) ∉ state.cancelled →
      Step state (.cancel made.room made.booking.id made.digest) .cancelled
        { state with cancelled := state.cancelled ++ [(made.room, made.booking.id)] }
  /-- The same `DELETE` again. -/
  | cancelAgain {made : Made} :
      made ∈ state.made → (made.room, made.booking.id) ∈ state.cancelled →
      Step state (.cancel made.room made.booking.id made.digest) .cancelled state
  | cancelMissing {room : RoomName} {id : BookingId} {digest : Bytes} :
      (∀ made ∈ state.made, made.room = room → made.booking.id ≠ id) →
      Step state (.cancel room id digest) .missing state
  | cancelRefused {made : Made} {digest : Bytes} :
      made ∈ state.made → digest ≠ made.digest →
      Step state (.cancel made.room made.booking.id digest) .refused state
  /-- All bookings of a page are those of one moment. -/
  | list {room : RoomName} {page : Page} :
      Step state (.list room page) (.listed (page.of (state.calendar room))) state
  | health : Step state .health .healthy state
  | unavailable {action : Action} : Step state action .unavailable state

/-! ## The responses -/

/-- `{"id": …, "start": …, "end": …, "name": …}` -/
def Booking.toJson (booking : Booking) : Json :=
  .object [(ascii "id", .string booking.id), (ascii "start", .int booking.start),
    (ascii "end", .int booking.stop), (ascii "name", .string booking.name)]

/-- `{"bookings": […]}` -/
def listJson (listed : List Booking) : Json :=
  .object [(ascii "bookings", .array (listed.map Booking.toJson))]

/-- `{"error": message}` -/
def errorResponse (status : Nat) (message : Bytes) : Response :=
  .json status (.object [(ascii "error", .string message)])

def Result.response : Result → Response
  | .booked booking => .json 200 booking.toJson
  | .used => errorResponse 409 (ascii "another booking has this ID")
  | .gone => errorResponse 410 (ascii "this booking was cancelled")
  | .taken => errorResponse 409 (ascii "the room is taken at this time")
  | .cancelled => .json 200 (.object [(ascii "cancelled", .bool true)])
  | .missing => errorResponse 404 (ascii "there is no such booking")
  | .refused => errorResponse 403 (ascii "the booking has another secret")
  | .listed bookings => .json 200 (listJson bookings)
  | .healthy => .json 200 (.object [(ascii "healthy", .bool true)])
  | .unavailable => errorResponse 503 (ascii "try again")

def badBooking : Response :=
  errorResponse 400 (ascii "the body must be a JSON object with start, end, name and secret")

def badSecret : Response :=
  errorResponse 400 (ascii "the body must be a JSON object with secret")

def badPage : Response :=
  errorResponse 400 (ascii "after and limit must be numbers, and limit from 1 to 1000")

/-! ## What a request does -/

/-- 1 to 64 letters, digits, `-` and `_`: the ID of a booking, or the name of a room. -/
def IsName (name : Bytes) : Prop :=
  1 ≤ name.length ∧ name.length ≤ 64 ∧
    ∀ byte ∈ name, Byte.isAlpha byte ∨ Byte.isDigit byte ∨ byte ∈ ascii "-_"

instance (name : Bytes) : Decidable (IsName name) := by unfold IsName; infer_instance

/-- The last time at which a booking may end. -/
abbrev maxTime : Nat := 10 ^ 16

/-- The booking with this ID that the body of the request describes, and its secret: a JSON object with the
integers `start` and `end`, `0 ≤ start < end ≤ maxTime`, a string `name`, and a string `secret` of at least 16
bytes. Other members do not matter. -/
def bookingOf? (room : RoomName) (id : BookingId) (request : Request) : Option (Booking × Bytes) := do
  let json ← request.json
  let start ← (json.get (ascii "start")).int64?
  let stop ← (json.get (ascii "end")).int64?
  let name ← (json.get (ascii "name")).string?
  let secret ← (json.get (ascii "secret")).string?
  if IsName room ∧ IsName id ∧ 0 ≤ start ∧ start < stop ∧ stop ≤ maxTime ∧ 16 ≤ secret.length then
    some (⟨id, start.toNat, stop.toNat, name⟩, secret)
  else none

/-- The string `secret` in the body of the request, which is a JSON object. -/
def secretOf? (request : Request) : Option Bytes := do
  let json ← request.json
  (json.get (ascii "secret")).string?

/-- The value of the parameter `name`, a number up to `max`, or `otherwise` if the client has not sent
it. A parameter that was sent twice has no value. -/
def numberOf (params : List Param) (name : Bytes) (otherwise max : Nat) : Option Nat :=
  match Param.values params name with
  | [] => some otherwise
  | [digits] => (Bytes.toNat? digits).filter (· ≤ max)
  | _ => none

/-- What `?after=N&limit=M` asks for, if it asks for a page. Without `after` the page begins with the first
booking. `limit` is a number from 1 to 1000, and 100 if it was not sent. -/
def pageOf (request : Request) : Option Page := do
  let params ← request.query
  let after ← numberOf params (ascii "after") 0 maxTime
  let limit ← numberOf params (ascii "limit") 100 1000
  if 1 ≤ limit then some ⟨after, limit⟩ else none

/-- Act once, and answer with the result. -/
abbrev act (action : Action) : Procedure Action Result :=
  .perform action fun result => .respond result.response

/-- The routes, and what each does. -/
def routes : List (Route (RouteProcedure Action Result)) :=
  [ { method := ascii "PUT"
      pattern := [.constant (ascii "rooms"), .named (ascii "room"), .constant (ascii "bookings"),
        .named (ascii "id")]
      handler := fun request values =>
        let room := segmentOf values (ascii "room")
        match bookingOf? room (segmentOf values (ascii "id")) request with
        | some (booking, secret) => act (.book ⟨room, booking, Secret.digest secret⟩)
        | none => .respond badBooking },
    { method := ascii "DELETE"
      pattern := [.constant (ascii "rooms"), .named (ascii "room"), .constant (ascii "bookings"),
        .named (ascii "id")]
      handler := fun request values =>
        match secretOf? request with
        | some secret => act (.cancel (segmentOf values (ascii "room")) (segmentOf values (ascii "id"))
            (Secret.digest secret))
        | none => .respond badSecret },
    { method := ascii "GET"
      pattern := [.constant (ascii "rooms"), .named (ascii "room"), .constant (ascii "bookings")]
      handler := fun request values =>
        match pageOf request with
        | some page => act (.list (segmentOf values (ascii "room")) page)
        | none => .respond badPage },
    { method := ascii "GET"
      pattern := [.constant (ascii "health")]
      handler := fun _ _ => act .health } ]

/-- The application. At first no booking was made. -/
abbrev app : App where
  State := State
  Action := Action
  Result := Result
  initial := ⟨[], []⟩
  step := Step
  procedure := routedProcedure routes

end Wandler.Rooms
