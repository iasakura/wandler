/-
# An example of what clients of examples/booking see

`exampleNetwork` is what one client sent to `cmd/booking`, and what it got back. The hypotheses of the theorems in
`Wandler/Examples/BookingGuarantees.lean` hold of this history, but the first one: that it is the history of an execution
of the program is no theorem. In its place, `example_serves` says that the model allows it.

The two bookings of the example have a time in common, and clients were told that they have them. `no_double_booking`
says when this can be: the first was cancelled before.
-/
module

public import Wandler.App.Example
public import Wandler.Examples.BookingGuarantees

@[expose] public section

noncomputable section

namespace Wandler.Rooms

open Perennial

/-- Ann books the room `blue` from 900 to 1000, and cancels this. Then Bob books it from 950 to 1050, and somebody asks
for the bookings of the room. -/
def exampleNetwork : List NetEvent :=
  [ .accept exampleConn,
    .recv exampleConn (message
      ["PUT /rooms/blue/bookings/b1 HTTP/1.1", "Host: rooms.test", "Content-Type: application/json",
        "Content-Length: 72"]
      r#"{"start": 900, "end": 1000, "name": "ann", "secret": "0123456789abcdef"}"#),
    .send exampleConn (message
      ["HTTP/1.1 200 ", "Content-Length: 47", "Date: Sat, 02 Jan 2027 02:35:16 GMT", "content-type: application/json"]
      r#"{"id":"b1","start":900,"end":1000,"name":"ann"}"#),
    .recv exampleConn (message
      ["DELETE /rooms/blue/bookings/b1 HTTP/1.1", "Host: rooms.test", "Content-Type: application/json",
        "Content-Length: 30"]
      r#"{"secret": "0123456789abcdef"}"#),
    .send exampleConn (message
      ["HTTP/1.1 200 ", "Content-Length: 18", "Date: Sat, 02 Jan 2027 02:35:16 GMT", "content-type: application/json"]
      r#"{"cancelled":true}"#),
    .recv exampleConn (message
      ["PUT /rooms/blue/bookings/b2 HTTP/1.1", "Host: rooms.test", "Content-Type: application/json",
        "Content-Length: 72"]
      r#"{"start": 950, "end": 1050, "name": "bob", "secret": "fedcba9876543210"}"#),
    .send exampleConn (message
      ["HTTP/1.1 200 ", "Content-Length: 47", "Date: Sat, 02 Jan 2027 02:35:16 GMT", "content-type: application/json"]
      r#"{"id":"b2","start":950,"end":1050,"name":"bob"}"#),
    .recv exampleConn (message ["GET /rooms/blue/bookings?limit=10 HTTP/1.1", "Host: rooms.test"]),
    .send exampleConn (message
      ["HTTP/1.1 200 ", "Content-Length: 62", "Date: Sat, 02 Jan 2027 02:35:16 GMT", "content-type: application/json"]
      r#"{"bookings":[{"id":"b2","start":950,"end":1050,"name":"bob"}]}"#) ]

def annBooking : Booking where
  id := ascii "b1"
  start := 900
  stop := 1000
  name := ascii "ann"

def bobBooking : Booking where
  id := ascii "b2"
  start := 950
  stop := 1050
  name := ascii "bob"

def annSecret : Bytes := ascii "0123456789abcdef"
def bobSecret : Bytes := ascii "fedcba9876543210"

def annBooks : Request := sendJson "PUT" "rooms.test" "/rooms/blue/bookings/b1" "72"
  r#"{"start": 900, "end": 1000, "name": "ann", "secret": "0123456789abcdef"}"#
def annCancels : Request := sendJson "DELETE" "rooms.test" "/rooms/blue/bookings/b1" "30"
  r#"{"secret": "0123456789abcdef"}"#
def bobBooks : Request := sendJson "PUT" "rooms.test" "/rooms/blue/bookings/b2" "72"
  r#"{"start": 950, "end": 1050, "name": "bob", "secret": "fedcba9876543210"}"#
def getBookings : Request := getFrom "rooms.test" "/rooms/blue/bookings?limit=10"

def saysAnn : Response := jsonAnswer r#"{"id":"b1","start":900,"end":1000,"name":"ann"}"#
def saysCancelled : Response := jsonAnswer r#"{"cancelled":true}"#
def saysBob : Response := jsonAnswer r#"{"id":"b2","start":950,"end":1050,"name":"bob"}"#
def saysBookings : Response := jsonAnswer r#"{"bookings":[{"id":"b2","start":950,"end":1050,"name":"bob"}]}"#

/-- The same as requests and responses. -/
theorem example_seen : seen exampleNetwork =
    [ .req (nthRequest 0) annBooks, .resp (nthRequest 0) saysAnn,
      .req (nthRequest 1) annCancels, .resp (nthRequest 1) saysCancelled,
      .req (nthRequest 2) bobBooks, .resp (nthRequest 2) saysBob,
      .req (nthRequest 3) getBookings, .resp (nthRequest 3) saysBookings ] := by
  decide +kernel

theorem annBooks_isPut : IsPut annBooks (ascii "blue") annBooking annSecret := by
  refine ⟨rfl, ?_, ?_⟩ <;> decide +kernel

theorem annCancels_isCancel : IsCancel annCancels (ascii "blue") (ascii "b1") annSecret := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem bobBooks_isPut : IsPut bobBooks (ascii "blue") bobBooking bobSecret := by
  refine ⟨rfl, ?_, ?_⟩ <;> decide +kernel

theorem getBookings_isList : IsList getBookings (ascii "blue") := by
  refine ⟨rfl, ?_, ?_⟩ <;> decide +kernel

/-- The answers are those to these results of the model. -/
theorem example_responses :
    (Result.booked annBooking).response = saysAnn ∧ Result.cancelled.response = saysCancelled ∧
      (Result.booked bobBooking).response = saysBob ∧ (Result.listed [bobBooking]).response = saysBookings := by
  refine ⟨?_, by decide +kernel, ?_, ?_⟩ <;>
    same_json [Result.response, Booking.toJson, listJson, List.map, annBooking, bobBooking]

/-- The model allows this history. -/
theorem example_serves : Serves (seen exampleNetwork) := by
  obtain ⟨ann, cancelled, bob, listed⟩ := example_responses
  let annMade : Made := ⟨ascii "blue", annBooking, Secret.digest annSecret⟩
  let bobMade : Made := ⟨ascii "blue", bobBooking, Secret.digest bobSecret⟩
  let gone : List (RoomName × BookingId) := [(ascii "blue", ascii "b1")]
  have differ : ¬ annBooking.id = bobBooking.id := by decide
  have first : Step ⟨[], []⟩ (.book annMade) (.booked annBooking) ⟨[annMade], []⟩ :=
    .book (by simp) (by simp [State.standing])
  have second : Step ⟨[annMade], []⟩ (.cancel (ascii "blue") (ascii "b1") (Secret.digest annSecret)) .cancelled
      ⟨[annMade], gone⟩ :=
    .cancel (made := annMade) (by simp) (by simp)
  have empty : State.standing ⟨[annMade], gone⟩ (ascii "blue") = [] := by
    simp [State.standing, annMade, gone, annBooking]
  have third : Step ⟨[annMade], gone⟩ (.book bobMade) (.booked bobBooking) ⟨[annMade, bobMade], gone⟩ :=
    .book (by simpa [annMade, bobMade] using differ) (by
      rw [show bobMade.room = ascii "blue" from rfl, empty]; simp)
  have calendar : State.calendar ⟨[annMade, bobMade], gone⟩ (ascii "blue") = [bobBooking] := by
    have one : State.standing ⟨[annMade, bobMade], gone⟩ (ascii "blue") = [bobBooking] := by
      simp [State.standing, annMade, bobMade, gone, annBooking, bobBooking, ascii]
    rw [State.calendar, one, List.mergeSort_singleton]
  have page : (⟨0, 10⟩ : Page Nat).of Booking.stop [bobBooking] = [bobBooking] := by decide +kernel
  have fourth : Step ⟨[annMade, bobMade], gone⟩ (.list (ascii "blue") ⟨0, 10⟩) (.listed [bobBooking])
      ⟨[annMade, bobMade], gone⟩ := by
    have step := Step.list (state := ⟨[annMade, bobMade], gone⟩) (room := ascii "blue") (page := ⟨0, 10⟩)
    rwa [calendar, page] at step
  have asks : pageOf getBookings = some ⟨0, 10⟩ := rfl
  have answers : app.Answers ⟨[], []⟩ [(annBooks, saysAnn), (annCancels, saysCancelled), (bobBooks, saysBob),
      (getBookings, saysBookings)] ⟨[annMade, bobMade], gone⟩ := by
    rw [← ann, ← cancelled, ← bob, ← listed]
    exact .next (procedure_put annBooks_isPut) first (.next (procedure_cancel annCancels_isCancel) second
      (.next (procedure_put bobBooks_isPut) third
        (.next ((procedure_list getBookings_isList).trans (by rw [asks])) fourth .none)))
  have same : wire (inTurn 0 [(annBooks, saysAnn), (annCancels, saysCancelled), (bobBooks, saysBob),
      (getBookings, saysBookings)]) = seen exampleNetwork := by decide +kernel
  exact ⟨by decide +kernel, same ▸ answers.producesOnWire⟩

/-- Clients were told that they have the two bookings, which are at 960 both. -/
theorem example_told :
    ToldBooked (seen exampleNetwork) (nthRequest 0) (ascii "blue") annBooking annSecret ∧
      ToldBooked (seen exampleNetwork) (nthRequest 2) (ascii "blue") bobBooking bobSecret ∧
      annBooking ≠ bobBooking ∧ annBooking.Overlaps bobBooking := by
  rw [example_seen]
  exact ⟨⟨annBooks, saysAnn, ⟨by simp, by simp, rfl⟩, annBooks_isPut⟩,
    ⟨bobBooks, saysBob, ⟨by simp, by simp, rfl⟩, bobBooks_isPut⟩, by decide, 960, by decide, by decide⟩

/-- Ann was told that the first is cancelled. -/
theorem example_cancelled :
    ToldCancelled (seen exampleNetwork) (nthRequest 1) (ascii "blue") (ascii "b1") annSecret := by
  rw [example_seen]
  exact ⟨annCancels, saysCancelled, ⟨by simp, by simp, rfl⟩, annCancels_isCancel⟩

/-- No `DELETE` cancels the booking of Bob. -/
theorem example_stands : ¬ Cancelled (seen exampleNetwork) (ascii "blue") (ascii "b2") bobSecret := by
  rw [example_seen]
  rintro ⟨cancelId, cancel, arrived, ⟨sent, isCancel, -⟩, -⟩
  simp only [List.mem_cons, Event.req.injEq, reduceCtorEq, List.not_mem_nil, or_false, false_or] at arrived
  rcases arrived with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact absurd isCancel.1 (by decide)
  · exact absurd (isCancel.2.1.symm.trans annCancels_isCancel.2.1) (by decide)
  · exact absurd isCancel.1 (by decide)
  · exact absurd isCancel.1 (by decide)

/-- After all this a client began to read all bookings of the room. The first page is the last one, as it has fewer than
10. -/
theorem example_got :
    ArrivesAfter (seen exampleNetwork) (nthRequest 3) (nthRequest 1) ∧
      ArrivesAfter (seen exampleNetwork) (nthRequest 3) (nthRequest 2) ∧
      GotAll (seen exampleNetwork) (ascii "blue") (nthRequest 3) 0 [bobBooking] := by
  rw [example_seen]
  refine ⟨⟨[_, _, _], [_, _], _, _, _, rfl⟩, ⟨[_, _, _, _, _], [], _, _, _, rfl⟩,
    .last (limit := 10) ⟨getBookings, saysBookings, ⟨by simp, by simp, rfl⟩, getBookings_isList, rfl, ?_⟩ (by decide)⟩
  have valid := (valid_of_bookingOf bobBooks_isPut.2.2).1
  exact says_json (status := 200) (congrArg Response.body example_responses.2.2.2.symm)
    (listJson_wellFormed (by simpa using valid.id.utf8) (by simpa using valid.name) (Json.maxDepth - 3)) rfl

end Wandler.Rooms
