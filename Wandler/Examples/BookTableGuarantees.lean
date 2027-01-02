/-
What clients of `cmd/booktable` can rely on, in every execution of any number of its processes that use one
database, which may crash and start again at any time. The program keeps the bookings in two tables with columns
(package `kv/rows`). The theorems are those of `Wandler/Examples/BookingGuarantees.lean`, with the same statements:
only the program and `Opens` are other ones.

This file is for readers who want to know what was proved. Each theorem speaks only of requests and of
answers that clients see. Its words are defined in the first section of `Wandler/Examples/BookingHistory.lean`, and
the JSON texts and `Booking.Overlaps` in `Wandler/Examples/Booking.lean`.

What the theorems assume:

* `execution`: clients and the program have done what `history` says, by the operational semantics of Go, of
  the network and of the database (`DbNodesExecution`, `Wandler/Kv/Nodes.lean`). `seen history` is the same in
  terms of HTTP: requests that arrived, and responses that left whole, at all nodes together.
* `opens`: when the program first starts, the database has no booking: the tables of the database that the two tables
  use are empty (`Opens`, `Wandler/Examples/BookTableStores.lean`). `opens_example` is such a database.

What the theorems say:

* `no_double_booking`: if clients were told that they have two different bookings of one room which overlap, then one of
  the two was cancelled before the client of the other was told: a `DELETE` with its secret had arrived, and that
  `DELETE` got no answer that is not 200 (`CancelledBefore`).
* `a_page_has_no_overlap`, `a_list_has_no_overlap`: of the bookings on a page each ends before the next begins. Over
  several pages this is so too, except for a booking that was cancelled (`Cancelled`).
* `bookings_stay`: a booking that a client was told it has is in every list that is begun later, whichever nodes
  answer, and whatever crashed in between, unless it was cancelled. Without a `DELETE` with its secret it was not.
* `cancelled_bookings_are_gone`: a booking that a client was told is cancelled is in no list that is begun later.
* `only_the_secret_cancels`: if a client was told that it cancelled a booking, it sent the secret with which the
  booking was made.
* `answers_have_no_secret`: an answer is one of the texts of a fixed list, or a booking or a list of bookings that
  clients asked for, as JSON that has the ID, the times and the name.
* `listed_bookings_were_asked`, `one_id_is_one_booking`: nothing is made up, and a client that got no answer can send
  its `PUT` again.

A `DELETE` that got no answer counts as a cancellation, because the server may have cancelled the booking before it
crashed. One that was answered 503 does not: it has changed nothing.

"Its secret" means a text with the same digest (`Fits`). That nobody finds another text with the digest of a secret is
true of SHA-256 as far as anybody knows. It is not proved, and nothing here assumes it.

What the theorems do not say: that a request is answered, or answered with 200. A server may answer 503 at any time.
That nobody guesses a secret is up to the client, which has to make it at random. The name of a booking is public: a
client that puts its secret in the name has published it.
-/
module

public import Wandler.Examples.BookingHistory
public import Wandler.Examples.BookTableServer

@[expose] public section

noncomputable section

namespace Wandler.BookTable

open Perennial Rooms
open Perennial.github_com.iasakura.wandler.cmd.booktable (program Assumptions nodes_serves)

/-- What clients see of the events `history` of the network: requests and responses. -/
def seen (history : List NetEvent) : List Event := httpOf Limits.default history

/-- An empty database. -/
theorem opens_example : Opens ∅ := fun _ _ _ => GMap.lookup_empty _

section executions
attribute [local instance] dbExts dbExtsSemantics dbExtsInterp dbExts_hasTcp dbExts_hasKv
  dbExts_hasSecret dbExtsCrashInterp

variable [GoGlobalContext] [GoLocalContext] [go.Semantics] [Assumptions]
  {store : KvStore} {history : List NetEvent} {system : DistCfg}

/-- **No double booking.** Clients were told that they have `booking` and `other`, two different bookings of the same
room, and there is a time that is in both. Then a `DELETE` that cancels `booking` had arrived before the answer to the
`PUT` of `other` left, or the other way round. -/
theorem no_double_booking (execution : DbNodesExecution program store history system)
    (opens : Opens store) {putId otherId : ReqId} {room : RoomName} {booking other : Booking}
    {secret otherSecret : Bytes} (told : ToldBooked (seen history) putId room booking secret)
    (toldOther : ToldBooked (seen history) otherId room other otherSecret) (differ : booking ≠ other)
    (overlaps : booking.Overlaps other) :
    CancelledBefore (seen history) otherId room booking.id secret ∨
      CancelledBefore (seen history) putId room other.id otherSecret :=
  no_overlap (nodes_serves execution opens) told toldOther differ overlaps

/-- **A page has no overlap.** On a page, each booking ends before the next ones begin, or when they begin. Each has a
length, and ends after the time with which the client asked for the page. -/
theorem a_page_has_no_overlap (execution : DbNodesExecution program store history system)
    (opens : Opens store) {requestId : ReqId} {room : RoomName} {page : Page Nat} {listed : List Booking}
    (got : GotPage (seen history) room requestId page listed) :
    (listed.Pairwise fun booking later => booking.stop ≤ later.start) ∧
      ∀ booking ∈ listed, booking.start < booking.stop ∧ page.after < booking.stop :=
  page_apart (nodes_serves execution opens) got

/-- **A list has no overlap.** A client read all bookings of a room, page by page. Then each booking ends before the
later ones begin, unless it was cancelled: others may cancel and book between two pages. -/
theorem a_list_has_no_overlap (execution : DbNodesExecution program store history system)
    (opens : Opens store) {firstId : ReqId} {room : RoomName} {after : Nat} {listed : List Booking}
    (got : GotAll (seen history) room firstId after listed) :
    listed.Pairwise fun booking later => booking.stop ≤ later.start ∨
      ∃ secret, BookingAsked (seen history) room booking secret ∧
        Cancelled (seen history) room booking.id secret :=
  all_apart (nodes_serves execution opens) got

/-- **Bookings stay.** A client was told that it has the booking, and no `DELETE` has cancelled it. Later a client, the
same or another, began to read all bookings that end after the time `after`. If the booking is one of these, it is in
the list. -/
theorem bookings_stay (execution : DbNodesExecution program store history system)
    (opens : Opens store) {putId firstId : ReqId} {room : RoomName} {booking : Booking} {secret : Bytes}
    {after : Nat} {listed : List Booking} (told : ToldBooked (seen history) putId room booking secret)
    (notCancelled : ¬ Cancelled (seen history) room booking.id secret)
    (isLater : ArrivesAfter (seen history) firstId putId)
    (got : GotAll (seen history) room firstId after listed) (inRange : after < booking.stop) :
    booking ∈ listed :=
  booking_listed (nodes_serves execution opens) told notCancelled got isLater inRange

/-- **What was cancelled is gone.** A client was told that the booking with the ID `id` is cancelled. Then no list that
is begun later has a booking with this ID. -/
theorem cancelled_bookings_are_gone (execution : DbNodesExecution program store history system)
    (opens : Opens store) {cancelId firstId : ReqId} {room : RoomName} {id : BookingId} {sent : Bytes}
    {after : Nat} {listed : List Booking} (told : ToldCancelled (seen history) cancelId room id sent)
    (isLater : ArrivesAfter (seen history) firstId cancelId)
    (got : GotAll (seen history) room firstId after listed) : ∀ booking ∈ listed, booking.id ≠ id := by
  rintro booking mem rfl
  exact cancelled_not_listed (nodes_serves execution opens) told got isLater mem

/-- **Only the secret cancels.** A client was told that it has a booking, which it made with `secret`, and a client was
told that the booking is cancelled, for which it sent `sent`. Then the two fit: they have the same digest. -/
theorem only_the_secret_cancels (execution : DbNodesExecution program store history system)
    (opens : Opens store) {putId cancelId : ReqId} {room : RoomName} {booking : Booking} {secret sent : Bytes}
    (told : ToldBooked (seen history) putId room booking secret)
    (cancelled : ToldCancelled (seen history) cancelId room booking.id sent) : Fits sent secret :=
  cancel_fits (nodes_serves execution opens) told cancelled

/-- **Answers have no secret.** The body of an answer is one of `fixedTexts`, or it says one booking, or a list of
bookings, for which a `PUT` has arrived. A `Booking` is its ID, its times and its name. (The answer to a `HEAD` has no
body.) -/
theorem answers_have_no_secret (execution : DbNodesExecution program store history system)
    (opens : Opens store) {requestId : ReqId} {request : Request} {response : Response}
    (arrived : .req requestId request ∈ seen history) (notHead : request.method ≠ ascii "HEAD")
    (answered : .resp requestId response ∈ seen history) :
    response.body ∈ fixedTexts ∨
      (∃ room booking secret, BookingAsked (seen history) room booking secret ∧
        Says response booking.toJson) ∨
      ∃ room listed, (∀ booking ∈ listed, ∃ secret, BookingAsked (seen history) room booking secret) ∧
        Says response (listJson listed) :=
  answer_is_public (nodes_serves execution opens) arrived notHead answered

/-- **Nothing is made up.** For every booking in a list, a `PUT` of just this booking in this room has arrived. -/
theorem listed_bookings_were_asked (execution : DbNodesExecution program store history system)
    (opens : Opens store) {firstId : ReqId} {room : RoomName} {after : Nat} {listed : List Booking}
    (got : GotAll (seen history) room firstId after listed) {booking : Booking} (mem : booking ∈ listed) :
    ∃ secret, BookingAsked (seen history) room booking secret :=
  all_was_asked (nodes_serves execution opens) got mem

/-- **One ID is one booking.** If clients were told that they have two bookings with the same ID in one room, it is the
same booking, with the same secret. So a client that got no answer can send the `PUT` again. -/
theorem one_id_is_one_booking (execution : DbNodesExecution program store history system)
    (opens : Opens store) {putId otherId : ReqId} {room : RoomName} {booking other : Booking}
    {secret otherSecret : Bytes} (told : ToldBooked (seen history) putId room booking secret)
    (toldOther : ToldBooked (seen history) otherId room other otherSecret) (same : booking.id = other.id) :
    booking = other ∧ Fits secret otherSecret :=
  one_booking (nodes_serves execution opens) told toldOther same

end executions

end Wandler.BookTable
