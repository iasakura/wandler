/-
What clients of the bookings can rely on, for the model (`Wandler/Examples/Booking.lean`).

The first section has the words in which the theorems speak of requests and answers. The theorems are
about every history that the model produces (`Serves`). That the histories of the program are among them
is in `Wandler/Examples/BookingServer.lean`, and `Wandler/Examples/BookingGuarantees.lean` puts the two
together and says what each theorem means.

The proofs go from an answer to the state in which its request acted (`Wandler/App/Moments.lean`,
`Wandler/App/Before.lean`), and use the facts about states of `Wandler/Examples/BookingFacts.lean`. In a run the
lists of a state only grow, and for everything in them a client has asked (`Known`).
-/
module

public import Wandler.App.Before
public import Wandler.App.Pages
public import Wandler.Examples.BookingFacts
public import Wandler.Json.Automation
public import Wandler.Json.Strings

@[expose] public section

noncomputable section

namespace Wandler.Rooms

/-! ## Words for what clients see -/

/-- Clients see `history` in one run of the application, in which no booking was made at first. -/
def Serves (history : List Event) : Prop := Wf history ∧ app.ProducesOnWire history

/-- `PUT /rooms/ROOM/bookings/ID` with a body that describes the booking, and has this secret: see
`bookingOf?`. -/
def IsPut (request : Request) (room : RoomName) (booking : Booking) (secret : Bytes) : Prop :=
  request.method = ascii "PUT" ∧
    request.pathSegments = some [ascii "rooms", room, ascii "bookings", booking.id] ∧
    bookingOf? room booking.id request = some (booking, secret)

/-- `DELETE /rooms/ROOM/bookings/ID` with this secret in the body. -/
def IsCancel (request : Request) (room : RoomName) (id : BookingId) (secret : Bytes) : Prop :=
  request.method = ascii "DELETE" ∧
    request.pathSegments = some [ascii "rooms", room, ascii "bookings", id] ∧ room ≠ [] ∧ id ≠ [] ∧
    secretOf? request = some secret

/-- `GET /rooms/ROOM/bookings?after=N&limit=M`. What it asks for is `pageOf request`. -/
def IsList (request : Request) (room : RoomName) : Prop :=
  request.method = ascii "GET" ∧
    request.pathSegments = some [ascii "rooms", room, ascii "bookings"] ∧ room ≠ []

/-- The answer to the request `requestId`, which is `request`, has the status 200. -/
structure Succeeded (history : List Event) (requestId : ReqId) (request : Request)
    (response : Response) : Prop where
  arrived : .req requestId request ∈ history
  answered : .resp requestId response ∈ history
  ok : response.status = 200

/-- The body of the response is a JSON text, by RFC 8259, and `json` is what it says. -/
def Says (response : Response) (json : Json) : Prop :=
  Json.IsText Json.maxDepth response.body json

/-- A client was told that it has the booking: the answer to its `PUT` with the number `putId`, which had this
secret, is 200. -/
def ToldBooked (history : List Event) (putId : ReqId) (room : RoomName) (booking : Booking)
    (secret : Bytes) : Prop :=
  ∃ (put : Request) (response : Response),
    Succeeded history putId put response ∧ IsPut put room booking secret

/-- A client was told that the booking `id` is cancelled: the answer to its `DELETE` with the number
`cancelId`, which had this secret, is 200. -/
def ToldCancelled (history : List Event) (cancelId : ReqId) (room : RoomName) (id : BookingId)
    (secret : Bytes) : Prop :=
  ∃ (cancel : Request) (response : Response),
    Succeeded history cancelId cancel response ∧ IsCancel cancel room id secret

/-- `sent` cancels a booking that was made with `secret`: the two have the same digest. This holds if they are the same.
That different secrets have different digests is true of SHA-256 as far as anybody knows, and is not assumed. -/
def Fits (sent secret : Bytes) : Prop := Secret.digest sent = Secret.digest secret

/-- `cancelId` is a `DELETE` for the booking `id`, with a secret that fits, and it got no answer that is not 200. So
either a client was told that the booking is cancelled, or the `DELETE` has no answer: it may be under way, or the
connection or the server was lost before the answer. -/
def CancelAccepted (history : List Event) (cancelId : ReqId) (cancel : Request) (room : RoomName)
    (id : BookingId) (secret : Bytes) : Prop :=
  (∃ sent, IsCancel cancel room id sent ∧ Fits sent secret) ∧
    ∀ answer, .resp cancelId answer ∈ history → answer.status = 200

/-- A `DELETE` has arrived that cancels the booking `id`, which was made with `secret`. -/
def Cancelled (history : List Event) (room : RoomName) (id : BookingId) (secret : Bytes) : Prop :=
  ∃ (cancelId : ReqId) (cancel : Request),
    .req cancelId cancel ∈ history ∧ CancelAccepted history cancelId cancel room id secret

/-- A `DELETE` that cancels the booking `id`, which was made with `secret`, had arrived when the answer to the request
`answerId` left. -/
def CancelledBefore (history : List Event) (answerId : ReqId) (room : RoomName) (id : BookingId)
    (secret : Bytes) : Prop :=
  ∃ (cancelId : ReqId) (cancel : Request),
    ArrivedBefore history cancelId cancel answerId ∧ CancelAccepted history cancelId cancel room id secret

/-- A `PUT` of this booking in this room has arrived, with the secret `secret`. -/
def BookingAsked (history : List Event) (room : RoomName) (booking : Booking) (secret : Bytes) : Prop :=
  ∃ (putId : ReqId) (put : Request), .req putId put ∈ history ∧ IsPut put room booking secret

/-- The answers that say nothing of any booking. -/
def fixedTexts : List Bytes :=
  ([.used, .gone, .taken, .cancelled, .missing, .refused, .healthy, .unavailable].map
    fun result : Result => result.response.body) ++
  [badBooking.body, badSecret.body, badPage.body,
    ascii "Bad Request\n", ascii "Not Found\n", ascii "Method Not Allowed\n"]

/-- A client got a page of the bookings of the room, as the answer to the request `requestId`. -/
def GotPage (history : List Event) (room : RoomName) (requestId : ReqId) (page : Page)
    (listed : List Booking) : Prop :=
  ∃ (request : Request) (response : Response),
    Succeeded history requestId request response ∧ IsList request room ∧
      pageOf request = some page ∧ Says response (listJson listed)

/-- A client got all bookings of the room that end after the time `after`, page by page. The first page is the
answer to the request `firstId`. Each other page begins at the end of the last booking of the page before, and
the client asked for it when it had that page. The last page has fewer bookings than it may have. `listed` are
the bookings of all these pages together. -/
def GotAll (history : List Event) (room : RoomName) (firstId : ReqId) (after : Nat)
    (listed : List Booking) : Prop :=
  GotPages history (fun requestId after limit (_ : Unit) listed =>
    GotPage history room requestId ⟨after, limit⟩ listed) Booking.stop firstId after () listed

/-! ## JSON -/

theorem IsName.utf8 {name : Bytes} (isName : IsName name) : Rfc3629.IsUtf8 name := by
  refine Rfc3629.isUtf8_of_ascii (List.all_eq_true.2 fun byte mem => ?_)
  have small : ∀ byte : Byte, Byte.isAlpha byte ∨ Byte.isDigit byte ∨ byte ∈ ascii "-_" →
      byte.toNat < 0x80 := by decide +kernel
  exact decide_eq_true (small byte (isName.2.2 byte mem))

theorem listJson_wellFormed {listed : List Booking}
    (ids : ∀ booking ∈ listed, Rfc3629.IsUtf8 booking.id)
    (names : ∀ booking ∈ listed, Rfc3629.IsUtf8 booking.name) (depth : Nat) :
    (listJson listed).WellFormed (depth + 3) := by
  json_wellFormed [listJson, Booking.toJson]
  all_goals solve_by_elim

theorem booking_wellFormed {booking : Booking} (id : Rfc3629.IsUtf8 booking.id)
    (name : Rfc3629.IsUtf8 booking.name) (depth : Nat) : booking.toJson.WellFormed (depth + 1) := by
  json_wellFormed [Booking.toJson]

theorem int_injective {n m : Int} (same : Json.int n = Json.int m) : n = m :=
  Option.some.inj ((Json.int?_int n).symm.trans ((congrArg Json.int? same).trans (Json.int?_int m)))

theorem Booking.toJson_injective {booking other : Booking} (same : booking.toJson = other.toJson) :
    booking = other := by
  simp only [Booking.toJson, Json.object.injEq, List.cons.injEq, Prod.mk.injEq, Json.string.injEq,
    true_and, and_true] at same
  obtain ⟨id, start, stop, name⟩ := same
  cases booking; cases other
  cases id; cases name; cases Int.ofNat.inj (int_injective start); cases Int.ofNat.inj (int_injective stop)
  rfl

theorem listJson_injective {listed listed' : List Booking} (same : listJson listed = listJson listed') :
    listed = listed' := by
  simp only [listJson, Json.object.injEq, List.cons.injEq, Prod.mk.injEq, Json.array.injEq,
    true_and, and_true] at same
  exact (List.map_inj_right fun _ _ => Booking.toJson_injective).1 same

/-- What a client reads in an answer with a JSON value is this value. -/
theorem says_json {status : Nat} {value : Json} {response : Response} {depth : Nat}
    (body : response.body = (Response.json status value).body) (wellFormed : value.WellFormed depth)
    (fits : depth = Json.maxDepth) : Says response value := by
  subst fits; unfold Says; rw [body]; exact Response.json_read wellFormed

/-! ## What a request does -/

section requests
variable {request : Request} {room : RoomName} {id : BookingId} {booking : Booking} {secret : Bytes}

theorem routes_unambiguous : Unambiguous routes := by
  simp only [Unambiguous, routes, List.pairwise_cons]
  simp [ascii]; decide

/-- A booking that a request describes is as it has to be. -/
theorem valid_of_bookingOf (h : bookingOf? room id request = some (booking, secret)) :
    (Made.mk room booking (Secret.digest secret)).Valid ∧ booking.id = id := by
  unfold bookingOf? at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, isJson, start, -, stop, -, name, isName, _, -, h⟩ := h
  split at h
  · next valid =>
    cases h
    obtain ⟨isRoom, isId, _, _, _, -⟩ := valid
    refine ⟨⟨isRoom, isId, show start.toNat < stop.toNat by omega, show stop.toNat ≤ maxTime by omega,
      Request.utf8_of_get isJson isName⟩, rfl⟩
  · cases h

theorem ne_nil_of_isName {name : Bytes} (isName : IsName name) : name ≠ [] := fun empty => by
  have := isName.1; rw [empty] at this; cases this

theorem procedure_put (isPut : IsPut request room booking secret) :
    routedProcedure routes request = act (.book ⟨room, booking, Secret.digest secret⟩) := by
  obtain ⟨method, path, described⟩ := isPut
  have valid := (valid_of_bookingOf described).1
  have roomNonempty : room ≠ [] := ne_nil_of_isName valid.room
  have nonempty : booking.id ≠ [] := ne_nil_of_isName valid.id
  refine (routedProcedure_only (route := routes[0]'(by simp [routes])) routes_unambiguous path
    (by simp) ?_ ?_).trans ?_
  · simp [routes, Route.matches, Pattern.matches, PatternSegment.matches, method, nonempty, roomNonempty]
  · simp [routes, Route.matches, method, ascii]
  · have values : segmentOf (Pattern.values routes[0].pattern
          [ascii "rooms", room, ascii "bookings", booking.id]) (ascii "room") = room ∧
        segmentOf (Pattern.values routes[0].pattern
          [ascii "rooms", room, ascii "bookings", booking.id]) (ascii "id") = booking.id := by
      simp [routes, Pattern.values, segmentOf, Param.values, ascii]
    simp only [routes, List.getElem_cons_zero] at values ⊢
    rw [values.1, values.2, described]

theorem procedure_cancel (isCancel : IsCancel request room id secret) :
    routedProcedure routes request = act (.cancel room id (Secret.digest secret)) := by
  obtain ⟨method, path, roomNonempty, nonempty, described⟩ := isCancel
  refine (routedProcedure_only (route := routes[1]'(by simp [routes])) routes_unambiguous path
    (by simp) ?_ ?_).trans ?_
  · simp [routes, Route.matches, Pattern.matches, PatternSegment.matches, method, nonempty, roomNonempty]
  · simp [routes, Route.matches, method, ascii]
  · simp only [routes, List.getElem_cons_succ, List.getElem_cons_zero, described]
    simp [Pattern.values, segmentOf, Param.values, ascii]

theorem procedure_list (isList : IsList request room) :
    routedProcedure routes request = match pageOf request with
      | some page => act (.list room page)
      | none => .respond badPage := by
  obtain ⟨method, path, nonempty⟩ := isList
  refine (routedProcedure_only (route := routes[2]'(by simp [routes])) routes_unambiguous path
    (by simp) ?_ ?_).trans ?_
  · simp [routes, Route.matches, Pattern.matches, PatternSegment.matches, method, nonempty]
  · simp [routes, Route.matches, Pattern.matches, PatternSegment.matches, method, ascii]
  · simp only [routes, List.getElem_cons_succ, List.getElem_cons_zero, Pattern.values, segmentOf,
      Param.values]
    cases pageOf request <;> simp

/-- Only a `PUT` of a booking makes it, and only a `DELETE` with its secret cancels it. -/
def Allowed (request : Request) : Action → Prop
  | .book wanted => ∃ secret, IsPut request wanted.room wanted.booking secret ∧
      wanted.digest = Secret.digest secret
  | .cancel room id digest => ∃ secret, IsCancel request room id secret ∧ digest = Secret.digest secret
  | _ => True

theorem matches_booking {segments : List Bytes}
    (h : Pattern.matches [.constant (ascii "rooms"), .named (ascii "room"), .constant (ascii "bookings"),
      .named (ascii "id")] segments) :
    ∃ room id, segments = [ascii "rooms", room, ascii "bookings", id] ∧ room ≠ [] ∧ id ≠ [] ∧
      segmentOf (Pattern.values [.constant (ascii "rooms"), .named (ascii "room"),
        .constant (ascii "bookings"), .named (ascii "id")] segments) (ascii "room") = room ∧
      segmentOf (Pattern.values [.constant (ascii "rooms"), .named (ascii "room"),
        .constant (ascii "bookings"), .named (ascii "id")] segments) (ascii "id") = id := by
  match segments, h with
  | [first, room, third, id], h =>
    simp only [Pattern.matches, PatternSegment.matches, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, room', rfl, id', -⟩ := h
    exact ⟨room, id, rfl, room', id', by simp [Pattern.values, segmentOf, Param.values],
      by simp [Pattern.values, segmentOf, Param.values, ascii]⟩
  | [], h => cases h
  | [_], h => simp [Pattern.matches] at h
  | [_, _], h => simp [Pattern.matches] at h
  | [_, _, _], h => simp [Pattern.matches] at h
  | _ :: _ :: _ :: _ :: _ :: _, h => simp [Pattern.matches] at h

theorem procedure_allowed (request : Request) :
    (routedProcedure routes request).AllActions (Allowed request) := by
  have once {action : Action} (allowed : Allowed request action) :
      (act action).AllActions (Allowed request) := ⟨allowed, fun _ => trivial⟩
  rcases routedProcedure_cases routes request with
    ⟨route, mem, values, ⟨method, segments, path, isMatch, rfl⟩, does⟩ | ⟨response, -, does⟩
  · rw [does]
    simp only [routes, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · obtain ⟨room, id, rfl, -, -, isRoom, isId⟩ := matches_booking isMatch
      dsimp only; rw [isRoom, isId]
      split
      · next booking secret described =>
        cases (valid_of_bookingOf described).2
        exact once ⟨secret, ⟨method, path, described⟩, rfl⟩
      · trivial
    · obtain ⟨room, id, rfl, isRoom', isId', isRoom, isId⟩ := matches_booking isMatch
      dsimp only; rw [isRoom, isId]
      split
      · next secret described => exact once ⟨secret, ⟨method, path, isRoom', isId', described⟩, rfl⟩
      · trivial
    · dsimp only
      split
      · exact once trivial
      · trivial
    · exact once trivial
  · rw [does]; trivial

end requests

/-! ## Runs -/

section runs
variable {trace : List (TraceItem app)} {history : List Event}

/-- What holds of the state after the run `trace`: it is sound, and clients have asked for all that is in it. -/
structure Known (trace : List (TraceItem app)) (state : State) : Prop where
  sound : Sound state
  made : ∀ made ∈ state.made, ∃ (putId : ReqId) (put : Request) (secret : Bytes),
    .req putId put ∈ httpEvents trace ∧ IsPut put made.room made.booking secret ∧
      made.digest = Secret.digest secret
  cancelled : ∀ one ∈ state.cancelled, ∃ made ∈ state.made, (made.room, made.booking.id) = one ∧
    ∃ (cancelId : ReqId) (cancel : Request) (sent : Bytes) (before : State),
      .req cancelId cancel ∈ httpEvents trace ∧ IsCancel cancel made.room made.booking.id sent ∧
      made.digest = Secret.digest sent ∧
      .action cancelId (.cancel made.room made.booking.id made.digest) .cancelled before ∈ trace

theorem Known.more {state : State} (known : Known trace state) (item : TraceItem app) :
    Known (trace ++ [item]) state where
  sound := known.sound
  made made mem := by
    obtain ⟨putId, put, secret, arrived, h⟩ := known.made made mem
    exact ⟨putId, put, secret, by rw [httpEvents_append]; exact List.mem_append_left _ arrived, h⟩
  cancelled one mem := by
    obtain ⟨made, isMade, same, cancelId, cancel, sent, before, arrived, isCancel, isDigest, here⟩ :=
      known.cancelled one mem
    exact ⟨made, isMade, same, cancelId, cancel, sent, before,
      by rw [httpEvents_append]; exact List.mem_append_left _ arrived, isCancel, isDigest,
      List.mem_append_left _ here⟩

theorem of_run {state : State} {pending : app.Pending} (run : app.Run trace state pending) :
    Known trace state := by
  induction trace using snocInduction generalizing state pending with
  | nil =>
    generalize hU : ([] : List (TraceItem app)) = U at run
    cases run with
    | start => exact ⟨.start, nofun, nofun⟩
    | _ => simp at hU
  | snoc trace last ih =>
    obtain ⟨before, _, runBefore, moves⟩ := run.snoc
    have known : Known (trace ++ [last]) before := (ih runBefore).more last
    cases last with
    | http _ => cases moves; exact known
    | environment _ _ => exact moves.2.2.elim
    | action requestId action result _ =>
      obtain ⟨rfl, step⟩ := moves
      obtain ⟨request, arrived, allowed⟩ := App.Run.action_allowed procedure_allowed run
        (requestId := requestId) (List.mem_append_right _ (List.mem_singleton.2 rfl))
      cases step with
      | @book wanted new free =>
        obtain ⟨secret, isPut, isDigest⟩ := allowed
        have valid := (valid_of_bookingOf isPut.2.2).1
        refine ⟨known.sound.book ⟨valid.room, valid.id, valid.length, valid.most, valid.name⟩ new free,
          fun made mem => ?_, fun one mem => ?_⟩
        · rcases List.mem_append.1 mem with mem | mem
          · exact known.made made mem
          · cases List.mem_singleton.1 mem; exact ⟨requestId, request, secret, arrived, isPut, isDigest⟩
        · obtain ⟨made, isMade, h⟩ := known.cancelled one mem
          exact ⟨made, List.mem_append_left _ isMade, h⟩
      | @cancel made isMade stands =>
        obtain ⟨sent, isCancel, isDigest⟩ := allowed
        refine ⟨known.sound.cancel isMade, known.made, fun one mem => ?_⟩
        rcases List.mem_append.1 mem with mem | mem
        · exact known.cancelled one mem
        · cases List.mem_singleton.1 mem
          exact ⟨made, isMade, rfl, requestId, request, sent, _, arrived, isCancel, isDigest,
            List.mem_append_right _ (List.mem_singleton.2 rfl)⟩
      | _ => exact known

theorem not_head {method : Bytes} {request : Request} (same : request.method = method)
    (other : method ≠ ascii "HEAD") : request.method ≠ ascii "HEAD" := same ▸ other

/-- The requests that made the state `state`, as far as clients see: they arrived before the answer to
`answerId` left. -/
structure KnownBefore (history : List Event) (answerId : ReqId) (state : State) : Prop where
  sound : Sound state
  made : ∀ made ∈ state.made, ∃ secret, BookingAsked history made.room made.booking secret ∧
    made.digest = Secret.digest secret
  cancelled : ∀ made ∈ state.made, (made.room, made.booking.id) ∈ state.cancelled →
    ∀ secret, made.digest = Secret.digest secret →
      CancelledBefore history answerId made.room made.booking.id secret

/-- What an answered request has done: its action, in the state `state`, which it left as `after`. -/
theorem acted (explains : app.Explains trace history) {requestId : ReqId} {request : Request}
    {response : Response} {action : Action} (does : routedProcedure routes request = act action)
    (notHead : request.method ≠ ascii "HEAD") (arrived : .req requestId request ∈ history)
    (answered : .resp requestId response ∈ history) :
    ∃ (result : Result) (state after : State) (past rest : List (TraceItem app)),
      trace = past ++ .action requestId action result state :: rest ∧
      Step state action result after ∧ KnownBefore history requestId state ∧ Sound after ∧
      (∃ pending, app.Run past state pending) ∧
      response.status = result.response.status ∧ response.body = result.response.body := by
  obtain ⟨result, state, here, status, body⟩ :=
    explains.acted (respond := Result.response) does arrived notHead answered
  obtain ⟨past, rest, pending, pendingAfter, after, split, run, step, runAfter, before⟩ :=
    explains.before_answer here answered
  have known := of_run run
  refine ⟨result, state, after, past, rest, split, step, ⟨known.sound, fun made mem => ?_,
    fun made mem isCancelled secret isDigest => ?_⟩, (of_run runAfter).sound, ⟨pending, run⟩, status, body⟩
  · obtain ⟨putId, put, secret, mem, isPut, isDigest⟩ := known.made made mem
    exact ⟨secret, ⟨putId, put, (before _ _ mem).arrived, isPut⟩, isDigest⟩
  · obtain ⟨made', mem', same, cancelId, cancel, sent, _, mem'', isCancel, isDigest', here⟩ :=
      known.cancelled _ isCancelled
    simp only [Prod.mk.injEq] at same
    cases known.sound.unique mem' mem same.1 same.2
    refine ⟨cancelId, cancel, before _ _ mem'', ⟨sent, isCancel, isDigest'.symm.trans isDigest⟩,
      fun answer sent => ?_⟩
    exact (explains.answer_of_action (respond := Result.response) (procedure_cancel isCancel)
      (before _ _ mem'').arrived (not_head isCancel.1 (by decide))
      (by rw [split]; exact List.mem_append_left _ here) sent).1

/-- A state comes after all that an action before it has left. -/
theorem before_of_run {past rest : List (TraceItem app)} {requestId : ReqId} {action : Action}
    {result : Result} {state later : State} {pending : app.Pending}
    (run : app.Run (past ++ .action requestId action result state :: rest) later pending) :
    ∃ after, Step state action result after ∧ after.Before later :=
  run.action_follows (A := app) (follows := State.Before) .refl (fun _ _ _ => .trans)
    (fun _ _ _ _ => step_before) (fun _ _ change => change.elim)
    (List.mem_append_right _ List.mem_cons_self)

/-- A request that arrives after the answer to another sees at least what the other has left. -/
theorem in_order (explains : app.Explains trace history) {laterId firstId : ReqId}
    (after : ArrivesAfter history laterId firstId) {firstAction laterAction : Action}
    {firstResult laterResult : Result} {firstState laterState : State}
    (first : .action firstId firstAction firstResult firstState ∈ trace)
    (later : .action laterId laterAction laterResult laterState ∈ trace) :
    ∃ left : State, Step firstState firstAction firstResult left ∧ left.Before laterState :=
  explains.in_order (A := app) (follows := State.Before) .refl (fun _ _ _ => .trans)
    (fun _ _ _ _ => step_before) after first later

/-- There is a state that comes after all that the requests have left. -/
theorem before_last (explains : app.Explains trace history) :
    ∃ last : State, Sound last ∧
      ∀ {requestId : ReqId} {action : Action} {result : Result} {state : State},
        .action requestId action result state ∈ trace →
        ∃ left : State, Step state action result left ∧ left.Before last := by
  obtain ⟨last, pending, run⟩ := explains.run
  exact ⟨last, (of_run run).sound, fun here =>
    run.action_follows (A := app) (follows := State.Before) .refl (fun _ _ _ => .trans)
      (fun _ _ _ _ => step_before) (fun _ _ change => change.elim) here⟩

/-- Behind a booking that a client was told it has: it stood in the state `after` that the request left. -/
theorem acted_put (explains : app.Explains trace history) {putId : ReqId} {room : RoomName}
    {booking : Booking} {secret : Bytes} (told : ToldBooked history putId room booking secret) :
    ∃ (state after : State) (past rest : List (TraceItem app)),
      trace = past ++ .action putId (.book ⟨room, booking, Secret.digest secret⟩) (.booked booking) state :: rest ∧
      Step state (.book ⟨room, booking, Secret.digest secret⟩) (.booked booking) after ∧
      KnownBefore history putId state ∧ Sound after ∧ after.Stands ⟨room, booking, Secret.digest secret⟩ ∧
      ∃ pending, app.Run past state pending := by
  obtain ⟨put, response, succeeded, isPut⟩ := told
  obtain ⟨result, state, after, past, rest, split, step, known, sound, run, status, -⟩ :=
    acted explains (procedure_put isPut) (not_head isPut.1 (by decide)) succeeded.arrived succeeded.answered
  have status := status.symm.trans succeeded.ok
  cases step with
  | book new free =>
    exact ⟨state, _, past, rest, split, .book new free, known, sound,
      stands_of_booked known.sound (.book new free), run⟩
  | bookAgain mem stands =>
    exact ⟨state, _, past, rest, split, .bookAgain mem stands, known, sound, ⟨mem, stands⟩, run⟩
  | _ => cases status

/-- Behind a cancellation that a client was told of. -/
theorem acted_cancel (explains : app.Explains trace history) {cancelId : ReqId} {room : RoomName}
    {id : BookingId} {secret : Bytes} (told : ToldCancelled history cancelId room id secret) :
    ∃ (state : State),
      .action cancelId (.cancel room id (Secret.digest secret)) .cancelled state ∈ trace ∧
      ∀ after, Step state (.cancel room id (Secret.digest secret)) .cancelled after →
        (room, id) ∈ after.cancelled ∧
        ∃ made ∈ after.made, made.room = room ∧ made.booking.id = id ∧ made.digest = Secret.digest secret := by
  obtain ⟨cancel, response, succeeded, isCancel⟩ := told
  obtain ⟨result, state, after, past, rest, split, step, known, sound, run, status, -⟩ :=
    acted explains (procedure_cancel isCancel) (not_head isCancel.1 (by decide)) succeeded.arrived succeeded.answered
  have status := status.symm.trans succeeded.ok
  have isResult : result = .cancelled := by
    generalize Secret.digest secret = digest at step
    cases step with
    | cancel => rfl
    | cancelAgain => rfl
    | _ => cases status
  subst isResult
  refine ⟨state, by rw [split]; exact List.mem_append_right _ List.mem_cons_self, fun after step => ?_⟩
  generalize Secret.digest secret = digest at step
  cases step with
  | cancel mem _ => exact ⟨List.mem_append_right _ (List.mem_singleton.2 rfl), _, mem, rfl, rfl, rfl⟩
  | cancelAgain mem isCancelled => exact ⟨isCancelled, _, mem, rfl, rfl, rfl⟩

/-- Behind a page: the calendar in the state `state`. -/
theorem acted_page (explains : app.Explains trace history) {room : RoomName} {requestId : ReqId}
    {page : Page} {listed : List Booking} (got : GotPage history room requestId page listed) :
    ∃ state : State, .action requestId (.list room page) (.listed listed) state ∈ trace ∧
      KnownBefore history requestId state ∧ listed = page.of (state.calendar room) := by
  obtain ⟨request, response, succeeded, isList, isPage, says⟩ := got
  have does := procedure_list isList
  rw [isPage] at does
  obtain ⟨result, state, after, past, rest, split, step, known, sound, run, status, body⟩ :=
    acted explains does (not_head isList.1 (by decide)) succeeded.arrived succeeded.answered
  have status := status.symm.trans succeeded.ok
  cases step with
  | list =>
    have valid {booking : Booking} (mem : booking ∈ page.of (state.calendar room)) :=
      known.sound.standing_valid (mem_calendar.1 (mem_page mem).1)
    have same := says.unique (says_json body (listJson_wellFormed
      (fun booking mem => (valid mem).2.2.1.utf8) (fun booking mem => (valid mem).2.2.2) 125) rfl)
    cases listJson_injective same
    exact ⟨state, by rw [split]; exact List.mem_append_right _ List.mem_cons_self, known, rfl⟩
  | _ => cases status

end runs

/-! ## Histories -/

section histories
variable {history : List Event} {requestId putId otherId firstId cancelId : ReqId} {room : RoomName}
  {booking other : Booking} {secret secret' sent : Bytes} {after : Nat} {page : Page}
  {listed : List Booking}

/-- A client was told that it has `made`, and then another that it has `made'`, which overlaps it. Then the first
was cancelled in between. -/
theorem cancelled_between {made made' : Made} {told told' : Booking}
    {state state' after' : State} {past between : List (TraceItem app)} {pending : app.Pending}
    (run : app.Run (past ++ .action putId (.book made) (.booked told) state :: between) state' pending)
    (sound : Sound state) (known' : KnownBefore history otherId state')
    (step' : Step state' (.book made') (.booked told') after') (sound' : Sound after')
    (sameRoom : made.room = made'.room) (differ : made ≠ made')
    (overlaps : made.booking.Overlaps made'.booking) (isDigest : made.digest = Secret.digest secret) :
    CancelledBefore history otherId made.room made.booking.id secret := by
  obtain ⟨left, step, before⟩ := before_of_run run
  have mem := before.made (stands_of_booked sound step).1
  have mem' := (step_before step').made mem
  have same : after'.cancelled = state'.cancelled := by cases step' <;> rfl
  refine known'.cancelled made mem (Classical.byContradiction fun stands => ?_) secret isDigest
  exact sound'.apart ⟨mem', same ▸ stands⟩ (stands_of_booked known'.sound step') sameRoom differ overlaps

theorem no_overlap (serves : Serves history) (told : ToldBooked history putId room booking secret)
    (told' : ToldBooked history otherId room other secret') (differ : booking ≠ other)
    (overlaps : booking.Overlaps other) :
    CancelledBefore history otherId room booking.id secret ∨
      CancelledBefore history putId room other.id secret' := by
  obtain ⟨trace, explains⟩ := serves.2.explained serves.1
  obtain ⟨state, after, past, rest, split, step, known, sound, -, _, run⟩ := acted_put explains told
  obtain ⟨state', after', past', rest', split', step', known', sound', -, _, run'⟩ := acted_put explains told'
  have differ : Made.mk room booking (Secret.digest secret) ≠ ⟨room, other, Secret.digest secret'⟩ :=
    fun same => differ (congrArg Made.booking same)
  rcases split_order (split.symm.trans split') with ⟨-, same⟩ | ⟨between, rfl⟩ | ⟨between, rfl⟩
  · simp only [TraceItem.action.injEq, Action.book.injEq] at same
    exact absurd same.2.1 differ
  · exact .inl (cancelled_between run' known.sound known' step' sound' rfl differ overlaps rfl)
  · exact .inr (cancelled_between run known'.sound known step sound rfl differ.symm
      overlaps.symm rfl)

theorem page_apart (serves : Serves history) (got : GotPage history room requestId page listed) :
    (listed.Pairwise fun booking later => booking.stop ≤ later.start) ∧
      ∀ booking ∈ listed, booking.start < booking.stop ∧ page.after < booking.stop := by
  obtain ⟨trace, explains⟩ := serves.2.explained serves.1
  obtain ⟨state, -, known, rfl⟩ := acted_page explains got
  refine ⟨(known.sound.calendar_inOrder room).sublist
    ((List.take_sublist _ _).trans List.filter_sublist), fun booking mem => ?_⟩
  obtain ⟨mem, begins⟩ := mem_page mem
  exact ⟨(known.sound.standing_valid (mem_calendar.1 mem)).1, begins⟩

/-- On a page that begins before the end of a booking that stands then, and that is not full or reaches it, the
booking is. -/
theorem page_has (serves : Serves history) (told : ToldBooked history putId room booking secret)
    (notCancelled : ¬ Cancelled history room booking.id secret)
    (got : GotPage history room requestId page listed) (isLater : ArrivesAfter history requestId putId)
    (begins : page.after < booking.stop)
    (reaches : listed.length < page.limit ∨ ∃ last ∈ listed, ¬ last.stop < booking.stop) :
    booking ∈ listed := by
  obtain ⟨trace, explains⟩ := serves.2.explained serves.1
  obtain ⟨state, after, past, rest, split, -, known, -⟩ := acted_put explains told
  obtain ⟨state', here', known', rfl⟩ := acted_page explains got
  obtain ⟨left, step, before⟩ := in_order explains isLater
    (by rw [split]; exact List.mem_append_right _ List.mem_cons_self) here'
  have mem := before.made (stands_of_booked known.sound step).1
  refine known'.sound.mem_page_of (mem_standing.2 ⟨_, ⟨mem, fun isCancelled => notCancelled ?_⟩, rfl, rfl⟩)
    begins reaches
  obtain ⟨cancelId, cancel, arrived, h⟩ := known'.cancelled _ mem isCancelled secret rfl
  exact ⟨cancelId, cancel, arrived.arrived, h⟩

theorem booking_listed (serves : Serves history) (told : ToldBooked history putId room booking secret)
    (notCancelled : ¬ Cancelled history room booking.id secret)
    (got : GotAll history room firstId after listed) (isLater : ArrivesAfter history firstId putId)
    (inRange : after < booking.stop) : booking ∈ listed := by
  obtain ⟨_, mem, rfl⟩ := GotPages.has (less := fun n m : Nat => n < m) (Wanted := fun item => item = booking)
    (key := booking.stop) serves.1
    (fun got isLater begins reaches =>
      ⟨booking, page_has serves told notCancelled got isLater begins reaches, rfl⟩) got isLater inRange
  exact mem

theorem page_was_asked (serves : Serves history) (got : GotPage history room requestId page listed)
    (mem : booking ∈ listed) : ∃ secret, BookingAsked history room booking secret := by
  obtain ⟨trace, explains⟩ := serves.2.explained serves.1
  obtain ⟨state, -, known, rfl⟩ := acted_page explains got
  obtain ⟨made, stands, rfl, rfl⟩ := mem_standing.1 (mem_calendar.1 (mem_page mem).1)
  obtain ⟨secret, asked, -⟩ := known.made made stands.1
  exact ⟨secret, asked⟩

/-- Each booking of a list that was read page by page is on one of its pages. -/
theorem on_a_page (wf : Wf history) (got : GotAll history room firstId after listed) :
    ∀ booking ∈ listed, ∃ requestId page items, (requestId = firstId ∨ ArrivesAfter history requestId firstId) ∧
      GotPage history room requestId page items ∧ booking ∈ items := by
  unfold GotAll at got
  generalize () = info at got
  induction got with
  | last got _ => exact fun booking mem => ⟨_, _, _, .inl rfl, got, mem⟩
  | next got isNext _ ih =>
    intro booking mem
    rcases List.mem_append.1 mem with mem | mem
    · exact ⟨_, _, _, .inl rfl, got, mem⟩
    · obtain ⟨requestId, page, items, later, got, mem⟩ := ih booking mem
      refine ⟨requestId, page, items, .inr ?_, got, mem⟩
      rcases later with rfl | later
      · exact isNext
      · exact later.trans wf isNext

theorem all_was_asked (serves : Serves history) (got : GotAll history room firstId after listed)
    (mem : booking ∈ listed) : ∃ secret, BookingAsked history room booking secret := by
  obtain ⟨_, _, _, -, got, mem⟩ := on_a_page serves.1 got booking mem
  exact page_was_asked serves got mem

/-- A booking on a page, and one on the same or a later page that ends later. -/
theorem later_page {items items' : List Booking} {page' : Page} (serves : Serves history)
    (got : GotPage history room requestId page items) (mem : booking ∈ items)
    (got' : GotPage history room otherId page' items') (mem' : other ∈ items')
    (isLater : ArrivesAfter history otherId requestId) (order : booking.stop < other.stop) :
    booking.stop ≤ other.start ∨
      ∃ secret, BookingAsked history room booking secret ∧ Cancelled history room booking.id secret := by
  obtain ⟨trace, explains⟩ := serves.2.explained serves.1
  obtain ⟨state, here, known, rfl⟩ := acted_page explains got
  obtain ⟨state', here', known', rfl⟩ := acted_page explains got'
  obtain ⟨left, step, before⟩ := in_order explains isLater here here'
  obtain ⟨made, stands, rfl, rfl⟩ := mem_standing.1 (mem_calendar.1 (mem_page mem).1)
  have isMade := ((step_before step).trans before).made stands.1
  by_cases isCancelled : (made.room, made.booking.id) ∈ state'.cancelled
  · right
    obtain ⟨secret, asked, isDigest⟩ := known.made made stands.1
    obtain ⟨cancelId, cancel, arrived, h⟩ := known'.cancelled made isMade isCancelled secret isDigest
    exact ⟨secret, asked, cancelId, cancel, arrived.arrived, h⟩
  · left
    have standing := mem_standing.2 ⟨made, ⟨isMade, isCancelled⟩, rfl, rfl⟩
    have standing' := mem_calendar.1 (mem_page mem').1
    have apart := known'.sound.standing_apart standing standing' fun same => by
      rw [same] at order; omega
    have length := (known'.sound.standing_valid standing).1
    have length' := (known'.sound.standing_valid standing').1
    rw [overlaps_iff length length'] at apart
    omega

theorem all_apart (serves : Serves history) (got : GotAll history room firstId after listed) :
    listed.Pairwise fun booking later => booking.stop ≤ later.start ∨
      ∃ secret, BookingAsked history room booking secret ∧ Cancelled history room booking.id secret := by
  have stops {firstId : ReqId} {after : Nat} {listed : List Booking}
      (got : GotAll history room firstId after listed) := GotPages.in_order
    (less := fun n m : Nat => n < m) Nat.lt_trans (fun got => by
      obtain ⟨order, each⟩ := page_apart serves got
      exact ⟨order.imp_of_mem fun _ mem' order => by have := (each _ mem').1; omega,
        fun booking mem => (each booking mem).2⟩) got
  unfold GotAll at got
  generalize () = info at got
  induction got with
  | last got _ => exact (page_apart serves got).1.imp .inl
  | @next firstId nextId _ _ _ _ items rest lastItem got isNext got' ih =>
    refine List.pairwise_append.2 ⟨(page_apart serves got).1.imp .inl, ih, fun booking mem later mem' => ?_⟩
    have inOrder := stops (.next (before := ()) got isNext got')
    have order := (List.pairwise_append.1 inOrder.1).2.2 booking mem later mem'
    obtain ⟨_, _, _, isLater, page, mem'⟩ := on_a_page serves.1 got' later mem'
    refine later_page serves got mem page mem' ?_ order
    rcases isLater with rfl | isLater
    · exact isNext
    · exact isLater.trans serves.1 isNext

theorem cancelled_not_listed (serves : Serves history) (told : ToldCancelled history cancelId room booking.id sent)
    (got : GotAll history room firstId after listed) (isLater : ArrivesAfter history firstId cancelId) :
    booking ∉ listed := by
  intro mem
  obtain ⟨requestId, _, _, isLater', got, mem⟩ := on_a_page serves.1 got booking mem
  have isLater : ArrivesAfter history requestId cancelId := by
    rcases isLater' with rfl | isLater'
    · exact isLater
    · exact isLater'.trans serves.1 isLater
  obtain ⟨trace, explains⟩ := serves.2.explained serves.1
  obtain ⟨state, here, isCancelled⟩ := acted_cancel explains told
  obtain ⟨state', here', -, rfl⟩ := acted_page explains got
  obtain ⟨left, step, before⟩ := in_order explains isLater here here'
  obtain ⟨made, stands, rfl, rfl⟩ := mem_standing.1 (mem_calendar.1 (mem_page mem).1)
  exact stands.2 (before.cancelled (isCancelled _ step).1)

theorem one_booking (serves : Serves history) (told : ToldBooked history putId room booking secret)
    (told' : ToldBooked history otherId room other secret') (same : booking.id = other.id) :
    booking = other ∧ Fits secret secret' := by
  obtain ⟨trace, explains⟩ := serves.2.explained serves.1
  obtain ⟨last, sound, beforeLast⟩ := before_last explains
  obtain ⟨state, _, past, rest, split, -, known, -⟩ := acted_put explains told
  obtain ⟨state', _, past', rest', split', -, known', -⟩ := acted_put explains told'
  obtain ⟨_, step, before⟩ := beforeLast (by rw [split]; exact List.mem_append_right _ List.mem_cons_self)
  obtain ⟨_, step', before'⟩ := beforeLast (by rw [split']; exact List.mem_append_right _ List.mem_cons_self)
  have same := sound.unique (before.made (stands_of_booked known.sound step).1)
    (before'.made (stands_of_booked known'.sound step').1) rfl same
  simp only [Made.mk.injEq] at same
  exact same.2

theorem cancel_fits (serves : Serves history) (told : ToldBooked history putId room booking secret)
    (cancelled : ToldCancelled history cancelId room booking.id sent) : Fits sent secret := by
  obtain ⟨trace, explains⟩ := serves.2.explained serves.1
  obtain ⟨last, sound, beforeLast⟩ := before_last explains
  obtain ⟨state, _, past, rest, split, -, known, -⟩ := acted_put explains told
  obtain ⟨state', here', isCancelled⟩ := acted_cancel explains cancelled
  obtain ⟨_, step, before⟩ := beforeLast (by rw [split]; exact List.mem_append_right _ List.mem_cons_self)
  obtain ⟨_, step', before'⟩ := beforeLast here'
  obtain ⟨-, made, isMade, isRoom, isId, isDigest⟩ := isCancelled _ step'
  have same := sound.unique (before'.made isMade) (before.made (stands_of_booked known.sound step).1)
    isRoom isId
  unfold Fits
  rw [← isDigest, same]

theorem answer_is_public (serves : Serves history) {request : Request} {response : Response}
    (arrived : .req requestId request ∈ history) (notHead : request.method ≠ ascii "HEAD")
    (answered : .resp requestId response ∈ history) :
    response.body ∈ fixedTexts ∨
      (∃ room booking secret, BookingAsked history room booking secret ∧ Says response booking.toJson) ∨
      ∃ room listed, (∀ booking ∈ listed, ∃ secret, BookingAsked history room booking secret) ∧
        Says response (listJson listed) := by
  obtain ⟨trace, explains⟩ := serves.2.explained serves.1
  have fixed {always : Response} (isFixed : always.body ∈ fixedTexts)
      (does : routedProcedure routes request = .respond always) : response.body ∈ fixedTexts := by
    rw [(explains.responded does arrived notHead answered).2]; exact isFixed
  have texts (result : Result) (no : match result with | .booked _ => False | .listed _ => False | _ => True) :
      result.response.body ∈ fixedTexts := by
    cases result <;> first | exact no.elim | simp [fixedTexts]
  have done {action : Action} (does : routedProcedure routes request = act action) :
      response.body ∈ fixedTexts ∨
        (∃ room booking secret, BookingAsked history room booking secret ∧ Says response booking.toJson) ∨
        ∃ room listed, (∀ booking ∈ listed, ∃ secret, BookingAsked history room booking secret) ∧
          Says response (listJson listed) := by
    obtain ⟨result, state, after, past, rest, split, step, known, -, -, -, body⟩ :=
      acted explains does notHead arrived answered
    have booked {wanted : Made} (isBook : action = .book wanted)
        (isBooked : result = .booked wanted.booking) :
        ∃ room booking secret, BookingAsked history room booking secret ∧ Says response booking.toJson := by
      subst isBook isBooked
      obtain ⟨_, _, run⟩ := explains.run
      obtain ⟨put, isArrived, secret, isPut, -⟩ := App.Run.action_allowed procedure_allowed run
        (requestId := requestId) (by rw [split]; exact List.mem_append_right _ List.mem_cons_self)
      have valid := (valid_of_bookingOf isPut.2.2).1
      exact ⟨_, _, secret, ⟨requestId, put, explains.arrived_iff.2 isArrived, isPut⟩,
        says_json body (booking_wellFormed valid.id.utf8 valid.name 127) rfl⟩
    cases step with
    | book => exact .inr (.inl (booked rfl rfl))
    | bookAgain => exact .inr (.inl (booked rfl rfl))
    | @list room page =>
      have valid {booking : Booking} (mem : booking ∈ page.of (state.calendar room)) :=
        known.sound.standing_valid (mem_calendar.1 (mem_page mem).1)
      refine .inr (.inr ⟨room, _, fun booking mem => ?_, says_json body (listJson_wellFormed
        (fun booking mem => (valid mem).2.2.1.utf8) (fun booking mem => (valid mem).2.2.2) 125) rfl⟩)
      obtain ⟨made, stands, rfl, rfl⟩ := mem_standing.1 (mem_calendar.1 (mem_page mem).1)
      obtain ⟨secret, asked, -⟩ := known.made made stands.1
      exact ⟨secret, asked⟩
    | _ => rw [body]; exact .inl (texts _ trivial)
  rcases routedProcedure_cases routes request with ⟨route, mem, values, -, does⟩ | ⟨always, isMux, does⟩
  · simp only [routes, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · dsimp only at does
      split at does
      · exact done does
      · exact .inl (fixed (by simp [fixedTexts]) does)
    · dsimp only at does
      split at does
      · exact done does
      · exact .inl (fixed (by simp [fixedTexts]) does)
    · dsimp only at does
      split at does
      · exact done does
      · exact .inl (fixed (by simp [fixedTexts]) does)
    · exact done does
  · refine .inl (fixed ?_ does)
    simp only [IsMuxResponse, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at isMux
    rcases isMux with ⟨-, same⟩ | ⟨-, same⟩ | ⟨-, same⟩ <;> rw [same] <;> simp [fixedTexts]

end histories

end Wandler.Rooms
