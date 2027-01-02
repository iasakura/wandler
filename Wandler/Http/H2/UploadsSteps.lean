/-
A server that hands a request to a handler before it is complete.

From then on, the server need not know how much of the request has arrived to do what it has to do
on the connection: it may send the response at any time. So its view of the connection is the state
of the history (`Uploading`) with such a request complete (`ClientSide.Handed`). In this view, what
the client still sends on the stream is discarded, as after END_STREAM.

* `receiveRaw_handed`, `receiveFrames_handed`, `Reading.receive_handed`: what the client sends does
  the same to both. Only the messages of the handed streams are missing in the view of the server.
* `Uploading.sendRaw_handed`: what the server may send by its view, it may send. It shows the same
  parts, as the events that `partEvents` says.
-/
module

public import Wandler.Http.H2.Serial
public import Wandler.Http.H2.UploadsFacts

@[expose] public section

namespace Wandler.H2

variable {Table : Type} {limits : Limits} {hpack : Compression}

/-! ## The view of the server -/

/-- What may have become of a request with the method `method` that the server has handed to a
handler before it was complete. -/
def RequestState.Goes (limits : Limits) (method : Bytes) : RequestState → Prop
  | .started fields content => ∃ r, Begins limits fields content r ∧ r.method = method
  | .ended its => its = method
  | .refused | .failed => True

/-- `handed stream` is the method of the request on the stream, if the server has handed it to a
handler before it was complete. `seen` is the client's side `now` with these requests complete. -/
structure ClientSide.Handed (limits : Limits) (handed : Nat → Option Bytes)
    (now seen : ClientSide Table) : Prop where
  same : seen = { now with requests := seen.requests }
  others : ∀ stream, handed stream = none → seen.requests stream = now.requests stream
  opened : ∀ stream method, handed stream = some method → ¬ now.Idle stream
  ended : ∀ stream method, handed stream = some method →
    seen.requests stream = some (.ended method)
  goes : ∀ stream method, handed stream = some method →
    ∃ request, now.requests stream = some request ∧ request.Goes limits method

variable {handed : Nat → Option Bytes}

/-- At first, the server has handed nothing. -/
theorem ClientSide.Handed.refl (client : ClientSide Table) :
    client.Handed limits (fun _ => none) client where
  same := rfl
  others _ _ := rfl
  opened _ _ h := by cases h
  ended _ _ h := by cases h
  goes _ _ h := by cases h

/-- The server hands a request to a handler. -/
theorem ClientSide.Handed.hand {now seen : ClientSide Table} (h : now.Handed limits handed seen)
    {stream : Nat} {fields : List Field} {content : Bytes} {r : Request}
    (opened : ¬ now.Idle stream) (isStarted : now.requests stream = some (.started fields content))
    (begins : Begins limits fields content r) :
    now.Handed limits (fun other => if other = stream then some r.method else handed other)
      (seen.setRequest stream (.ended r.method)) where
  same := by
    unfold ClientSide.setRequest
    conv => lhs; rw [h.same]
  others other isNone := by
    by_cases is : other = stream
    · simp [is] at isNone
    · rw [ite_eq_right is] at isNone
      rw [requests_setRequest_ne _ _ is]; exact h.others other isNone
  opened other method isSome := by
    by_cases is : other = stream
    · rw [is]; exact opened
    · rw [ite_eq_right is] at isSome; exact h.opened other method isSome
  ended other method isSome := by
    by_cases is : other = stream
    · rw [ite_eq_left is] at isSome; cases isSome
      rw [is, requests_setRequest]
    · rw [ite_eq_right is] at isSome
      rw [requests_setRequest_ne _ _ is]; exact h.ended other method isSome
  goes other method isSome := by
    by_cases is : other = stream
    · rw [ite_eq_left is] at isSome; cases isSome
      rw [is]; exact ⟨_, isStarted, r, begins, rfl⟩
    · rw [ite_eq_right is] at isSome; exact h.goes other method isSome

/-- Both sides change in the same way, and the change is about a stream that is not handed, or
about none. -/
theorem ClientSide.Handed.both {now seen now' seen' : ClientSide Table}
    (h : now.Handed limits handed seen) {stream : Nat} {request : RequestState}
    (notHanded : handed stream = none) (same : seen' = { now' with requests := seen'.requests })
    (last : now.lastStream ≤ now'.lastStream)
    (isNow : now'.requests = fun other =>
      if other = stream then some request else now.requests other)
    (isSeen : seen'.requests = fun other =>
      if other = stream then some request else seen.requests other) :
    now'.Handed limits handed seen' where
  same := same
  others other isNone := by
    rw [isNow, isSeen]
    dsimp only
    rw [h.others other isNone]
  opened other method isSome := by
    obtain ⟨client, below⟩ := not_idle_iff.1 (h.opened other method isSome)
    exact not_idle_iff.2 ⟨client, fun above => below (Nat.lt_of_le_of_lt last above)⟩
  ended other method isSome := by
    have ne : other ≠ stream := fun is => by rw [is, notHanded] at isSome; cases isSome
    rw [isSeen]
    dsimp only
    rw [ite_eq_right ne]; exact h.ended other method isSome
  goes other method isSome := by
    have ne : other ≠ stream := fun is => by rw [is, notHanded] at isSome; cases isSome
    rw [isNow]
    dsimp only
    rw [ite_eq_right ne]; exact h.goes other method isSome

/-- More of a handed request has arrived, or it has ended. -/
theorem ClientSide.Handed.one {now seen now' seen' : ClientSide Table}
    (h : now.Handed limits handed seen) {stream : Nat} {method : Bytes} {request : RequestState}
    (isHanded : handed stream = some method) (goes : request.Goes limits method)
    (same : seen' = { now' with requests := seen'.requests })
    (last : now'.lastStream = now.lastStream)
    (isNow : now'.requests = fun other =>
      if other = stream then some request else now.requests other)
    (isSeen : seen'.requests = seen.requests) :
    now'.Handed limits handed seen' where
  same := same
  others other isNone := by
    have ne : other ≠ stream := fun is => by rw [is, isHanded] at isNone; cases isNone
    rw [isNow, isSeen]
    dsimp only
    rw [ite_eq_right ne]; exact h.others other isNone
  opened other method isSome := by
    obtain ⟨client, below⟩ := not_idle_iff.1 (h.opened other method isSome)
    exact not_idle_iff.2 ⟨client, by rw [last]; exact below⟩
  ended other method isSome := by rw [isSeen]; exact h.ended other method isSome
  goes other method' isSome := by
    rw [isNow]
    dsimp only
    by_cases is : other = stream
    · rw [is, isHanded] at isSome; cases isSome
      rw [ite_eq_left is]; exact ⟨_, rfl, goes⟩
    · rw [ite_eq_right is]; exact h.goes other method' isSome

/-- Both sides change in the same way, and no request changes. -/
theorem ClientSide.Handed.none {now seen now' seen' : ClientSide Table}
    (h : now.Handed limits handed seen) (same : seen' = { now' with requests := seen'.requests })
    (last : now'.lastStream = now.lastStream) (isNow : now'.requests = now.requests)
    (isSeen : seen'.requests = seen.requests) : now'.Handed limits handed seen' where
  same := same
  others other isNone := by rw [isNow, isSeen]; exact h.others other isNone
  opened other method isSome := by
    obtain ⟨client, below⟩ := not_idle_iff.1 (h.opened other method isSome)
    exact not_idle_iff.2 ⟨client, by rw [last]; exact below⟩
  ended other method isSome := by rw [isSeen]; exact h.ended other method isSome
  goes other method isSome := by rw [isNow]; exact h.goes other method isSome

/-! ## What the client sends -/

/-- The messages that the server does not take for the rest of a handed request. -/
def notHanded (handed : Nat → Option Bytes) (arrived : Option (Nat × Except Refusal Request)) :
    Option (Nat × Except Refusal Request) :=
  arrived.filter fun message => (handed message.1).isNone

/-- What a piece of the client does to the history and to the view of the server. -/
def SameOutcome (limits : Limits) (handed : Nat → Option Bytes) :
    (now seen : Outcome Table) → Prop
  | .error code, .error code' => code = code'
  | .next now arrived, .next seen arrived' =>
    now.Handed limits handed seen ∧ arrived' = notHanded handed arrived
  | _, _ => False

theorem notHanded_hears {server : ServerSide Table} {stream : Nat}
    {request : Except Refusal Request} (isNone : handed stream = none) :
    notHanded handed (server.hears stream request) = server.hears stream request := by
  unfold ServerSide.hears notHanded
  split
  · rfl
  · simp [Option.filter, isNone]

theorem notHanded_hears_handed {server : ServerSide Table} {stream : Nat} {method : Bytes}
    {request : Except Refusal Request} (isSome : handed stream = some method) :
    notHanded handed (server.hears stream request) = none := by
  unfold ServerSide.hears notHanded
  split
  · rfl
  · simp [Option.filter, isSome]

/-- A request that has begun, and is complete, has the method with which it has begun. -/
theorem goes_arrival {fields : List Field} {content more : Bytes} {r : Request}
    (begins : Begins limits fields content r) :
    (RequestState.arrived (arrival limits fields more)).Goes limits r.method := by
  cases isArrival : arrival limits fields more with
  | error why => exact trivial
  | ok whole =>
    have arrives : Arrives limits fields more (.ok whole) := arrives_iff.2 isArrival.symm
    have same := (begins_of_arrives arrives content).unique begins
    exact show whole.method = r.method by rw [← same]

theorem receive_handed {now seen : ClientSide hpack.Table} (h : now.Handed limits handed seen)
    (server : ServerSide hpack.Table) (piece : Piece) :
    SameOutcome limits handed (receive limits hpack { client := now, server } piece)
      (receive limits hpack { client := seen, server } piece) := by
  obtain ⟨requests, isRequests⟩ : ∃ requests, seen.requests = requests := ⟨_, rfl⟩
  have same := h.same
  rw [isRequests] at same
  subst same
  have idle : ∀ stream, ClientSide.Idle { now with requests } stream ↔ now.Idle stream :=
    fun _ => Iff.rfl
  unfold receive
  dsimp only
  split
  · exact rfl
  · cases piece with
    | block stream endStream block =>
      unfold receiveBlock
      dsimp only
      cases decode hpack now.decoder block with
      | none => exact rfl
      | some result =>
        obtain ⟨fields, decoder⟩ := result
        dsimp only
        split
        · exact rfl
        · next client =>
          split
          · next above =>
            have isNone : handed stream = none := by
              cases isHanded : handed stream with
              | none => rfl
              | some method =>
                exact absurd above (not_idle_iff.1 (h.opened stream method isHanded)).2
            split
            · exact ⟨h.both isNone rfl (Nat.le_of_lt above) rfl rfl, (notHanded_hears isNone).symm⟩
            · split
              · exact ⟨h.both isNone rfl (Nat.le_of_lt above) rfl rfl,
                  (notHanded_hears isNone).symm⟩
              · exact ⟨h.both isNone rfl (Nat.le_of_lt above) rfl rfl, rfl⟩
          · next below =>
            cases isHanded : handed stream with
            | none =>
              have others := h.others stream isHanded
              dsimp only at others
              rw [others]
              split
              · exact rfl
              · split
                · exact ⟨h.both isHanded rfl (Nat.le_refl _) rfl rfl,
                    (notHanded_hears isHanded).symm⟩
                · exact ⟨h.both isHanded rfl (Nat.le_refl _) rfl rfl,
                    (notHanded_hears isHanded).symm⟩
              · exact ⟨h.none rfl rfl rfl rfl, rfl⟩
            | some method =>
              have isEnded := h.ended stream method isHanded
              dsimp only at isEnded
              obtain ⟨request, isRequest, goes⟩ := h.goes stream method isHanded
              rw [isEnded, isRequest]
              cases request with
              | started requestFields content =>
                obtain ⟨r, begins, rfl⟩ := goes
                dsimp only
                split
                · refine ⟨h.one isHanded ?_ rfl rfl rfl rfl, (notHanded_hears_handed isHanded).symm⟩
                  unfold withTrailer
                  split
                  · exact trivial
                  · split
                    · exact goes_arrival begins
                    · exact trivial
                · exact ⟨h.one (request := .refused) isHanded trivial rfl rfl rfl rfl,
                    (notHanded_hears_handed isHanded).symm⟩
              | _ => exact ⟨h.none rfl rfl rfl rfl, rfl⟩
    | frame frame =>
      unfold receiveFrame
      dsimp only
      cases frame with
      | data stream endStream data padding =>
        dsimp only
        unfold receiveData
        by_cases isIdle : now.Idle stream
        · rw [ite_eq_left isIdle, ite_eq_left ((idle stream).2 isIdle)]; exact rfl
        rw [ite_eq_right isIdle, ite_eq_right fun seenIdle => isIdle ((idle stream).1 seenIdle)]
        dsimp only
        cases isHanded : handed stream with
        | none =>
          have others := h.others stream isHanded
          dsimp only at others
          rw [others]
          split
          · split
            · exact ⟨h.both isHanded rfl (Nat.le_refl _) rfl rfl,
                (notHanded_hears isHanded).symm⟩
            · split
              · exact ⟨h.both isHanded rfl (Nat.le_refl _) rfl rfl,
                  (notHanded_hears isHanded).symm⟩
              · exact ⟨h.both isHanded rfl (Nat.le_refl _) rfl rfl, rfl⟩
          · exact ⟨h.none rfl rfl rfl rfl, rfl⟩
        | some method =>
          have isEnded := h.ended stream method isHanded
          dsimp only at isEnded
          obtain ⟨request, isRequest, goes⟩ := h.goes stream method isHanded
          rw [isEnded, isRequest]
          cases request with
          | started requestFields content =>
            obtain ⟨r, begins, rfl⟩ := goes
            dsimp only
            split
            · exact ⟨h.one isHanded (goes_arrival begins) rfl rfl rfl rfl,
                (notHanded_hears_handed isHanded).symm⟩
            · split
              · exact ⟨h.one (request := .refused) isHanded trivial rfl rfl rfl rfl,
                  (notHanded_hears_handed isHanded).symm⟩
              · exact ⟨h.one (request := .started requestFields (content ++ data)) isHanded
                  ⟨_, begins.more _, rfl⟩ rfl rfl rfl rfl, rfl⟩
          | _ => exact ⟨h.none rfl rfl rfl rfl, rfl⟩
      | rstStream stream code =>
        dsimp only
        unfold receiveReset
        by_cases isIdle : now.Idle stream
        · rw [ite_eq_left isIdle, ite_eq_left ((idle stream).2 isIdle)]; exact rfl
        rw [ite_eq_right isIdle, ite_eq_right fun seenIdle => isIdle ((idle stream).1 seenIdle)]
        dsimp only
        cases isHanded : handed stream with
        | none =>
          have others := h.others stream isHanded
          dsimp only at others
          rw [others]
          split
          · exact ⟨h.both isHanded rfl (Nat.le_refl _) rfl rfl, rfl⟩
          · exact ⟨h, rfl⟩
        | some method =>
          have isEnded := h.ended stream method isHanded
          dsimp only at isEnded
          obtain ⟨request, isRequest, goes⟩ := h.goes stream method isHanded
          rw [isEnded, isRequest]
          cases request with
          | started requestFields content =>
            exact ⟨h.one (request := .failed) isHanded trivial rfl rfl rfl rfl, rfl⟩
          | _ => exact ⟨h, rfl⟩
      | settings settings =>
        dsimp only
        unfold receiveSettings
        dsimp only
        split
        · exact rfl
        · exact ⟨h.none rfl rfl rfl rfl, rfl⟩
      | windowUpdate stream increment =>
        dsimp only
        unfold receiveWindowUpdate
        split
        · exact ⟨h.none rfl rfl rfl rfl, rfl⟩
        · by_cases isIdle : now.Idle stream
          · rw [ite_eq_left isIdle, ite_eq_left ((idle stream).2 isIdle)]; exact rfl
          rw [ite_eq_right isIdle, ite_eq_right fun seenIdle => isIdle ((idle stream).1 seenIdle)]
          exact ⟨h.none rfl rfl rfl rfl, rfl⟩
      | ping ack data =>
        dsimp only
        split
        · exact ⟨h, rfl⟩
        · exact ⟨h.none rfl rfl rfl rfl, rfl⟩
      | settingsAck => exact ⟨h, rfl⟩
      | goaway => exact ⟨h, rfl⟩
      | priority => exact ⟨h, rfl⟩
      | unknown => exact ⟨h, rfl⟩
      | pushPromise => exact rfl
      | headers => exact rfl
      | continuation => exact rfl

/-- `seen` is the reading `now` with the requests complete that the server has handed to
handlers. -/
structure Reading.Handed (limits : Limits) (handed : Nat → Option Bytes)
    (now seen : Reading Table) : Prop where
  same : seen = { now with state := { now.state with client := seen.state.client } }
  client : now.state.client.Handed limits handed seen.state.client

theorem ClientSide.Handed.failStream {now seen : ClientSide Table}
    (h : now.Handed limits handed seen) (stream : Nat) :
    (now.failStream stream).Handed limits handed (seen.failStream stream) := by
  obtain ⟨requests, isRequests⟩ : ∃ requests, seen.requests = requests := ⟨_, rfl⟩
  have same := h.same
  rw [isRequests] at same
  subst same
  unfold ClientSide.failStream
  dsimp only
  cases isHanded : handed stream with
  | none =>
    have others := h.others stream isHanded
    dsimp only at others
    rw [others]
    split
    · exact h.both isHanded rfl (Nat.le_refl _) rfl rfl
    · exact h
  | some method =>
    have isEnded := h.ended stream method isHanded
    dsimp only at isEnded
    obtain ⟨request, isRequest, goes⟩ := h.goes stream method isHanded
    rw [isEnded, isRequest]
    cases request with
    | started requestFields content =>
      exact h.one (request := .failed) isHanded trivial rfl rfl rfl rfl
    | _ => exact h

theorem Reading.Handed.streamError {now seen : Reading Table} (h : now.Handed limits handed seen)
    (stream : Nat) : (now.streamError stream).Handed limits handed (seen.streamError stream) := by
  obtain ⟨client, isClient⟩ : ∃ client, seen.state.client = client := ⟨_, rfl⟩
  obtain ⟨same, isHanded⟩ := h
  rw [isClient] at same isHanded
  subst same
  unfold Reading.streamError
  dsimp only
  split
  · exact ⟨rfl, isHanded⟩
  · exact ⟨rfl, isHanded.failStream stream⟩

/-- A frame of the client does the same to the history and to the view of the server. -/
theorem receiveRaw_handed {now seen : Reading hpack.Table} (h : now.Handed limits handed seen)
    (raw : RawFrame) :
    (receiveRaw limits hpack now raw).1.Handed limits handed (receiveRaw limits hpack seen raw).1 ∧
      (receiveRaw limits hpack seen raw).2 =
        notHanded handed (receiveRaw limits hpack now raw).2 := by
  have error := h.streamError
  obtain ⟨client, isClient⟩ : ∃ client, seen.state.client = client := ⟨_, rfl⟩
  obtain ⟨same, isHanded⟩ := h
  rw [isClient] at same isHanded
  subst same
  unfold receiveRaw
  dsimp only
  split
  · split
    · exact ⟨⟨rfl, isHanded⟩, rfl⟩
    · exact ⟨error _, rfl⟩
  · split
    · exact ⟨⟨rfl, isHanded⟩, rfl⟩
    · exact ⟨error _, rfl⟩
    · split
      · exact ⟨⟨rfl, isHanded⟩, rfl⟩
      · exact ⟨⟨rfl, isHanded⟩, rfl⟩
      · next receiving piece _ =>
        have outcome := receive_handed (hpack := hpack) isHanded now.state.server piece
        cases one : receive limits hpack { client := now.state.client, server := now.state.server }
            piece <;>
          cases two : receive limits hpack { client, server := now.state.server } piece <;>
          rw [one, two] at outcome
        · exact ⟨⟨rfl, outcome.1⟩, outcome.2⟩
        · exact absurd outcome id
        · exact absurd outcome id
        · exact ⟨⟨rfl, isHanded⟩, rfl⟩

theorem receiveFrames_handed (frames : List (RawFrame × Bytes)) :
    ∀ {now seen : Reading hpack.Table}, now.Handed limits handed seen →
      (receiveFrames limits hpack now frames).1.Handed limits handed
          (receiveFrames limits hpack seen frames).1 ∧
        (receiveFrames limits hpack seen frames).2 =
          (receiveFrames limits hpack now frames).2.filter
            fun message => (handed message.1).isNone := by
  induction frames with
  | nil => exact fun h => ⟨h, rfl⟩
  | cons frame frames ih =>
    intro now seen h
    obtain ⟨raw, octets⟩ := frame
    unfold receiveFrames
    have failed : seen.failed = now.failed := by rw [h.same]
    rw [failed]
    split
    · exact ⟨h, rfl⟩
    · obtain ⟨next, arrived⟩ := receiveRaw_handed (hpack := hpack) h raw
      obtain ⟨last, more⟩ := ih next
      refine ⟨last, ?_⟩
      dsimp only
      rw [more, arrived, List.filter_append]
      congr 1
      unfold notHanded
      cases (receiveRaw limits hpack now raw).2 with
      | none => rfl
      | some message =>
        simp only [Option.filter, Option.toList_some, List.filter_cons, List.filter_nil]
        split <;> rfl

/-- What octets of the client do to the history, they do to the view of the server. -/
theorem Reading.receive_handed {now seen : Reading hpack.Table} (h : now.Handed limits handed seen)
    (octets : Bytes) :
    (now.receive limits hpack octets).1.Handed limits handed
        (seen.receive limits hpack octets).1 ∧
      (seen.receive limits hpack octets).2 =
        (now.receive limits hpack octets).2.filter
          fun message => (handed message.1).isNone := by
  obtain ⟨client, isClient⟩ : ∃ client, seen.state.client = client := ⟨_, rfl⟩
  have same := h.same
  rw [isClient] at same
  unfold Reading.receive
  have sameFailed : seen.failed = now.failed := by rw [same]
  by_cases failed : now.failed = true
  · rw [ite_eq_left failed, ite_eq_left (sameFailed.trans failed)]
    exact ⟨h, rfl⟩
  · rw [ite_eq_right failed, ite_eq_right fun isFailed => failed (sameFailed.symm.trans isFailed)]
    have next : ({ now with received := now.received ++ octets } : Reading hpack.Table).afterPreface.Handed
        limits handed
        ({ seen with received := seen.received ++ octets } : Reading hpack.Table).afterPreface := by
      have isHanded := h.client
      rw [isClient] at isHanded
      subst same
      unfold Reading.afterPreface
      dsimp only
      repeat' split
      all_goals exact ⟨rfl, isHanded⟩
    dsimp only
    generalize ({ now with received := now.received ++ octets } :
      Reading hpack.Table).afterPreface = nowNext at next ⊢
    generalize ({ seen with received := seen.received ++ octets } :
      Reading hpack.Table).afterPreface = seenNext at next ⊢
    have fields : seenNext.failed = nowNext.failed ∧ seenNext.prefaced = nowNext.prefaced ∧
        seenNext.received = nowNext.received := by rw [next.same]; exact ⟨rfl, rfl, rfl⟩
    rw [fields.1, fields.2.1, fields.2.2]
    split
    · exact ⟨next, rfl⟩
    · refine receiveFrames_handed _ ⟨?_, next.client⟩
      conv => lhs; rw [next.same]

/-! ## What the server sends -/

/-- The stream of the response that a piece of the server may be a part of. -/
def Piece.responds : Piece → Option Nat
  | .block stream _ _ => some stream
  | .frame (.data stream _ _ _) => some stream
  | _ => none

/-- Of the requests, `Sends` asks only whether the server may answer the stream of the piece, and that
only if the piece shows a part of the response, or if the response has begun. -/
theorem Sends.with_requests {state : State hpack.Table} {requests : Nat → Option RequestState}
    {piece : Piece} {server : ServerSide hpack.Table} {parts : List (Nat × Part)}
    (able : ∀ stream method, piece.responds = some stream →
      parts ≠ [] ∨ state.server.responses stream ≠ .none → state.Answers stream method →
      State.Answers { state with client := { state.client with requests } } stream method)
    (sends : Sends hpack state piece server parts) :
    Sends hpack { state with client := { state.client with requests } } piece server parts := by
  cases sends with
  | settings allowed => exact .settings allowed
  | settingsAck started pending => exact .settingsAck started pending
  | interim started may isBlock signals =>
    exact .interim started ⟨may.expected, may.first, may.before, may.heard⟩ isBlock signals
  | responseHead started answers isNone isBlock signals isResponse =>
    exact .responseHead started (able _ _ rfl (.inl nofun) answers) isNone isBlock signals isResponse
  | responseWithoutContent started answers isNone isBlock signals isResponse =>
    exact .responseWithoutContent started (able _ _ rfl (.inl nofun) answers) isNone isBlock signals
      isResponse
  | content started answers isStarted stream window isResponse =>
    exact .content started (able _ _ rfl (.inr (by rw [isStarted]; exact nofun)) answers) isStarted stream window isResponse
  | lastContent started answers isStarted windows isResponse =>
    exact .lastContent started (able _ _ rfl (.inr (by rw [isStarted]; exact nofun)) answers)
      isStarted windows isResponse
  | reset started opened code => exact .reset started opened code
  | pingAck started fewer => exact .pingAck started fewer
  | goaway started lower last => exact .goaway started lower last
  | windowUpdate started opened small => exact .windowUpdate started opened small

/-- The server may still answer a request that it has handed to a handler: the client has not reset
the stream, and what has arrived is still that of a request. -/
def RequestState.Answerable : RequestState → Prop
  | .started _ _ | .ended _ => True
  | .refused | .failed => False

/-- What the server may answer by its view, it may answer if the requests that are arriving are
taken for complete ones. -/
theorem ClientSide.Handed.answers {now seen : ClientSide Table}
    (h : now.Handed limits handed seen) {server : ServerSide Table} {stream : Nat} {method : Bytes}
    (answers : State.Answers { client := seen, server } stream method)
    (able : ∀ method, handed stream = some method →
      ∀ request, now.requests stream = some request → request.Answerable) :
    State.Answers { client := now.completed limits, server } stream method := by
  obtain ⟨opened, ⟨request, isRequest, arrived, isMethod⟩, heard⟩ := answers
  have openedNow : ¬ now.Idle stream := by rw [h.same] at opened; exact opened
  refine ⟨openedNow, ?_, heard⟩
  unfold ClientSide.completed
  dsimp only at isRequest ⊢
  cases isHanded : handed stream with
  | none =>
    rw [← h.others stream isHanded, isRequest]
    cases request with
    | started => exact absurd arrived id
    | _ => exact ⟨_, rfl, arrived, isMethod⟩
  | some its =>
    rw [h.ended stream its isHanded] at isRequest
    cases isRequest
    obtain ⟨now, isNow, goes⟩ := h.goes stream its isHanded
    have may := able its isHanded now isNow
    rw [isNow]
    cases now with
    | started fields content =>
      obtain ⟨r, begins, isIts⟩ := goes
      dsimp only
      rw [beginning_iff.2 begins]
      exact ⟨_, rfl, trivial, isIts.trans isMethod⟩
    | ended its' => exact ⟨_, rfl, trivial, (show its' = its from goes).trans isMethod⟩
    | refused => exact absurd may id
    | failed => exact absurd may id

/-- The requests of the server's view that the piece of a frame of the server may be about can
still be answered. -/
def Uploading.Able (handed : Nat → Option Bytes) (uploading : Uploading Table) (raw : RawFrame) :
    Prop :=
  ∀ frame sending piece stream method, readFrame raw = .ok frame →
    assemble uploading.reading.sending frame = .ok (sending, some piece) →
    piece.responds = some stream → handed stream = some method →
    ∀ request, uploading.reading.state.client.requests stream = some request → request.Answerable

/-- A frame that the server may send by its view does the same if the requests that are arriving are
taken for complete ones. -/
theorem ClientSide.Handed.sendRaw_completed (unique : hpack.Unique) {reading : Reading hpack.Table}
    {seen : ClientSide hpack.Table} (h : reading.state.client.Handed limits handed seen)
    {raw : RawFrame} {octets : Bytes} {early : Nat → Option Seen}
    (able : ({ reading, early } : Uploading hpack.Table).Able handed raw)
    (clean : (H2.sendRaw hpack { reading with state := { reading.state with client := seen } } raw
      octets).1.junk = false) :
    H2.sendRaw hpack
        { reading with
          state := { reading.state with client := reading.state.client.completed limits } }
        raw octets =
      ({ (H2.sendRaw hpack { reading with state := { reading.state with client := seen } } raw
            octets).1 with
          state :=
            { (H2.sendRaw hpack { reading with state := { reading.state with client := seen } } raw
                octets).1.state with
              client := reading.state.client.completed limits } },
        (H2.sendRaw hpack { reading with state := { reading.state with client := seen } } raw
          octets).2) ∧
      (H2.sendRaw hpack { reading with state := { reading.state with client := seen } } raw
        octets).1.state.client = seen ∧
      ∀ stream part, (stream, part) ∈ (H2.sendRaw hpack
          { reading with state := { reading.state with client := seen } } raw octets).2 →
        ∃ method, State.Answers { reading.state with client := seen } stream method := by
  have peer : State.peer { client := seen, server := reading.state.server } =
      State.peer (State.mk (reading.state.client.completed limits) reading.state.server) := by
    rw [h.same]; rfl
  unfold H2.sendRaw at clean ⊢
  dsimp only at clean ⊢
  cases isFrame : readFrame raw with
  | error code => rw [isFrame] at clean; cases clean
  | ok frame =>
    rw [isFrame] at clean
    dsimp only at clean ⊢
    have may : MaySend (State.mk (reading.state.client.completed limits) reading.state.server)
        frame ↔
        MaySend { client := seen, server := reading.state.server } frame := by
      unfold MaySend; rw [peer]
    split at clean
    · next ok =>
      rw [ite_eq_left ok, ite_eq_left ⟨ok.1, may.2 ok.2⟩]
      cases isPiece : assemble reading.sending frame with
      | error code => rw [isPiece] at clean; cases clean
      | ok result =>
        obtain ⟨sending, piece⟩ := result
        rw [isPiece] at clean
        cases piece with
        | none => exact ⟨rfl, rfl, fun _ _ mem => by cases mem⟩
        | some piece =>
          dsimp only at clean ⊢
          cases isSend : send hpack { client := seen, server := reading.state.server } piece with
          | none => rw [isSend] at clean; cases clean
          | some result =>
            obtain ⟨server, parts⟩ := result
            have sends := sends_of_send isSend
            have onCompleted : Sends hpack
                (State.mk (reading.state.client.completed limits) reading.state.server) piece server
                parts := by
              have isCompleted : reading.state.client.completed limits =
                  { seen with requests := (reading.state.client.completed limits).requests } := by
                rw [h.same]; rfl
              rw [isCompleted]
              refine sends.with_requests fun stream method responds _ answers => ?_
              dsimp only
              rw [← isCompleted]
              exact h.answers answers fun its isIts request isRequest =>
                able frame sending piece stream its isFrame isPiece responds isIts request isRequest
            rw [send_of_sends unique onCompleted]
            exact ⟨rfl, rfl, fun _ _ mem => sends.answers mem⟩
    · cases clean

/-- A handed request that the server has begun to answer is complete by both. -/
theorem ClientSide.Handed.answered {now seen : ClientSide Table}
    (h : now.Handed limits handed seen) (streams : List Nat)
    (answers : ∀ stream ∈ streams, ∃ request, seen.requests stream = some request ∧
      request.Arrived) :
    ClientSide.Handed limits handed
      { now with
        requests := fun stream =>
          if stream ∈ streams then (now.completed limits).requests stream
          else now.requests stream } seen where
  same := h.same
  others stream isNone := by
    dsimp only
    split
    · next mem =>
      obtain ⟨request, isRequest, arrived⟩ := answers stream mem
      rw [h.others stream isNone] at isRequest ⊢
      unfold ClientSide.completed
      dsimp only
      rw [isRequest]
      cases request with
      | started => exact absurd arrived id
      | _ => rfl
    · exact h.others stream isNone
  opened := h.opened
  ended := h.ended
  goes stream method isSome := by
    obtain ⟨request, isRequest, goes⟩ := h.goes stream method isSome
    dsimp only
    split
    · unfold ClientSide.completed
      dsimp only
      rw [isRequest]
      cases request with
      | started fields content =>
        obtain ⟨r, begins, isMethod⟩ := goes
        dsimp only
        rw [beginning_iff.2 begins]
        exact ⟨_, rfl, isMethod⟩
      | _ => exact ⟨_, rfl, goes⟩
    · exact ⟨_, isRequest, goes⟩

/-- What a frame of the server does by the view of the server, it does to the history. The parts
that it shows become the events that `partEvents` says: a part is early if the request of its stream
was not complete when the response began. -/
theorem Uploading.sendRaw_handed (unique : hpack.Unique) {uploading : Uploading hpack.Table}
    {seen : Reading hpack.Table} (h : uploading.reading.Handed limits handed seen)
    (connection : Conn) {raw : RawFrame} {octets : Bytes} (able : uploading.Able handed raw)
    (clean : (H2.sendRaw hpack seen raw octets).1.junk = false) :
    (uploading.sendRaw limits hpack connection raw octets).1.reading.Handed limits handed
        (H2.sendRaw hpack seen raw octets).1 ∧
      (uploading.sendRaw limits hpack connection raw octets).1.early =
        (partEvents connection uploading.reading.state.client uploading.early
          (H2.sendRaw hpack seen raw octets).2).1 ∧
      (uploading.sendRaw limits hpack connection raw octets).2 =
        (partEvents connection uploading.reading.state.client uploading.early
          (H2.sendRaw hpack seen raw octets).2).2 := by
  obtain ⟨now, early⟩ := uploading
  obtain ⟨client, isClient⟩ : ∃ client, seen.state.client = client := ⟨_, rfl⟩
  obtain ⟨same, isHanded⟩ := h
  rw [isClient] at same isHanded
  dsimp only at same isHanded ⊢
  have sends := isHanded.sendRaw_completed (reading := now) unique able (by rw [← same]; exact clean)
  rw [← same] at sends
  obtain ⟨completed, sameClient, answers⟩ := sends
  unfold Uploading.sendRaw
  dsimp only
  rw [completed]
  dsimp only
  refine ⟨⟨?_, ?_⟩, rfl, by rw [clean]; exact List.append_nil _⟩
  · rw [sameClient]
    generalize H2.sendRaw hpack seen raw octets = result at sameClient
    rw [← sameClient]
  · rw [sameClient]
    refine isHanded.answered _ fun stream isPart => ?_
    obtain ⟨⟨other, part⟩, mem, isStream⟩ := List.mem_map.1 isPart
    cases isStream
    obtain ⟨_, answers⟩ := answers _ part mem
    obtain ⟨request, isRequest, arrived, -⟩ := answers.arrived
    exact ⟨request, isRequest, arrived⟩

end Wandler.H2
