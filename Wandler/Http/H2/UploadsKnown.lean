/-
What the state of a connection of HTTP/2 knows of the history with arriving requests.

* `MayArrive`: an event that the client may cause. The framework shows the application each of them,
  with these facts.
* `Uploading.Knows`: what the state knows of the history: what has arrived of a request that is not
  complete, and which parts of a response have left. It stays so when octets arrive
  (`Uploading.Knows.receive`), and then the new events may arrive.
-/
module

public import Wandler.Http.H2.UploadsSend
public import Wandler.Http.MayLeave
public import Wandler.Http.UploadsSteps

@[expose] public section

namespace Wandler

/-- `e` may be the next event of the history `uploads`, if the client causes it: a message that
arrives is new, and what had arrived of it before is the beginning of it. -/
def MayArrive (uploads : List UploadEvent) : UploadEvent → Prop
  | .stream (.whole (.req i r)) | .arriving i r =>
    ¬ Arrived (wholeOf (streamIn uploads)) i ∧
      ∀ before, arrivedIn uploads i = some before → before.Begins r
  | .stream (.whole (.bad i _)) => ¬ Arrived (wholeOf (streamIn uploads)) i
  | _ => False

/-- The events may arrive one after the other. -/
def MayArriveAll (uploads : List UploadEvent) : List UploadEvent → Prop
  | [] => True
  | e :: new => MayArrive uploads e ∧ MayArriveAll (uploads ++ [e]) new

theorem mayArriveAll_append {uploads : List UploadEvent} {first second : List UploadEvent} :
    MayArriveAll uploads (first ++ second) ↔
      MayArriveAll uploads first ∧ MayArriveAll (uploads ++ first) second := by
  induction first generalizing uploads with
  | nil => simp [MayArriveAll]
  | cons e first ih =>
    simp only [List.cons_append, MayArriveAll, ih, and_assoc, List.append_assoc]
    exact Iff.rfl

end Wandler

namespace Wandler.H2

variable {Table : Type} {limits : Limits} {hpack : Compression}

/-! ## What a frame of the client changes -/

/-- What a frame of the client on the stream `stream` does to the requests, if it completes
`arrived`. Only the request of this stream may go on. Another one may fail. -/
structure Changes (limits : Limits) (before after : ClientSide Table) (stream : Nat)
    (arrived : Option (Nat × Except Refusal Request)) : Prop where
  others : ∀ other, other ≠ stream →
    after.requests other = before.requests other ∨ after.requests other = some .failed
  kept : after.requests stream = none → before.requests stream = none
  /-- What had arrived of a request is the beginning of what has arrived now. -/
  goesOn : ∀ fields content, after.requests stream = some (.started fields content) →
    before.requests stream = none ∨ ∃ content',
      before.requests stream = some (.started fields content') ∧ content' <+: content
  arrives : ∀ other request, arrived = some (other, request) → other = stream ∧
    ∀ r, request = .ok r → before.requests stream = none ∨ ∃ fields content,
      before.requests stream = some (.started fields content) ∧
        ∃ first, Begins limits fields content first ∧ first.Begins r

theorem Changes.same {before after : ClientSide Table} {stream : Nat}
    (requests : after.requests = before.requests) :
    Changes limits before after stream none where
  others _ _ := .inl (by rw [requests])
  kept h := by rwa [requests] at h
  goesOn fields content h := .inr ⟨content, by rwa [requests] at h, List.prefix_rfl⟩
  arrives _ _ h := by cases h

/-- The request of the stream is over, or it has failed. -/
theorem Changes.over {before after : ClientSide Table} {stream : Nat} {request : RequestState}
    {arrived : Option (Nat × Except Refusal Request)}
    (requests : after.requests = fun other =>
      if other = stream then some request else before.requests other)
    (notStarted : ∀ fields content, request ≠ .started fields content)
    (arrives : ∀ other message, arrived = some (other, message) → other = stream ∧
      ∀ r, message = .ok r → before.requests stream = none ∨ ∃ fields content,
        before.requests stream = some (.started fields content) ∧
          ∃ first, Begins limits fields content first ∧ first.Begins r) :
    Changes limits before after stream arrived where
  others other ne := .inl (by rw [requests]; exact ite_eq_right ne)
  kept h := by rw [requests] at h; dsimp only at h; rw [ite_eq_left rfl] at h; cases h
  goesOn fields content h := by
    rw [requests] at h; dsimp only at h; rw [ite_eq_left rfl] at h; cases h
    exact absurd rfl (notStarted fields content)
  arrives := arrives

theorem arrivedState_ne_started (request : Except Refusal Request) (fields : List Field)
    (content : Bytes) : RequestState.arrived request ≠ .started fields content := by
  cases request <;> exact nofun

theorem hears_eq_some {server : ServerSide Table} {stream other : Nat}
    {request message : Except Refusal Request}
    (h : server.hears stream request = some (other, message)) : other = stream ∧ message = request :=
  by
    unfold ServerSide.hears at h
    split at h
    · cases h
    · cases h; exact ⟨rfl, rfl⟩

/-- What has arrived is the beginning of the request that is complete. -/
theorem begins_arrives {fields : List Field} {content data : Bytes} {r : Request}
    (arrives : Arrives limits fields (content ++ data) (.ok r)) :
    ∃ first, Begins limits fields content first ∧ first.Begins r :=
  ⟨_, begins_of_arrives arrives content, rfl, by
    rw [arrives.1.body_eq]; exact List.prefix_append _ _⟩

/-- The stream whose request a piece of the client may be about. -/
def Piece.asks : Piece → Option Nat
  | .block stream _ _ | .frame (.data stream _ _ _) | .frame (.rstStream stream _) => some stream
  | _ => none

theorem readFrame_stream {raw : RawFrame} {frame : Frame} (isFrame : readFrame raw = .ok frame) :
    (∀ stream endStream endHeaders priority fragment padding,
        frame = .headers stream endStream endHeaders priority fragment padding →
          stream = raw.stream) ∧
      (∀ stream endHeaders fragment, frame = .continuation stream endHeaders fragment →
        stream = raw.stream) ∧
      (∀ stream endStream data padding, frame = .data stream endStream data padding →
        stream = raw.stream) ∧
      ∀ stream code, frame = .rstStream stream code → stream = raw.stream := by
  unfold readFrame at isFrame
  repeat' split at isFrame
  · unfold readData at isFrame
    repeat' split at isFrame
    all_goals cases isFrame
    exact ⟨nofun, nofun, fun _ _ _ _ h => by cases h; rfl, nofun⟩
  · unfold readHeaders at isFrame
    repeat' split at isFrame
    all_goals cases isFrame
    all_goals exact ⟨fun _ _ _ _ _ _ h => by cases h; rfl, nofun, nofun, nofun⟩
  · unfold readPriorityFrame at isFrame
    repeat' split at isFrame
    all_goals cases isFrame
    exact ⟨nofun, nofun, nofun, nofun⟩
  · unfold readRstStream at isFrame
    repeat' split at isFrame
    all_goals cases isFrame
    exact ⟨nofun, nofun, nofun, fun _ _ h => by cases h; rfl⟩
  · unfold readSettingsFrame at isFrame
    repeat' split at isFrame
    all_goals cases isFrame
    all_goals exact ⟨nofun, nofun, nofun, nofun⟩
  · unfold readPushPromise at isFrame
    repeat' split at isFrame
    all_goals cases isFrame
    exact ⟨nofun, nofun, nofun, nofun⟩
  · unfold readPing at isFrame
    repeat' split at isFrame
    all_goals cases isFrame
    exact ⟨nofun, nofun, nofun, nofun⟩
  · unfold readGoaway at isFrame
    repeat' split at isFrame
    all_goals cases isFrame
    exact ⟨nofun, nofun, nofun, nofun⟩
  · unfold readWindowUpdate at isFrame
    repeat' split at isFrame
    all_goals cases isFrame
    exact ⟨nofun, nofun, nofun, nofun⟩
  · unfold readContinuation at isFrame
    repeat' split at isFrame
    all_goals cases isFrame
    exact ⟨nofun, fun _ _ _ h => by cases h; rfl, nofun, nofun⟩
  · cases isFrame
    exact ⟨nofun, nofun, nofun, nofun⟩

/-- A piece is about the stream of its last frame. -/
theorem asks_stream {raw : RawFrame} {frame : Frame} {receiving after : Option Unfinished}
    {piece : Piece} {stream : Nat} (isFrame : readFrame raw = .ok frame)
    (isPiece : assemble receiving frame = .ok (after, some piece))
    (asks : piece.asks = some stream) : stream = raw.stream := by
  obtain ⟨headers, continuation, data, reset⟩ := readFrame_stream isFrame
  unfold assemble at isPiece
  split at isPiece
  · cases isPiece; cases asks; exact headers _ _ _ _ _ _ rfl
  · cases isPiece
  · cases isPiece
  · cases isPiece
    unfold Piece.asks at asks
    split at asks
    · next h => cases h
    · next h => cases h; cases asks; exact data _ _ _ _ rfl
    · next h => cases h; cases asks; exact reset _ _ rfl
    · cases asks
  · split at isPiece
    · next same =>
      split at isPiece
      · cases isPiece; cases asks; rw [← same]; exact continuation _ _ _ rfl
      · cases isPiece
    · cases isPiece
  · cases isPiece

theorem Receives.changes {state : State hpack.Table} {piece : Piece}
    {client : ClientSide hpack.Table} {arrived : Option (Nat × Except Refusal Request)}
    (opened : ∀ stream request, state.client.requests stream = some request →
      stream ≤ state.client.lastStream)
    (receives : Receives limits hpack state piece (.next client arrived)) {stream : Nat}
    (asks : ∀ its, piece.asks = some its → its = stream) :
    Changes limits state.client client stream arrived := by
  have unopened : ∀ {stream : Nat}, state.client.lastStream < stream →
      state.client.requests stream = none := fun {stream} above => by
    cases isRequest : state.client.requests stream with
    | none => rfl
    | some request => exact absurd (opened _ _ isRequest) (Nat.not_le.2 above)
  cases receives with
  | opens _ _ _ above =>
    cases asks _ rfl
    exact {
      others := fun other ne => .inl (ite_eq_right ne)
      kept := fun _ => unopened above
      goesOn := fun _ _ _ => .inl (unopened above)
      arrives := fun _ _ h => by cases h }
  | opensTooLong _ _ _ above =>
    cases asks _ rfl
    exact .over rfl nofun fun _ _ h => ⟨(hears_eq_some h).1, fun _ _ => .inl (unopened above)⟩
  | opensAndEnds _ _ _ above =>
    cases asks _ rfl
    exact .over rfl (arrivedState_ne_started _) fun _ _ h =>
      ⟨(hears_eq_some h).1, fun _ _ => .inl (unopened above)⟩
  | @trailers _ block fields trailer content decoder request _ _ _ isStarted arrives =>
    cases asks _ rfl
    refine .over rfl (arrivedState_ne_started _) fun _ _ h => ⟨(hears_eq_some h).1, fun r is => ?_⟩
    have same := (hears_eq_some h).2
    rw [is] at same
    have isRequest : request = .ok r := by
      unfold withTrailer at same
      split at same
      · cases same
      · split at same
        · exact same.symm
        · cases same
    subst isRequest
    exact .inr ⟨_, _, isStarted, begins_arrives (data := []) (by rwa [List.append_nil])⟩
  | secondHeaders =>
    cases asks _ rfl
    exact .over rfl nofun fun _ _ h => ⟨(hears_eq_some h).1, fun r is => by
      rw [(hears_eq_some h).2] at is; cases is⟩
  | content _ _ isStarted =>
    cases asks _ rfl
    exact {
      others := fun other ne => .inl (ite_eq_right ne)
      kept := fun h => by
        dsimp only [ClientSide.setRequest] at h; rw [ite_eq_left rfl] at h; cases h
      goesOn := fun _ _ h => by
        dsimp only [ClientSide.setRequest] at h; rw [ite_eq_left rfl] at h; cases h
        exact .inr ⟨_, isStarted, List.prefix_append _ _⟩
      arrives := fun _ _ h => by cases h }
  | contentTooLong =>
    cases asks _ rfl
    exact .over rfl nofun fun _ _ h => ⟨(hears_eq_some h).1, fun r is => by
      rw [(hears_eq_some h).2] at is; cases is⟩
  | lastContent _ _ isStarted arrives =>
    cases asks _ rfl
    refine .over rfl (arrivedState_ne_started _) fun _ _ h => ⟨(hears_eq_some h).1, fun r is => ?_⟩
    rw [(hears_eq_some h).2] at is
    subst is
    exact .inr ⟨_, _, isStarted, begins_arrives arrives⟩
  | resetBeforeEnd =>
    cases asks _ rfl
    exact .over rfl nofun fun _ _ h => by cases h
  | _ => exact .same rfl

theorem ClientSide.failStream_changes (client : ClientSide Table) (failed stream : Nat) :
    Changes limits client (client.failStream failed) stream none := by
  unfold ClientSide.failStream
  split
  · by_cases is : stream = failed
    · subst is
      exact .over rfl nofun fun _ _ h => by cases h
    · have here : ∀ other, other ≠ failed →
          (client.setRequest failed .failed).requests other = client.requests other :=
        fun other ne => ite_eq_right ne
      exact {
        others := fun other _ => by
          by_cases isFailed : other = failed
          · exact .inr (by rw [isFailed]; exact ite_eq_left rfl)
          · exact .inl (here other isFailed)
        kept := fun h => by rwa [here stream is] at h
        goesOn := fun _ content h => .inr ⟨content, by rwa [here stream is] at h, List.prefix_rfl⟩
        arrives := fun _ _ h => by cases h }
  · exact .same rfl

theorem Reading.streamError_changes (reading : Reading Table) (failed stream : Nat) :
    Changes limits reading.state.client (reading.streamError failed).state.client stream none := by
  unfold Reading.streamError
  split
  · exact .same rfl
  · exact ClientSide.failStream_changes _ _ _

/-- A frame of the client is about the request of its stream. -/
theorem receiveRaw_changes {reading : Reading hpack.Table}
    (opened : ∀ stream request, reading.state.client.requests stream = some request →
      stream ≤ reading.state.client.lastStream) (raw : RawFrame) :
    Changes limits reading.state.client (receiveRaw limits hpack reading raw).1.state.client
      raw.stream (receiveRaw limits hpack reading raw).2 := by
  generalize result : receiveRaw limits hpack reading raw = step
  unfold receiveRaw at result
  split at result
  · split at result <;> subst result
    · exact .same rfl
    · exact reading.streamError_changes _ _
  · split at result
    · subst result; exact .same rfl
    · subst result; exact reading.streamError_changes _ _
    · next frame isFrame =>
      split at result
      · subst result; exact .same rfl
      · subst result; exact .same rfl
      · next receiving piece isPiece =>
        split at result
        · subst result; exact .same rfl
        · next client arrived received =>
          subst result
          have receives := receive_receives limits reading.state
            (assemble_proper isPiece)
          rw [received] at receives
          exact receives.changes opened fun its asks => asks_stream isFrame isPiece asks

/-! ## What the state knows -/

/-- What has left of an early answer, by the state `response` of the response. -/
def LeftAs (left : Option Seen) : (response : ResponseState) → Prop
  | .none => left = none
  | .started fields content => ∃ head, left = some { head, content, ended := false } ∧
      ∀ (method content : Bytes) (response : Response),
        IsResponse method fields content response → response.head = head
  | .ended => True

/-- What the state of the connection `connection` knows of the history `uploads`. -/
structure Uploading.Knows (limits : Limits) (connection : Conn) (uploading : Uploading Table)
    (uploads : List UploadEvent) : Prop where
  tracks : uploading.Tracks connection (wholeOf (streamIn uploads))
  /-- What has arrived of a request that is not complete. -/
  arriving : ∀ stream fields content,
    uploading.reading.state.client.requests stream = some (.started fields content) →
      arrivedIn uploads ⟨connection, stream⟩ = beginning limits fields content
  fresh : ∀ stream, uploading.reading.state.client.requests stream = none →
    arrivedIn uploads ⟨connection, stream⟩ = none
  /-- The parts that have left of a response to a complete request. -/
  parts : ∀ stream, uploading.early stream = none →
    Shows (streamIn uploads) ⟨connection, stream⟩
      (uploading.reading.state.server.responses stream)
  /-- What has left of an early answer. -/
  early : ∀ stream, uploading.early stream ≠ none →
    LeftAs (uploading.early stream) (uploading.reading.state.server.responses stream)

theorem Uploading.knows_initial (hpack : Compression) (connection : Conn) :
    (Uploading.initial hpack).Knows limits connection [] where
  tracks := Uploading.tracks_initial hpack connection
  arriving _ _ _ h := by cases h
  fresh _ _ := rfl
  parts _ _ := ⟨rfl, rfl⟩
  early _ h := absurd rfl h

/-- A request with more content has the same head. -/
theorem Begins.grows {fields : List Field} {content content' : Bytes} {first r : Request}
    (h : Begins limits fields content first) (h' : Begins limits fields content' r)
    (more : content <+: content') : first.Begins r := by
  have same := h'.unique (h.more content')
  subst same
  refine ⟨rfl, ?_⟩
  rw [h.body]
  exact more

/-- A request that is in the history has arrived, by the state. -/
theorem Uploading.Tracks.arrived {connection : Conn} {uploading : Uploading Table} {H : List Event}
    (tracks : uploading.Tracks connection H) {stream : Nat}
    (arrived : Arrived H ⟨connection, stream⟩) :
    ∃ request, uploading.reading.state.client.requests stream = some request ∧
      request.Arrived := by
  obtain ⟨full, tracked, hides⟩ := tracks.hides
  have isShown : ¬ uploading.early stream ≠ none := fun h => (hides.absent stream h).1 arrived
  exact tracked.arrived stream ((hides.arrived stream isShown).2 arrived)

theorem Uploading.Tracks.opened {connection : Conn} {uploading : Uploading Table} {H : List Event}
    (tracks : uploading.Tracks connection H) (stream : Nat) (request : RequestState)
    (isRequest : uploading.reading.state.client.requests stream = some request) :
    stream ≤ uploading.reading.state.client.lastStream :=
  tracks.hides.choose_spec.1.opened stream request isRequest

/-- A frame of the client: `Uploading.Tracks.recv`, for one frame. -/
theorem Uploading.Tracks.receiveRaw {connection : Conn} {uploading : Uploading hpack.Table}
    {H : List Event} (old : uploading.Tracks connection H) (raw : RawFrame) :
    ({ uploading with reading := (H2.receiveRaw limits hpack uploading.reading raw).1 } :
        Uploading hpack.Table).Tracks connection
      (H ++ (H2.receiveRaw limits hpack uploading.reading raw).2.toList.map
        (arrivedEvent connection)) ∧
      WfFrom H ((H2.receiveRaw limits hpack uploading.reading raw).2.toList.map
        (arrivedEvent connection)) := by
  obtain ⟨full, tracks, hides⟩ := old.hides
  obtain ⟨next, wf⟩ := tracks.receiveRaw (limits := limits) raw
  obtain ⟨hides, wf⟩ := hides.arrivals _ wf
  refine ⟨⟨fun stream some => ?_, _, next, hides⟩, wf⟩
  have grows := receiveRaw_grows (limits := limits) uploading.reading raw
  have server := (receiveRaw_same (limits := limits) uploading.reading raw).server
  have some : uploading.reading.state.server.responses stream ≠ .none := by
    rw [← server]; exact some
  obtain ⟨opened, request, isRequest, arrived⟩ := old.begun stream some
  exact ⟨grows.not_idle opened, request, grows.requests stream request opened isRequest arrived,
    arrived⟩

theorem arrivedIn_arriving (connection : Conn) (stream other : Nat) (r : Option Request) :
    arrivedIn (r.toList.map (.arriving ⟨connection, stream⟩)) ⟨connection, other⟩ =
      if stream = other then r else none := by
  cases r with
  | none => simp [arrivedIn]
  | some r => by_cases is : stream = other <;> simp [arrivedIn, is]

theorem arrivedIn_messages (connection : Conn) (messages : List (Nat × Except Refusal Request))
    (i : ReqId) : arrivedIn (messages.map fun message =>
      .stream (.whole (arrivedEvent connection message))) i = none := by
  rw [show (fun message => UploadEvent.stream (.whole (arrivedEvent connection message))) =
    UploadEvent.stream ∘ fun message => .whole (arrivedEvent connection message) from rfl,
    ← List.map_map]
  exact arrivedIn_stream _ i

theorem streamIn_messages (connection : Conn) (messages : List (Nat × Except Refusal Request)) :
    streamIn (messages.map fun message => .stream (.whole (arrivedEvent connection message))) =
      (messages.map (arrivedEvent connection)).map .whole := by
  rw [show (fun message => UploadEvent.stream (.whole (arrivedEvent connection message))) =
    UploadEvent.stream ∘ fun message => .whole (arrivedEvent connection message) from rfl,
    ← List.map_map, streamIn_stream, List.map_map]
  rfl

/-- The events of a frame that arrives, which has changed the requests as `Changes` says. -/
theorem arrivingEvents_cases {connection : Conn} {stream : Nat} {before after : ClientSide Table} :
    arrivingEvents limits connection stream before after = [] ∧
        (∀ fields content, after.requests stream = some (.started fields content) →
          before.requests stream = some (.started fields content) ∨
            beginning limits fields content = none) ∨
      ∃ fields content r, after.requests stream = some (.started fields content) ∧
        Begins limits fields content r ∧
          arrivingEvents limits connection stream before after =
            [.arriving ⟨connection, stream⟩ r] := by
  unfold arrivingEvents
  by_cases same : after.requests stream = before.requests stream
  · rw [ite_eq_left same]
    exact .inl ⟨rfl, fun _ _ h => .inl (same ▸ h)⟩
  · rw [ite_eq_right same]
    cases isRequest : after.requests stream with
    | none => exact .inl ⟨rfl, nofun⟩
    | some request =>
      cases request with
      | started fields content =>
        dsimp only
        cases isBeginning : beginning limits fields content with
        | none => exact .inl ⟨rfl, fun _ _ h => by cases h; exact .inr isBeginning⟩
        | some r => exact .inr ⟨fields, content, r, rfl, beginning_iff.1 isBeginning, rfl⟩
      | _ => exact .inl ⟨rfl, nofun⟩

/-- After a frame of the client, the state knows what it shows. -/
theorem Uploading.Knows.receiveRaw {connection : Conn} {uploading : Uploading hpack.Table}
    {uploads : List UploadEvent} (old : uploading.Knows limits connection uploads)
    (raw : RawFrame) :
    ({ uploading with reading := (H2.receiveRaw limits hpack uploading.reading raw).1 } :
        Uploading hpack.Table).Knows limits connection
      (uploads ++ ((H2.receiveRaw limits hpack uploading.reading raw).2.toList.map
          (fun message => .stream (.whole (arrivedEvent connection message))) ++
        arrivingEvents limits connection raw.stream uploading.reading.state.client
          (H2.receiveRaw limits hpack uploading.reading raw).1.state.client)) ∧
      MayArriveAll uploads ((H2.receiveRaw limits hpack uploading.reading raw).2.toList.map
          (fun message => .stream (.whole (arrivedEvent connection message))) ++
        arrivingEvents limits connection raw.stream uploading.reading.state.client
          (H2.receiveRaw limits hpack uploading.reading raw).1.state.client) := by
  obtain ⟨tracks, wf⟩ := old.tracks.receiveRaw (limits := limits) raw
  have changes := receiveRaw_changes (limits := limits) old.tracks.opened raw
  have server := (receiveRaw_same (limits := limits) uploading.reading raw).server
  generalize H2.receiveRaw limits hpack uploading.reading raw = result at tracks wf changes server ⊢
  obtain ⟨next, arrived⟩ := result
  dsimp only at tracks wf changes server ⊢
  -- What had arrived of the request of this stream, by the history.
  have fromBefore : ∀ {r : Request}, (uploading.reading.state.client.requests raw.stream = none ∨
      ∃ fields content, uploading.reading.state.client.requests raw.stream =
        some (.started fields content) ∧
          ∃ first, Begins limits fields content first ∧ first.Begins r) →
      ∀ was, arrivedIn uploads ⟨connection, raw.stream⟩ = some was → was.Begins r := by
    intro r known was isWas
    rcases known with isNone | ⟨fields, content, isStarted, first, begins, isFirst⟩
    · rw [old.fresh _ isNone] at isWas; cases isWas
    · rw [old.arriving _ _ _ isStarted, beginning_iff.2 begins] at isWas
      cases isWas
      exact isFirst
  have other : ∀ stream, stream ≠ raw.stream → ∀ r : Option Request,
      arrivedIn (r.toList.map (.arriving ⟨connection, raw.stream⟩)) ⟨connection, stream⟩ = none :=
    fun stream ne r => by rw [arrivedIn_arriving, ite_eq_right (Ne.symm ne)]
  -- The events of messages and of what arrives.
  obtain ⟨now, isNow, ofNow, notNow⟩ : ∃ now : Option Request,
      arrivingEvents limits connection raw.stream uploading.reading.state.client next.state.client =
        now.toList.map (.arriving ⟨connection, raw.stream⟩) ∧
      (∀ r, now = some r → ∃ fields content,
        next.state.client.requests raw.stream = some (.started fields content) ∧
          Begins limits fields content r) ∧
      (now = none → ∀ fields content,
        next.state.client.requests raw.stream = some (.started fields content) →
          uploading.reading.state.client.requests raw.stream = some (.started fields content) ∨
            beginning limits fields content = none) := by
    rcases arrivingEvents_cases (limits := limits) (connection := connection)
        (stream := raw.stream) (before := uploading.reading.state.client)
        (after := next.state.client) with ⟨isNil, rest⟩ | ⟨fields, content, r, isStarted, begins, is⟩
    · exact ⟨none, isNil, nofun, fun _ => rest⟩
    · exact ⟨some r, is, fun _ h => by cases h; exact ⟨_, _, isStarted, begins⟩, nofun⟩
  rw [isNow]
  have wholes : streamIn (uploads ++ (arrived.toList.map (fun message =>
        .stream (.whole (arrivedEvent connection message))) ++
          now.toList.map (.arriving ⟨connection, raw.stream⟩))) =
      streamIn uploads ++ (arrived.toList.map (arrivedEvent connection)).map .whole := by
    rw [streamIn_append, streamIn_append, streamIn_messages]
    have none : streamIn (now.toList.map (.arriving ⟨connection, raw.stream⟩)) = [] := by
      cases now <;> rfl
    rw [none, List.append_nil]
  have arrivals : ∀ stream, arrivedIn (uploads ++ (arrived.toList.map (fun message =>
        .stream (.whole (arrivedEvent connection message))) ++
          now.toList.map (.arriving ⟨connection, raw.stream⟩))) ⟨connection, stream⟩ =
      (if raw.stream = stream then now else none).or (arrivedIn uploads ⟨connection, stream⟩) := by
    intro stream
    rw [arrivedIn_append, arrivedIn_append, arrivedIn_messages, Option.or_none, arrivedIn_arriving]
  have isWhole : wholeOf (streamIn uploads ++
      (arrived.toList.map (arrivedEvent connection)).map .whole) =
      wholeOf (streamIn uploads) ++ arrived.toList.map (arrivedEvent connection) := by
    rw [wholeOf_append, wholeOf_whole]
  refine ⟨⟨by rw [wholes, isWhole]; exact tracks, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro stream fields content isStarted
    rw [arrivals]
    by_cases is : stream = raw.stream
    · subst is
      rw [ite_eq_left rfl]
      cases now with
      | some r =>
        obtain ⟨fields', content', isStarted', begins⟩ := ofNow r rfl
        rw [isStarted'] at isStarted
        cases isStarted
        exact (beginning_iff.2 begins).symm
      | none =>
        rcases notNow rfl fields content isStarted with before | isNone
        · exact old.arriving _ _ _ before
        · rw [isNone, Option.none_or]
          rcases changes.goesOn fields content isStarted with before | ⟨content', before, more⟩
          · exact old.fresh _ before
          · rw [old.arriving _ _ _ before]
            cases isBeginning : beginning limits fields content' with
            | none => rfl
            | some first =>
              rw [beginning_iff.2 ((beginning_iff.1 isBeginning).more content)] at isNone
              cases isNone
    · rw [ite_eq_right (Ne.symm is), Option.none_or]
      rcases changes.others stream is with same | failed
      · exact old.arriving _ _ _ (same ▸ isStarted)
      · rw [failed] at isStarted; cases isStarted
  · intro stream isNone
    rw [arrivals]
    by_cases is : stream = raw.stream
    · subst is
      cases now with
      | some r => obtain ⟨_, _, isStarted, -⟩ := ofNow r rfl; rw [isStarted] at isNone; cases isNone
      | none => rw [ite_self, Option.none_or]; exact old.fresh _ (changes.kept isNone)
    · rw [ite_eq_right (Ne.symm is), Option.none_or]
      rcases changes.others stream is with same | failed
      · exact old.fresh _ (same ▸ isNone)
      · rw [failed] at isNone; cases isNone
  · intro stream notEarly
    have shows := old.parts stream notEarly
    rw [wholes, server]
    unfold Shows at shows ⊢
    rw [headOf_append, headOf_whole, Option.or_none, shownOf_append, shownOf_whole, List.append_nil]
    exact shows
  · intro stream isEarly
    rw [server]
    exact old.early stream isEarly
  · rw [mayArriveAll_append]
    constructor
    · cases arrived with
      | none => exact trivial
      | some message =>
        obtain ⟨stream, request⟩ := message
        have isNew := allowed_arrivedEvent.1 wf.1
        obtain ⟨rfl, begins⟩ := changes.arrives stream request rfl
        refine ⟨?_, trivial⟩
        cases request with
        | ok r => exact ⟨isNew, fromBefore (begins r rfl)⟩
        | error why => exact isNew
    · cases now with
      | none => exact trivial
      | some r =>
        obtain ⟨fields, content, isStarted, begins⟩ := ofNow r rfl
        refine ⟨⟨fun isArrived => ?_, fun was isWas => ?_⟩, trivial⟩
        · rw [streamIn_append, streamIn_messages, isWhole] at isArrived
          obtain ⟨request, isRequest, hasArrived⟩ := tracks.arrived isArrived
          have isRequest : next.state.client.requests raw.stream = some request := isRequest
          rw [isStarted] at isRequest
          cases isRequest
          exact hasArrived
        · rw [arrivedIn_append, arrivedIn_messages, Option.none_or] at isWas
          refine fromBefore ?_ was isWas
          rcases changes.goesOn fields content isStarted with before | ⟨content', before, more⟩
          · exact .inl before
          · have first := begins.more content'
            exact .inr ⟨fields, content', before, _, first, first.grows begins more⟩

/-- After frames of the client, the state knows what they show. -/
theorem Uploading.Knows.framesUploads {connection : Conn} (frames : List (RawFrame × Bytes)) :
    ∀ {uploading : Uploading hpack.Table} {uploads : List UploadEvent},
      uploading.Knows limits connection uploads →
      ({ uploading with reading := (receiveFrames limits hpack uploading.reading frames).1 } :
          Uploading hpack.Table).Knows limits connection
        (uploads ++ H2.framesUploads limits hpack connection uploading.reading frames) ∧
        MayArriveAll uploads
          (H2.framesUploads limits hpack connection uploading.reading frames) := by
  induction frames with
  | nil => exact fun old => ⟨(List.append_nil _).symm ▸ old, trivial⟩
  | cons frame frames ih =>
    intro uploading uploads old
    obtain ⟨raw, octets⟩ := frame
    unfold receiveFrames H2.framesUploads
    split
    · exact ⟨(List.append_nil _).symm ▸ old, trivial⟩
    · obtain ⟨first, may⟩ := old.receiveRaw (hpack := hpack) raw
      obtain ⟨rest, mayRest⟩ := ih first
      dsimp only at rest mayRest ⊢
      rw [List.append_assoc] at rest
      exact ⟨rest, mayArriveAll_append.2 ⟨may, mayRest⟩⟩

/-- After octets of the client, the state knows what they show. Each event that they add may
arrive. -/
theorem Uploading.Knows.receive {connection : Conn} {uploading : Uploading hpack.Table}
    {uploads : List UploadEvent} (old : uploading.Knows limits connection uploads) (c : Conn)
    (octets : Bytes) :
    (uploading.step limits hpack connection (.recv c octets)).1.Knows limits connection
        (uploads ++ (uploading.step limits hpack connection (.recv c octets)).2) ∧
      MayArriveAll uploads (uploading.step limits hpack connection (.recv c octets)).2 := by
  have same : ∀ {reading : Reading hpack.Table}, reading.state = uploading.reading.state →
      ({ uploading with reading } : Uploading hpack.Table).Knows limits connection uploads :=
    fun {reading} same => by
      obtain ⟨tracks, arriving, fresh, parts, early⟩ := old
      exact ⟨⟨by rw [same]; exact tracks.begun, by rw [same]; exact tracks.hides⟩,
        by rw [same]; exact arriving, by rw [same]; exact fresh, by rw [same]; exact parts,
        by rw [same]; exact early⟩
  have isSame : ({ uploading.reading with received := uploading.reading.received ++ octets } :
      Reading hpack.Table).afterPreface.state = uploading.reading.state := afterPreface_state _
  unfold Uploading.step Reading.receive Reading.receiveUploads
  dsimp only
  generalize ({ uploading.reading with received := uploading.reading.received ++ octets } :
    Reading hpack.Table).afterPreface = arrived at isSame ⊢
  split
  · exact ⟨(List.append_nil _).symm ▸ old, trivial⟩
  · split
    · exact ⟨(List.append_nil _).symm ▸ same isSame, trivial⟩
    · exact (same (reading := { arrived with received := (rawFrames arrived.received).2 })
        isSame).framesUploads (rawFrames arrived.received).1

end Wandler.H2
