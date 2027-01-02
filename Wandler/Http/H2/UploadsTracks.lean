/-
What the state of a connection of HTTP/2 knows of the history with arriving requests.

`Tracks` (`Wandler/Http/H2/HistoryFacts.lean`) says it for the history of complete requests. A
request with an early answer is complete by the state, and not in the history. So the state tracks
the history with such requests in it (`Hides`), and that is enough to show that the history without
them is well-formed.

* `Uploading.Tracks.recv`, `Uploading.Tracks.send`: what the client sends, and what the server may
  send, keep the history well-formed.
-/
module

public import Wandler.Http.H2.UploadsSteps

@[expose] public section

namespace Wandler.H2

variable {Table : Type} {limits : Limits} {hpack : Compression}

/-- `full` is `H` with the requests of the streams `hidden`, and with the responses to them. -/
structure Hides (connection : Conn) (hidden : Nat → Prop) (full H : List Event) : Prop where
  arrived : ∀ stream, ¬ hidden stream →
    (Arrived full ⟨connection, stream⟩ ↔ Arrived H ⟨connection, stream⟩)
  responded : ∀ stream, ¬ hidden stream →
    (Responded full ⟨connection, stream⟩ ↔ Responded H ⟨connection, stream⟩)
  isFull : ∀ stream, hidden stream → Arrived full ⟨connection, stream⟩
  absent : ∀ stream, hidden stream →
    ¬ Arrived H ⟨connection, stream⟩ ∧ ¬ Responded H ⟨connection, stream⟩

/-- What the state of the connection knows of the history `H` of the complete requests. -/
structure Uploading.Tracks (connection : Conn) (uploading : Uploading Table) (H : List Event) :
    Prop where
  /-- The server has begun to answer only requests that are over. -/
  begun : ∀ stream, uploading.reading.state.server.responses stream ≠ .none →
    ¬ uploading.reading.state.client.Idle stream ∧
      ∃ request, uploading.reading.state.client.requests stream = some request ∧ request.Arrived
  /-- The state tracks the history with the requests that have early answers. -/
  hides : ∃ full, H2.Tracks connection uploading.reading.state full ∧
    Hides connection (fun stream => uploading.early stream ≠ none) full H

theorem Uploading.tracks_initial (hpack : Compression) (connection : Conn) :
    (Uploading.initial hpack).Tracks connection [] where
  begun _ h := absurd rfl h
  hides := ⟨[], H2.tracks_initial hpack connection,
    { arrived := fun _ _ => Iff.rfl
      responded := fun _ _ => Iff.rfl
      isFull := fun _ h => absurd rfl h
      absent := fun _ h => absurd rfl h }⟩

/-! ## What the client sends -/

/-- Messages that arrive have names that no message of the history has, also of those that the
history does not have. -/
theorem Hides.arrivals {connection : Conn} {hidden : Nat → Prop}
    (arrived : List (Nat × Except Refusal Request)) :
    ∀ {full H : List Event}, Hides connection hidden full H →
      WfFrom full (arrived.map (arrivedEvent connection)) →
      Hides connection hidden (full ++ arrived.map (arrivedEvent connection))
          (H ++ arrived.map (arrivedEvent connection)) ∧
        WfFrom H (arrived.map (arrivedEvent connection)) := by
  induction arrived with
  | nil => exact fun hides _ => ⟨by simpa using hides, trivial⟩
  | cons message arrived ih =>
    intro full H hides wf
    obtain ⟨stream, request⟩ := message
    obtain ⟨now, later⟩ := wf
    have isNew := allowed_arrivedEvent.1 now
    have notHidden : ¬ hidden stream := fun h => isNew (hides.isFull stream h)
    have next : Hides connection hidden (full ++ [arrivedEvent connection (stream, request)])
        (H ++ [arrivedEvent connection (stream, request)]) :=
      { arrived := fun other isShown => by
          rw [arrived_append, arrived_append, hides.arrived other isShown]
        responded := fun other isShown => by
          rw [responded_append, responded_append, hides.responded other isShown]
        isFull := fun other h => arrived_append.2 (.inl (hides.isFull other h))
        absent := fun other h => by
          rw [arrived_append, responded_append]
          refine ⟨fun some => some.elim (hides.absent other h).1 fun now => ?_,
            fun some => some.elim (hides.absent other h).2 not_responded_arrivedEvent⟩
          exact notHidden (arrived_arrivedEvent.1 now ▸ h) }
    obtain ⟨last, wf⟩ := ih next later
    rw [List.append_assoc, List.append_assoc] at last
    exact ⟨last, allowed_arrivedEvent.2 fun h => isNew ((hides.arrived stream notHidden).2 h), wf⟩

/-- Whatever the client sends, the requests that arrive have new names. -/
theorem Uploading.Tracks.recv {connection : Conn} {uploading : Uploading hpack.Table}
    {H : List Event} (old : uploading.Tracks connection H) (c : Conn) (octets : Bytes) :
    (uploading.step limits hpack connection (.recv c octets)).1.Tracks connection
        (H ++ wholeOf (streamIn (uploading.step limits hpack connection (.recv c octets)).2)) ∧
      WfFrom H
        (wholeOf (streamIn (uploading.step limits hpack connection (.recv c octets)).2)) := by
  obtain ⟨full, tracks, hides⟩ := old.hides
  have events : wholeOf (streamIn (uploading.step limits hpack connection (.recv c octets)).2) =
      (uploading.reading.receive limits hpack octets).2.map (arrivedEvent connection) := by
    rw [show (uploading.step limits hpack connection (.recv c octets)).2 =
      uploading.reading.receiveUploads limits hpack connection octets from rfl,
      streamIn_receiveUploads, wholeOf_whole]
  rw [events]
  obtain ⟨next, wf⟩ := tracks.receive (limits := limits) octets
  obtain ⟨hides, wf⟩ := hides.arrivals _ wf
  refine ⟨⟨fun stream some => ?_, _, next, hides⟩, wf⟩
  have grows := Reading.receive_grows (limits := limits) uploading.reading octets
  have server := uploading.reading.receive_server (limits := limits) octets
  have some : uploading.reading.state.server.responses stream ≠ .none := by
    rw [← server]; exact some
  obtain ⟨opened, request, isRequest, arrived⟩ := old.begun stream some
  exact ⟨grows.not_idle opened, request, grows.requests stream request opened isRequest arrived,
    arrived⟩

/-! ## What the server sends -/

/-- The requests of these streams are over, if they were arriving: the server answers them. -/
noncomputable def ClientSide.answering (limits : Limits) (client : ClientSide Table)
    (streams : List Nat) : ClientSide Table :=
  { client with
    requests := fun stream =>
      if stream ∈ streams then (client.completed limits).requests stream
      else client.requests stream }

/-- The stream `stream` has an early answer, or will have one if the server answers now. -/
def Uploading.hidden (uploading : Uploading Table) (answered stream : Nat) : Prop :=
  uploading.early stream ≠ none ∨
    stream = answered ∧ uploading.reading.state.client.isArriving stream = true

/-- The server may answer a stream, if its request is taken for complete. The state in which the
request is over tracks the history with this request. -/
theorem Uploading.Tracks.answers {connection : Conn} {uploading : Uploading Table}
    {H : List Event} (old : uploading.Tracks connection H) {stream : Nat} {method : Bytes}
    (answers : State.Answers
      { uploading.reading.state with
        client := uploading.reading.state.client.completed limits } stream method) :
    State.Answers
        { uploading.reading.state with
          client := uploading.reading.state.client.answering limits [stream] } stream method ∧
      ∃ full, H2.Tracks connection
          { uploading.reading.state with
            client := uploading.reading.state.client.answering limits [stream] } full ∧
        Hides connection (uploading.hidden stream) full H := by
  have now : State.Answers
        { uploading.reading.state with
          client := uploading.reading.state.client.answering limits [stream] } stream method := by
    refine ⟨answers.opened, ?_, answers.heard⟩
    obtain ⟨request, isRequest, arrived⟩ := answers.arrived
    refine ⟨request, ?_, arrived⟩
    unfold ClientSide.answering
    dsimp only
    rw [ite_eq_left List.mem_cons_self]; exact isRequest
  refine ⟨now, ?_⟩
  obtain ⟨full, tracks, hides⟩ := old.hides
  obtain ⟨request, isRequest, arrived, isMethod⟩ := answers.arrived
  cases isArriving : uploading.reading.state.client.isArriving stream with
  | false =>
    have same : uploading.reading.state.client.answering limits [stream] =
        uploading.reading.state.client := by
      have each : ∀ other, (if other ∈ [stream] then
            (uploading.reading.state.client.completed limits).requests other
          else uploading.reading.state.client.requests other) =
          uploading.reading.state.client.requests other := by
        intro other
        split
        · next mem =>
          cases List.mem_singleton.1 mem
          unfold ClientSide.isArriving at isArriving
          unfold ClientSide.completed
          dsimp only
          split
          · next isStarted => rw [isStarted] at isArriving; cases isArriving
          · rfl
        · rfl
      unfold ClientSide.answering
      rw [funext each]
    rw [same]
    have sameHidden : uploading.hidden stream = fun other => uploading.early other ≠ none := by
      funext other
      refine propext ⟨fun h => h.elim id fun ⟨is, arriving⟩ => ?_, .inl⟩
      rw [is, isArriving] at arriving; cases arriving
    rw [sameHidden]
    exact ⟨full, tracks, hides⟩
  | true =>
    obtain ⟨fields, content, isStarted⟩ : ∃ fields content,
        uploading.reading.state.client.requests stream = some (.started fields content) := by
      unfold ClientSide.isArriving at isArriving
      split at isArriving
      · next isStarted => exact ⟨_, _, isStarted⟩
      · cases isArriving
    obtain ⟨r, begins⟩ : ∃ r, beginning limits fields content = some r := by
      cases isBeginning : beginning limits fields content with
      | some r => exact ⟨r, rfl⟩
      | none =>
        unfold ClientSide.completed at isRequest
        dsimp only at isRequest
        rw [isStarted] at isRequest
        dsimp only at isRequest
        rw [isBeginning] at isRequest
        cases isRequest
        exact absurd arrived id
    have wasNot : ∀ before, uploading.reading.state.client.requests stream = some before →
        ¬ before.Arrived := fun before isBefore => by
      rw [isStarted] at isBefore; cases isBefore; exact id
    have requests : (uploading.reading.state.client.answering limits [stream]).requests =
        fun other => if other = stream then some (.arrived (.ok r))
          else uploading.reading.state.client.requests other := by
      funext other
      unfold ClientSide.answering
      dsimp only
      by_cases is : other = stream
      · rw [ite_eq_left (List.mem_singleton.2 is), ite_eq_left is, is]
        unfold ClientSide.completed
        dsimp only
        rw [isStarted]
        dsimp only
        rw [begins]
        rfl
      · rw [ite_eq_right fun mem => is (List.mem_singleton.1 mem), ite_eq_right is]
    obtain ⟨next, -⟩ := tracks.ends (request := .ok r)
      (client := uploading.reading.state.client.answering limits [stream]) (Nat.le_refl _)
      (tracks.opened stream _ isStarted) requests wasNot
    have heard : uploading.reading.state.server.hears stream (.ok r) = some (stream, .ok r) := by
      unfold ServerSide.hears
      exact ite_eq_right answers.heard
    rw [heard] at next
    have notYet : ¬ Arrived full ⟨connection, stream⟩ := fun isArrived => by
      obtain ⟨before, isBefore, hasArrived⟩ := tracks.arrived stream isArrived
      exact wasNot before isBefore hasArrived
    have notEnded : ¬ Responded full ⟨connection, stream⟩ := fun isResponded => by
      have ended := (tracks.responded stream).1 isResponded
      obtain ⟨-, before, isBefore, hasArrived⟩ := old.begun stream (by rw [ended]; exact nofun)
      exact wasNot before isBefore hasArrived
    have shown : uploading.early stream = none := by
      cases isEarly : uploading.early stream with
      | none => rfl
      | some left => exact absurd (hides.isFull stream (by rw [isEarly]; exact nofun)) notYet
    refine ⟨_, next, ?_, ?_, ?_, ?_⟩
    · intro other isShown
      have ne : other ≠ stream := fun is => isShown (.inr ⟨is, is ▸ isArriving⟩)
      simp only [Option.toList_some, List.map_cons, List.map_nil]
      rw [arrived_append, ← hides.arrived other fun h => isShown (.inl h)]
      exact ⟨fun h => h.elim id fun now => absurd (arrived_arrivedEvent.1 now) ne, .inl⟩
    · intro other isShown
      simp only [Option.toList_some, List.map_cons, List.map_nil]
      rw [responded_append, ← hides.responded other fun h => isShown (.inl h)]
      exact ⟨fun h => h.elim id fun now => absurd now not_responded_arrivedEvent, .inl⟩
    · intro other isHidden
      simp only [Option.toList_some, List.map_cons, List.map_nil]
      rw [arrived_append]
      rcases isHidden with wasHidden | ⟨is, -⟩
      · exact .inl (hides.isFull other wasHidden)
      · exact .inr (arrived_arrivedEvent.2 is)
    · intro other isHidden
      rcases isHidden with wasHidden | ⟨is, -⟩
      · exact hides.absent other wasHidden
      · have isShown : ¬ uploading.early other ≠ none := fun h => h (is ▸ shown)
        rw [← hides.arrived other isShown, ← hides.responded other isShown, is]
        exact ⟨notYet, notEnded⟩

/-- The parts that a piece shows are of the response that it is about. If the response had not begun,
the first is its head. -/
theorem Sends.parts_of {state : State hpack.Table} {piece : Piece} {server : ServerSide hpack.Table}
    {parts : List (Nat × Part)} (sends : Sends hpack state piece server parts) (one : parts ≠ []) :
    ∃ stream method, piece.responds = some stream ∧ state.Answers stream method ∧
      (∀ part ∈ parts, part.1 = stream) ∧
      (state.server.responses stream ≠ .none ∨
        ∃ status fields rest, parts = (stream, .head status fields) :: rest) := by
  have ofData : ∀ {stream : Nat} {data : Bytes}, ∀ part ∈ dataPart stream data,
      part.1 = stream := fun {stream data} part mem => by
    unfold dataPart at mem
    split at mem
    · cases mem
    · cases List.mem_singleton.1 mem; rfl
  cases sends with
  | responseHead _ answers =>
    exact ⟨_, _, rfl, answers, fun part mem => by cases List.mem_singleton.1 mem; rfl,
      .inr ⟨_, _, _, rfl⟩⟩
  | responseWithoutContent _ answers =>
    refine ⟨_, _, rfl, answers, fun part mem => ?_, .inr ⟨_, _, _, rfl⟩⟩
    rcases List.mem_cons.1 mem with same | mem
    · cases same; rfl
    · cases List.mem_singleton.1 mem; rfl
  | content _ answers isStarted =>
    exact ⟨_, _, rfl, answers, ofData, .inl (by rw [isStarted]; exact nofun)⟩
  | lastContent _ answers isStarted =>
    refine ⟨_, _, rfl, answers, fun part mem => ?_, .inl (by rw [isStarted]; exact nofun)⟩
    rcases List.mem_append.1 mem with mem | mem
    · exact ofData part mem
    · cases List.mem_singleton.1 mem; rfl
  | _ => exact absurd rfl one

/-- A response begins only if the server may answer the stream. -/
theorem Sends.begins {state : State hpack.Table} {piece : Piece} {server : ServerSide hpack.Table}
    {parts : List (Nat × Part)} (sends : Sends hpack state piece server parts) (stream : Nat)
    (some : server.responses stream ≠ .none) :
    state.server.responses stream ≠ .none ∨ ∃ method, state.Answers stream method := by
  have set : ∀ {other : Nat} {after : ResponseState},
      (if stream = other then after else state.server.responses stream) ≠ .none →
      state.server.responses stream ≠ .none ∨ stream = other := fun {other after} h => by
    by_cases is : stream = other
    · exact .inr is
    · rw [ite_eq_right is] at h; exact .inl h
  cases sends with
  | responseHead _ answers => exact (set some).imp id fun is => ⟨_, is ▸ answers⟩
  | responseWithoutContent _ answers => exact (set some).imp id fun is => ⟨_, is ▸ answers⟩
  | content _ answers => exact (set some).imp id fun is => ⟨_, is ▸ answers⟩
  | lastContent _ answers => exact (set some).imp id fun is => ⟨_, is ▸ answers⟩
  | _ => exact .inl some

/-- The parts of an early answer are no events of the history of complete requests, and the answer
stays early. -/
theorem partEvents_hidden (connection : Conn) (client : ClientSide Table) {stream : Nat}
    (parts : List (Nat × Part)) :
    ∀ early : Nat → Option Seen, (∀ part ∈ parts, part.1 = stream) →
      client.isArriving stream = true ∨ early stream ≠ none →
      (early stream ≠ none ∨ ∃ status fields rest, parts = (stream, .head status fields) :: rest) →
      streamIn (partEvents connection client early parts).2 = [] ∧
        (∀ other, other ≠ stream → (partEvents connection client early parts).1 other =
          early other) ∧
        (partEvents connection client early parts).1 stream ≠ none := by
  induction parts with
  | nil =>
    intro early _ _ start
    exact ⟨rfl, fun _ _ => rfl, start.elim id fun ⟨_, _, _, same⟩ => by cases same⟩
  | cons part parts ih =>
    intro early all isHidden start
    obtain ⟨other, part⟩ := part
    obtain rfl : other = stream := all _ List.mem_cons_self
    have next : seenWith (early other) part ≠ none := by
      rcases start with isEarly | ⟨status, fields, rest, same⟩
      · cases isLeft : early other with
        | none => exact absurd isLeft isEarly
        | some left => cases part <;> exact nofun
      · cases same; exact nofun
    obtain ⟨quiet, others, stays⟩ := ih
      (fun stream => if stream = other then seenWith (early other) part else early stream)
      (fun part mem => all part (List.mem_cons_of_mem _ mem))
      (.inr (by rw [ite_eq_left rfl]; exact next))
      (.inl (by rw [ite_eq_left rfl]; exact next))
    have goes : (client.isArriving other || (early other).isSome) = true := by
      rcases isHidden with arriving | isEarly
      · rw [arriving]; rfl
      · rw [Option.isSome_iff_ne_none.2 isEarly, Bool.or_true]
    unfold partEvents
    rw [ite_eq_left goes]
    dsimp only
    refine ⟨?_, fun stream ne => by rw [others stream ne]; exact ite_eq_right ne, stays⟩
    rw [streamIn_append, quiet, List.append_nil]
    cases seenWith (early other) part <;> rfl

/-- The parts of a response to a complete request are events of the history with parts. -/
theorem partEvents_shown (connection : Conn) (client : ClientSide Table) {stream : Nat}
    (early : Nat → Option Seen) (parts : List (Nat × Part)) (all : ∀ part ∈ parts, part.1 = stream)
    (notArriving : client.isArriving stream = false) (notEarly : early stream = none) :
    partEvents connection client early parts =
      (early, (sentParts connection false parts).map .stream) := by
  induction parts with
  | nil => rfl
  | cons part parts ih =>
    obtain ⟨other, part⟩ := part
    obtain rfl : other = stream := all _ List.mem_cons_self
    unfold partEvents
    rw [notArriving, notEarly, ih fun part mem => all part (List.mem_cons_of_mem _ mem)]
    simp [sentParts]

/-- The events of parts are responses to the streams of the parts. -/
theorem mem_sentEvent {connection : Conn} {parts : List (Nat × Part)} {e : Event}
    (mem : e ∈ sentEvent connection false parts) :
    ∃ part ∈ parts, ∃ v, e = .resp ⟨connection, part.1⟩ v := by
  have mem : e ∈ responsesOf connection parts := by simpa [sentEvent] using mem
  induction parts with
  | nil => cases mem
  | cons part parts ih =>
    obtain ⟨stream, part⟩ := part
    have later : e ∈ responsesOf connection parts → ∃ part' ∈ (stream, part) :: parts,
        ∃ v, e = .resp ⟨connection, part'.1⟩ v := fun mem => by
      obtain ⟨part', mem, same⟩ := ih (by simpa [sentEvent] using mem) mem
      exact ⟨part', List.mem_cons_of_mem _ mem, same⟩
    cases part with
    | ended v =>
      rcases List.mem_cons.1 mem with same | mem
      · exact ⟨_, List.mem_cons_self, v, same⟩
      · exact later mem
    | _ => exact later mem

/-- Responses to a stream that is not hidden are allowed in the history without the hidden
streams. -/
theorem Hides.responses {connection : Conn} {hidden : Nat → Prop} {stream : Nat}
    (isShown : ¬ hidden stream) (events : List Event) :
    ∀ {full H : List Event}, Hides connection hidden full H →
      (∀ e ∈ events, ∃ v, e = .resp ⟨connection, stream⟩ v) → WfFrom full events →
      Hides connection hidden (full ++ events) (H ++ events) ∧ WfFrom H events := by
  induction events with
  | nil => exact fun hides _ _ => ⟨by simpa using hides, trivial⟩
  | cons e events ih =>
    intro full H hides all wf
    obtain ⟨v, rfl⟩ := all e List.mem_cons_self
    obtain ⟨now, later⟩ := wf
    have next : Hides connection hidden (full ++ [.resp ⟨connection, stream⟩ v])
        (H ++ [.resp ⟨connection, stream⟩ v]) :=
      { arrived := fun other h => by rw [arrived_append, arrived_append, hides.arrived other h]
        responded := fun other h => by
          rw [responded_append, responded_append, hides.responded other h]
        isFull := fun other h => arrived_append.2 (.inl (hides.isFull other h))
        absent := fun other h => by
          rw [arrived_append, responded_append]
          refine ⟨fun some => some.elim (hides.absent other h).1 not_arrived_resp,
            fun some => some.elim (hides.absent other h).2 fun now => ?_⟩
          exact isShown (responded_resp.1 now ▸ h) }
    obtain ⟨last, wf⟩ := ih next (fun e mem => all e (List.mem_cons_of_mem _ mem)) later
    rw [List.append_assoc, List.append_assoc] at last
    exact ⟨last, ⟨(hides.arrived stream isShown).1 now.1,
      fun h => now.2 ((hides.responded stream isShown).2 h)⟩, wf⟩

theorem ClientSide.completed_arrived {client : ClientSide Table} {stream : Nat}
    {request : RequestState} (isRequest : client.requests stream = some request)
    (arrived : request.Arrived) : (client.completed limits).requests stream = some request := by
  unfold ClientSide.completed
  dsimp only
  rw [isRequest]
  cases request with
  | started => exact absurd arrived id
  | _ => rfl

/-- The server has begun to answer only requests that are over. -/
def Uploading.Begun (uploading : Uploading Table) : Prop :=
  ∀ stream, uploading.reading.state.server.responses stream ≠ .none →
    ∃ request, uploading.reading.state.client.requests stream = some request ∧ request.Arrived

/-- What the server may send when the requests that are arriving are taken for complete, it may send
when only those are over that it answers. -/
theorem Uploading.Begun.answered {uploading : Uploading hpack.Table} (old : uploading.Begun)
    {piece : Piece} {server : ServerSide hpack.Table} {parts : List (Nat × Part)}
    (sends : Sends hpack
      { uploading.reading.state with
        client := uploading.reading.state.client.completed limits } piece server parts) :
    Sends hpack
      { uploading.reading.state with
        client := uploading.reading.state.client.answering limits (parts.map (·.1)) }
      piece server parts := by
  have same : ∀ stream, (stream ∈ parts.map (·.1) ∨
        uploading.reading.state.server.responses stream ≠ .none) →
      (uploading.reading.state.client.answering limits (parts.map (·.1))).requests stream =
        (uploading.reading.state.client.completed limits).requests stream := by
    intro stream over
    unfold ClientSide.answering
    dsimp only
    split
    · rfl
    · next notMem =>
      obtain ⟨request, isRequest, arrived⟩ := old stream (over.resolve_left notMem)
      rw [isRequest, ClientSide.completed_arrived isRequest arrived]
  refine sends.with_requests
    (requests := (uploading.reading.state.client.answering limits (parts.map (·.1))).requests)
    (fun stream method responds shows answers => ⟨answers.opened, ?_, answers.heard⟩)
    fun stream isEnded blameless => blameless.imp id fun ⟨request, isRequest, served⟩ =>
      ⟨request, (same stream (.inr (by rw [isEnded]; exact nofun))).trans isRequest, served⟩
  obtain ⟨request, isRequest, rest⟩ := answers.arrived
  refine ⟨request, (same stream (shows.imp (fun one => ?_) id)).trans isRequest, rest⟩
  obtain ⟨its, _, isIts, _, all, -⟩ := sends.parts_of one
  cases isIts.symm.trans responds
  obtain ⟨part, more, rfl⟩ := List.exists_cons_of_ne_nil one
  exact List.mem_map.2 ⟨part, List.mem_cons_self, all part List.mem_cons_self⟩

/-- What a piece of the server does, if it may send the piece by the requests that are arriving, taken
for complete. The responses to complete requests keep the history well-formed. -/
theorem Uploading.Tracks.sends {connection : Conn} {uploading : Uploading hpack.Table}
    {H : List Event} (old : uploading.Tracks connection H) {piece : Piece}
    {server : ServerSide hpack.Table} {parts : List (Nat × Part)}
    (sends : Sends hpack
      { uploading.reading.state with
        client := uploading.reading.state.client.completed limits } piece server parts) :
    Uploading.Tracks connection
        { reading := { uploading.reading with
            state :=
              { client := uploading.reading.state.client.answering limits (parts.map (·.1))
                server } }
          early := (partEvents connection uploading.reading.state.client uploading.early parts).1 }
        (H ++ wholeOf (streamIn
          (partEvents connection uploading.reading.state.client uploading.early parts).2)) ∧
      WfFrom H (wholeOf (streamIn
        (partEvents connection uploading.reading.state.client uploading.early parts).2)) := by
  have onAnswered := Uploading.Begun.answered (uploading := uploading)
    (fun stream some => (old.begun stream some).2) sends
  have begun : ∀ stream, server.responses stream ≠ .none →
      ¬ uploading.reading.state.client.Idle stream ∧
        ∃ request, (uploading.reading.state.client.answering limits (parts.map (·.1))).requests
          stream = some request ∧ request.Arrived := by
    intro stream some
    rcases onAnswered.begins stream some with before | ⟨method, answers⟩
    · obtain ⟨opened, request, isRequest, arrived⟩ := old.begun stream before
      refine ⟨opened, request, ?_, arrived⟩
      unfold ClientSide.answering
      dsimp only
      split
      · exact ClientSide.completed_arrived isRequest arrived
      · exact isRequest
    · obtain ⟨request, isRequest, arrived, -⟩ := answers.arrived
      exact ⟨answers.opened, request, isRequest, arrived⟩
  by_cases one : parts = []
  · subst one
    obtain ⟨full, tracks, hides⟩ := old.hides
    change Sends hpack uploading.reading.state piece server [] at onAnswered
    obtain ⟨next, -⟩ := tracks.sends (connection := connection) onAnswered
    rw [sentEvent_nil, List.append_nil] at next
    refine ⟨⟨begun, full, next, ?_⟩, trivial⟩
    exact (List.append_nil H).symm ▸ hides
  · obtain ⟨stream, method, responds, answers, all, start⟩ := sends.parts_of one
    obtain ⟨-, full, tracks, hides⟩ := old.answers answers
    have same : uploading.reading.state.client.answering limits (parts.map (·.1)) =
        uploading.reading.state.client.answering limits [stream] := by
      have mem : ∀ other, other ∈ parts.map (·.1) ↔ other ∈ [stream] := by
        intro other
        rw [List.mem_singleton, List.mem_map]
        constructor
        · rintro ⟨part, mem, rfl⟩; exact all part mem
        · rintro rfl
          obtain ⟨part, more, rfl⟩ := List.exists_cons_of_ne_nil one
          exact ⟨part, List.mem_cons_self, all part List.mem_cons_self⟩
      unfold ClientSide.answering
      simp only [mem]
    rw [same] at onAnswered begun ⊢
    obtain ⟨next, wf⟩ := tracks.sends (connection := connection) onAnswered
    have ofStream : ∀ e ∈ sentEvent connection false parts,
        ∃ v, e = .resp ⟨connection, stream⟩ v := fun e mem => by
      obtain ⟨part, isPart, v, rfl⟩ := mem_sentEvent mem
      exact ⟨v, by rw [all part isPart]⟩
    by_cases isHidden : uploading.hidden stream stream
    · have start : uploading.early stream ≠ none ∨
          ∃ status fields rest, parts = (stream, .head status fields) :: rest := by
        refine start.imp (fun begun => isHidden.resolve_right fun arriving => ?_) id
        obtain ⟨-, request, isRequest, arrived⟩ := old.begun stream begun
        have arriving := arriving.2
        unfold ClientSide.isArriving at arriving
        rw [isRequest] at arriving
        cases request with
        | started => exact absurd arrived id
        | _ => cases arriving
      obtain ⟨quiet, others, stays⟩ := partEvents_hidden connection
        uploading.reading.state.client parts uploading.early all
        (isHidden.symm.imp (·.2) id) start
      · rw [quiet]
        refine ⟨⟨begun, _, next, ?_⟩, trivial⟩
        have iff : ∀ other, (partEvents connection uploading.reading.state.client uploading.early
            parts).1 other ≠ none ↔ uploading.hidden stream other := by
          intro other
          by_cases is : other = stream
          · rw [is]; exact ⟨fun _ => isHidden, fun _ => stays⟩
          · rw [others other is]
            exact ⟨.inl, fun h => h.elim id fun now => absurd now.1 is⟩
        have noArrivals : ∀ i, ¬ Arrived (sentEvent connection false parts) i := by
          rintro i (⟨r, mem⟩ | ⟨why, mem⟩) <;> (obtain ⟨_, same⟩ := ofStream _ mem; cases same)
        rw [show wholeOf [] = [] from rfl, List.append_nil]
        exact
          { arrived := fun other h => by
              rw [iff] at h
              rw [arrived_append, ← hides.arrived other h]
              exact ⟨fun h => h.elim id fun now => absurd now (noArrivals _), .inl⟩
            responded := fun other h => by
              rw [iff] at h
              rw [responded_append, ← hides.responded other h]
              refine ⟨fun some => some.elim id fun ⟨v, mem⟩ => ?_, .inl⟩
              obtain ⟨_, same⟩ := ofStream _ mem
              cases same
              exact absurd isHidden h
            isFull := fun other h =>
              arrived_append.2 (.inl (hides.isFull other ((iff other).1 h)))
            absent := fun other h => hides.absent other ((iff other).1 h) }
    · have notEarly : uploading.early stream = none := by
        cases isEarly : uploading.early stream with
        | none => rfl
        | some left => exact absurd (.inl (by rw [isEarly]; exact nofun)) isHidden
      have notArriving : uploading.reading.state.client.isArriving stream = false := by
        cases arriving : uploading.reading.state.client.isArriving stream with
        | false => rfl
        | true => exact absurd (.inr ⟨rfl, arriving⟩) isHidden
      rw [partEvents_shown connection uploading.reading.state.client uploading.early parts all
        notArriving notEarly]
      dsimp only
      rw [streamIn_stream, wholeOf_sentParts]
      have sameHidden : uploading.hidden stream = fun other => uploading.early other ≠ none := by
        funext other
        refine propext ⟨fun h => h.elim id fun ⟨is, arriving⟩ => ?_, .inl⟩
        rw [is, notArriving] at arriving; cases arriving
      obtain ⟨hides, wf⟩ := hides.responses isHidden _ ofStream wf
      rw [sameHidden] at hides
      exact ⟨⟨begun, _, next, hides⟩, wf⟩

/-- A frame that the server may send keeps the history of complete requests well-formed. -/
theorem Uploading.Tracks.sendRaw {connection : Conn} {uploading : Uploading hpack.Table}
    {H : List Event} (old : uploading.Tracks connection H) {raw : RawFrame} {octets : Bytes}
    (clean : (uploading.sendRaw limits hpack connection raw octets).1.reading.junk = false) :
    (uploading.sendRaw limits hpack connection raw octets).1.Tracks connection
        (H ++ wholeOf (streamIn (uploading.sendRaw limits hpack connection raw octets).2)) ∧
      WfFrom H (wholeOf (streamIn
        (uploading.sendRaw limits hpack connection raw octets).2)) := by
  have quiet : ∀ (sending : Option Unfinished) (junk : Bool),
      Uploading.Tracks connection
        { reading := { uploading.reading with
            state := { uploading.reading.state with
              client := uploading.reading.state.client.answering limits [] }
            sending, junk }
          early := uploading.early } (H ++ []) := fun sending junk => by
    rw [List.append_nil]
    exact ⟨old.begun, old.hides⟩
  unfold Uploading.sendRaw at clean ⊢
  dsimp only at clean ⊢
  generalize result : H2.sendRaw hpack
    { uploading.reading with
      state := { uploading.reading.state with
        client := uploading.reading.state.client.completed limits } } raw octets = step
    at clean ⊢
  unfold H2.sendRaw at result
  split at result
  · subst result; cases clean
  · split at result
    · split at result
      · subst result; cases clean
      · subst result
        dsimp only at clean ⊢
        rw [clean]
        exact ⟨quiet _ false, trivial⟩
      · split at result
        · subst result; cases clean
        · next isSend =>
          subst result
          dsimp only at clean ⊢
          rw [clean]
          obtain ⟨next, wf⟩ := old.sends (sends_of_send isSend)
          simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
          exact ⟨⟨next.begun, next.hides⟩, wf⟩
    · subst result; cases clean

theorem Uploading.sendFrames_junk {connection : Conn} {uploading : Uploading hpack.Table}
    (junk : uploading.reading.junk = true) (frames : List (RawFrame × Bytes)) :
    uploading.sendFrames limits hpack connection frames = (uploading, []) := by
  cases frames <;> simp [Uploading.sendFrames, junk]

theorem Uploading.Tracks.sendFrames {connection : Conn} (frames : List (RawFrame × Bytes)) :
    ∀ {uploading : Uploading hpack.Table} {H : List Event}, uploading.Tracks connection H →
      (uploading.sendFrames limits hpack connection frames).1.reading.junk = false →
      (uploading.sendFrames limits hpack connection frames).1.Tracks connection
          (H ++ wholeOf (streamIn (uploading.sendFrames limits hpack connection frames).2)) ∧
        WfFrom H (wholeOf (streamIn
          (uploading.sendFrames limits hpack connection frames).2)) := by
  induction frames with
  | nil => exact fun old _ => ⟨(List.append_nil _).symm ▸ old, trivial⟩
  | cons frame frames ih =>
    intro uploading H old clean
    obtain ⟨raw, octets⟩ := frame
    unfold Uploading.sendFrames at clean ⊢
    split at clean
    · next junk => rw [junk] at clean; cases clean
    · next notJunk =>
      rw [ite_eq_right notJunk]
      dsimp only at clean ⊢
      have now : (uploading.sendRaw limits hpack connection raw octets).1.reading.junk = false := by
        cases isJunk : (uploading.sendRaw limits hpack connection raw octets).1.reading.junk with
        | false => rfl
        | true => rw [Uploading.sendFrames_junk isJunk, isJunk] at clean; cases clean
      obtain ⟨first, wf⟩ := old.sendRaw now
      obtain ⟨rest, wfRest⟩ := ih first clean
      rw [streamIn_append, wholeOf_append, ← List.append_assoc]
      exact ⟨rest, (wfFrom_append _ _ _).2 ⟨wf, wfRest⟩⟩

/-- **The history of complete requests stays well-formed**, also with early answers: if the server
sends what it may send, its responses go to requests that have arrived and have no response yet, and
early answers are to requests that are not in this history. -/
theorem Uploading.Tracks.step {connection : Conn} {uploading : Uploading hpack.Table}
    {H : List Event} (old : uploading.Tracks connection H) (e : NetEvent)
    (clean : (uploading.step limits hpack connection e).1.reading.junk = false) :
    (uploading.step limits hpack connection e).1.Tracks connection
        (H ++ wholeOf (streamIn (uploading.step limits hpack connection e).2)) ∧
      WfFrom H (wholeOf (streamIn (uploading.step limits hpack connection e).2)) := by
  cases e with
  | recv c octets => exact old.recv c octets
  | accept c => exact ⟨(List.append_nil _).symm ▸ old, trivial⟩
  | close c => exact ⟨(List.append_nil _).symm ▸ old, trivial⟩
  | send c octets =>
    unfold Uploading.step at clean ⊢
    dsimp only at clean ⊢
    split at clean
    · next junk => rw [junk] at clean; cases clean
    · next notJunk =>
      rw [ite_eq_right notJunk]
      exact Uploading.Tracks.sendFrames _ ⟨old.begun, old.hides⟩ clean

end Wandler.H2
