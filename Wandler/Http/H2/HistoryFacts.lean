/-
The HTTP history of connections that speak HTTP/2 is well-formed unless the server sends what it
may not send.

* `wf_recv`: whatever a client sends, a well-formed history stays well-formed.
* `wf_send`: what the server sends keeps it well-formed, if none of it is junk.
* `wf_h2Of_iff`: so a history is well-formed exactly if it has no junk. Only the server can make
  it ill-formed, and only by sending octets that are not frames or a frame that `Sends` does not
  allow.
* `wf_send_frame`: what a proof about a server uses. A frame that `Sends` allows adds the response
  that it completes to the history, and nothing else.

The proofs rest on `Tracks`, which says what the state of a connection knows of the history: which
requests have arrived and which responses have left. `tracks_h2Of` says that it holds after every
history of octets, and `Tracks.receives` and `Tracks.sends` that every rule of `Receives` and of
`Sends` keeps it.
-/
module

public import Wandler.Http.H2.History

@[expose] public section

namespace Wandler.H2

variable {Table : Type}

/-! ## The history, one network event at a time -/

/-- The readings of the connections after the network events `history`. -/
noncomputable def readingsFrom (limits : Limits) (hpack : Compression)
    (readings : Conn → Reading hpack.Table) :
    List NetEvent → Conn → Reading hpack.Table
  | [] => readings
  | .recv connection octets :: history =>
    readingsFrom limits hpack
      (fun other =>
        if other = connection then ((readings connection).receive limits hpack octets).1
        else readings other)
      history
  | .send connection octets :: history =>
    readingsFrom limits hpack
      (fun other =>
        if other = connection then ((readings connection).send hpack connection octets).1
        else readings other)
      history
  | .accept _ :: history => readingsFrom limits hpack readings history
  | .close _ :: history => readingsFrom limits hpack readings history

/-- The readings of the connections after a history of octets. -/
noncomputable def readingsAfter (limits : Limits) (hpack : Compression) (history : List NetEvent) :
    Conn → Reading hpack.Table :=
  readingsFrom limits hpack (fun _ => Reading.initial hpack) history

variable {limits : Limits} {hpack : Compression}

theorem h2From_append (readings : Conn → Reading hpack.Table) (history later : List NetEvent) :
    h2From limits hpack readings (history ++ later) =
      h2From limits hpack readings history ++
        h2From limits hpack (readingsFrom limits hpack readings history) later := by
  induction history generalizing readings with
  | nil => rfl
  | cons event history ih =>
    cases event with
    | accept connection => exact ih readings
    | close connection => exact ih readings
    | recv connection octets =>
      simp only [List.cons_append, h2From, readingsFrom, ih, List.append_assoc]
    | send connection octets =>
      simp only [List.cons_append, h2From, readingsFrom, ih, List.append_assoc]

theorem readingsFrom_append (readings : Conn → Reading hpack.Table)
    (history later : List NetEvent) :
    readingsFrom limits hpack readings (history ++ later) =
      readingsFrom limits hpack (readingsFrom limits hpack readings history) later := by
  induction history generalizing readings with
  | nil => rfl
  | cons event history ih =>
    cases event <;> simp only [List.cons_append, readingsFrom, ih]

/-- What one more network event adds to the history. -/
theorem h2Of_snoc (history : List NetEvent) (event : NetEvent) :
    h2Of limits hpack (history ++ [event]) =
      h2Of limits hpack history ++
        h2From limits hpack (readingsAfter limits hpack history) [event] :=
  h2From_append _ history [event]

theorem readingsAfter_snoc (history : List NetEvent) (event : NetEvent) :
    readingsAfter limits hpack (history ++ [event]) =
      readingsFrom limits hpack (readingsAfter limits hpack history) [event] :=
  readingsFrom_append _ history [event]

/-! ## What the state knows of the history -/

/-- What the state of the connection `connection` knows of its part of the history `H`: the
requests that have arrived on it and the responses that have left on it. -/
structure Tracks (connection : Conn) (state : State Table) (H : List Event) : Prop where
  /-- 5.1.1: the client has opened every stream that has a request. -/
  opened : ∀ stream request, state.client.requests stream = some request →
    stream ≤ state.client.lastStream
  /-- A request that is in the history has arrived, by the state. -/
  arrived : ∀ stream, Arrived H ⟨connection, stream⟩ →
    ∃ request, state.client.requests stream = some request ∧ request.Arrived
  /-- A request that the server may answer is in the history. -/
  answers : ∀ stream method, state.Answers stream method → Arrived H ⟨connection, stream⟩
  /-- A response is in the history exactly if it has ended, by the state. -/
  responded : ∀ stream,
    Responded H ⟨connection, stream⟩ ↔ state.server.responses stream = .ended

theorem responded_append {H H' : List Event} {i : ReqId} :
    Responded (H ++ H') i ↔ Responded H i ∨ Responded H' i := by
  simp only [Responded, List.mem_append]
  constructor
  · rintro ⟨v, h | h⟩
    · exact .inl ⟨v, h⟩
    · exact .inr ⟨v, h⟩
  · rintro (⟨v, h⟩ | ⟨v, h⟩)
    · exact ⟨v, .inl h⟩
    · exact ⟨v, .inr h⟩

theorem not_arrived_nil {i : ReqId} : ¬ Arrived [] i := by
  rintro (⟨_, h⟩ | ⟨_, h⟩) <;> cases h

theorem not_responded_nil {i : ReqId} : ¬ Responded [] i := by
  rintro ⟨_, h⟩
  cases h

/-- A connection that is accepted, and a history without events. -/
theorem tracks_initial (hpack : Compression) (connection : Conn) :
    Tracks connection (State.initial hpack) [] where
  opened _ _ h := by cases h
  arrived _ h := absurd h not_arrived_nil
  answers _ _ h := by obtain ⟨_, h, _⟩ := h.arrived; cases h
  responded _ := ⟨fun h => absurd h not_responded_nil, fun h => by cases h⟩

/-- A step of the client. The requests that had arrived have arrived. A request that the server
may answer after the step had arrived before it, or arrives with the new events. -/
theorem Tracks.client {connection : Conn} {state : State Table} {client : ClientSide Table}
    {H new : List Event} (old : Tracks connection state H)
    (opened : ∀ stream request, client.requests stream = some request →
      stream ≤ client.lastStream)
    (kept : ∀ stream before, state.client.requests stream = some before → before.Arrived →
      client.requests stream = some before)
    (fresh : ∀ stream request, client.requests stream = some request → request.Arrived →
      ¬ state.server.Ignores stream →
      state.client.requests stream = some request ∨ Arrived new ⟨connection, stream⟩)
    (arrivals : ∀ stream, Arrived new ⟨connection, stream⟩ →
      ∃ request, client.requests stream = some request ∧ request.Arrived)
    (noResponses : ∀ i, ¬ Responded new i) :
    Tracks connection { state with client } (H ++ new) where
  opened := opened
  arrived stream isArrived := by
    rcases arrived_append.1 isArrived with before | now
    · obtain ⟨request, isRequest, hasArrived⟩ := old.arrived stream before
      exact ⟨request, kept stream request isRequest hasArrived, hasArrived⟩
    · exact arrivals stream now
  answers stream method answers := by
    obtain ⟨request, isRequest, hasArrived, isMethod⟩ := answers.arrived
    rcases fresh stream request isRequest hasArrived answers.heard with was | now
    · refine arrived_append.2 (.inl (old.answers stream method
        ⟨fun idle => ?_, ⟨request, was, hasArrived, isMethod⟩, answers.heard⟩))
      rcases idle with server | above
      · exact answers.opened (.inl server)
      · exact Nat.not_lt.2 (old.opened stream request was) above
    · exact arrived_append.2 (.inr now)
  responded stream := by
    rw [responded_append]
    exact ⟨fun h => h.elim (old.responded stream).1 fun now => absurd now (noResponses _),
      fun h => .inl ((old.responded stream).2 h)⟩

/-- A step of the client that leaves the requests as they are. -/
theorem Tracks.sameRequests {connection : Conn} {state : State Table} {client : ClientSide Table}
    {H : List Event} (old : Tracks connection state H)
    (last : client.lastStream = state.client.lastStream)
    (requests : client.requests = state.client.requests) :
    Tracks connection { state with client } H := by
  have tracked := old.client (client := client) (new := [])
    (fun stream request isRequest => last ▸ old.opened stream request (requests ▸ isRequest))
    (fun stream before isRequest _ => requests ▸ isRequest)
    (fun stream request isRequest _ _ => .inl (requests ▸ isRequest))
    (fun stream now => absurd now not_arrived_nil) (fun _ => not_responded_nil)
  rwa [List.append_nil] at tracked

/-- A step of the client that changes the request of one stream, which had not arrived, to one
that has not arrived either: the client opens the stream, sends content, or resets it. -/
theorem Tracks.goesOn {connection : Conn} {state : State Table} {client : ClientSide Table}
    {H : List Event} {stream : Nat} {request : RequestState} (old : Tracks connection state H)
    (last : state.client.lastStream ≤ client.lastStream) (isOpened : stream ≤ client.lastStream)
    (requests : client.requests =
      fun other => if other = stream then some request else state.client.requests other)
    (wasNot : ∀ before, state.client.requests stream = some before → ¬ before.Arrived)
    (notArrived : ¬ request.Arrived) : Tracks connection { state with client } H := by
  have requests : ∀ other, client.requests other =
      if other = stream then some request else state.client.requests other :=
    fun other => congrFun requests other
  have tracked := old.client (client := client) (new := [])
    (fun other found isFound => by
      rw [requests] at isFound
      by_cases here : other = stream
      · exact here ▸ isOpened
      · rw [ite_eq_right here] at isFound
        exact Nat.le_trans (old.opened other found isFound) last)
    (fun other before isRequest hasArrived => by
      rw [requests]
      by_cases here : other = stream
      · subst here
        exact absurd hasArrived (wasNot before isRequest)
      · rw [ite_eq_right here]
        exact isRequest)
    (fun other found isFound hasArrived _ => by
      rw [requests] at isFound
      by_cases here : other = stream
      · rw [ite_eq_left here] at isFound
        cases isFound
        exact absurd hasArrived notArrived
      · rw [ite_eq_right here] at isFound
        exact .inl isFound)
    (fun other now => absurd now not_arrived_nil) (fun _ => not_responded_nil)
  rwa [List.append_nil] at tracked

/-! ## What the client sends -/

theorem arrived_arrivedEvent {connection : Conn} {stream other : Nat}
    {request : Except Refusal Request} :
    Arrived [arrivedEvent connection (stream, request)] ⟨connection, other⟩ ↔ other = stream := by
  cases request <;> simp [Arrived, arrivedEvent]

theorem not_responded_arrivedEvent {connection : Conn} {arrived : Nat × Except Refusal Request}
    {i : ReqId} : ¬ Responded [arrivedEvent connection arrived] i := by
  obtain ⟨stream, request⟩ := arrived
  cases request <;> simp [Responded, arrivedEvent]

theorem allowed_arrivedEvent {connection : Conn} {stream : Nat} {request : Except Refusal Request}
    {H : List Event} :
    Allowed H (arrivedEvent connection (stream, request)) ↔ ¬ Arrived H ⟨connection, stream⟩ := by
  cases request <;> rfl

theorem arrived_arrivedState (request : Except Refusal Request) :
    (RequestState.arrived request).Arrived := by
  cases request <;> trivial

theorem not_arrived_started {fields : List Field} {content : Bytes} :
    ¬ (RequestState.started fields content).Arrived := id

theorem not_arrived_failed : ¬ RequestState.failed.Arrived := id

/-- A step with which nothing arrives. -/
theorem Tracks.quiet {connection : Conn} {next : State Table} {H : List Event}
    (tracked : Tracks connection next H) :
    Tracks connection next
        (H ++ (none : Option (Nat × Except Refusal Request)).toList.map (arrivedEvent connection)) ∧
      WfFrom H
        ((none : Option (Nat × Except Refusal Request)).toList.map (arrivedEvent connection)) :=
  ⟨by simpa using tracked, trivial⟩

/-- A step of the client with which the message of a stream ends. The request arrives, unless
the server has said that it does not answer the stream, and it has a name that no request before
it has. -/
theorem Tracks.ends {connection : Conn} {state : State Table} {client : ClientSide Table}
    {H : List Event} {stream : Nat} {request : Except Refusal Request}
    (old : Tracks connection state H)
    (last : state.client.lastStream ≤ client.lastStream) (isOpened : stream ≤ client.lastStream)
    (requests : client.requests =
      fun other => if other = stream then some (.arrived request) else state.client.requests other)
    (wasNot : ∀ before, state.client.requests stream = some before → ¬ before.Arrived) :
    Tracks connection { state with client }
        (H ++ (state.server.hears stream request).toList.map (arrivedEvent connection)) ∧
      WfFrom H ((state.server.hears stream request).toList.map (arrivedEvent connection)) := by
  have lookup : ∀ other, client.requests other =
      if other = stream then some (.arrived request) else state.client.requests other :=
    fun other => congrFun requests other
  have notYet : ¬ Arrived H ⟨connection, stream⟩ := fun isArrived => by
    obtain ⟨before, isBefore, hasArrived⟩ := old.arrived stream isArrived
    exact wasNot before isBefore hasArrived
  have opened : ∀ other found, client.requests other = some found → other ≤ client.lastStream :=
    fun other found isFound => by
      rw [lookup] at isFound
      by_cases here : other = stream
      · exact here ▸ isOpened
      · rw [ite_eq_right here] at isFound
        exact Nat.le_trans (old.opened other found isFound) last
  have kept : ∀ other before, state.client.requests other = some before → before.Arrived →
      client.requests other = some before := fun other before isRequest hasArrived => by
    rw [lookup]
    by_cases here : other = stream
    · subst here
      exact absurd hasArrived (wasNot before isRequest)
    · rw [ite_eq_right here]
      exact isRequest
  unfold ServerSide.hears
  by_cases ignores : state.server.Ignores stream
  · rw [ite_eq_left ignores]
    refine Tracks.quiet ?_
    have tracked := old.client (client := client) (new := []) opened kept
      (fun other found isFound hasArrived heard => by
        rw [lookup] at isFound
        by_cases here : other = stream
        · exact absurd (here ▸ ignores) heard
        · rw [ite_eq_right here] at isFound
          exact .inl isFound)
      (fun other now => absurd now not_arrived_nil) (fun _ => not_responded_nil)
    rwa [List.append_nil] at tracked
  · rw [ite_eq_right ignores]
    refine ⟨old.client opened kept
      (fun other found isFound hasArrived heard => by
        rw [lookup] at isFound
        by_cases here : other = stream
        · exact .inr (here ▸ arrived_arrivedEvent.2 rfl)
        · rw [ite_eq_right here] at isFound
          exact .inl isFound)
      (fun other now => by
        cases arrived_arrivedEvent.1 now
        exact ⟨_, by rw [lookup, ite_eq_left rfl], arrived_arrivedState request⟩)
      (fun _ => not_responded_arrivedEvent),
      allowed_arrivedEvent.2 notYet, trivial⟩

/-- A piece of the client keeps `Tracks`, and a request that it completes has a name that no
request before it has. -/
theorem Tracks.receives {connection : Conn} {state : State hpack.Table} {piece : Piece}
    {client : ClientSide hpack.Table} {arrived : Option (Nat × Except Refusal Request)}
    {H : List Event}
    (old : Tracks connection state H)
    (receives : Receives limits hpack state piece (.next client arrived)) :
    Tracks connection { state with client } (H ++ arrived.toList.map (arrivedEvent connection)) ∧
      WfFrom H (arrived.toList.map (arrivedEvent connection)) := by
  have notYet : ∀ {stream : Nat} {fields : List Field} {content : Bytes},
      state.client.requests stream = some (.started fields content) →
      ∀ before, state.client.requests stream = some before → ¬ before.Arrived :=
    fun isStarted before isBefore => by
      rw [isStarted] at isBefore
      cases isBefore
      exact not_arrived_started
  have unopened : ∀ {stream : Nat}, state.client.lastStream < stream →
      ∀ before, state.client.requests stream = some before → ¬ before.Arrived :=
    fun above before isBefore => absurd (old.opened _ _ isBefore) (Nat.not_le.2 above)
  cases receives with
  | opens started isBlock client above fits =>
    exact Tracks.quiet (old.goesOn (Nat.le_of_lt above) (Nat.le_refl _) rfl (unopened above)
      not_arrived_started)
  | opensTooLong started isBlock client above long =>
    exact old.ends (request := .error .headTooLong) (Nat.le_of_lt above) (Nat.le_refl _) rfl
      (unopened above)
  | opensAndEnds started isBlock client above arrives =>
    exact old.ends (Nat.le_of_lt above) (Nat.le_refl _) rfl (unopened above)
  | trailers started isBlock notIdle isStarted arrives =>
    exact old.ends (Nat.le_refl _) (old.opened _ _ isStarted) rfl (notYet isStarted)
  | secondHeaders started isBlock notIdle isStarted =>
    exact old.ends (request := .error .malformed) (Nat.le_refl _) (old.opened _ _ isStarted) rfl
      (notYet isStarted)
  | headersAfterEnd started isBlock notIdle isRequest notStarted =>
    exact Tracks.quiet (old.sameRequests rfl rfl)
  | dataDiscarded started notIdle notStarted => exact Tracks.quiet (old.sameRequests rfl rfl)
  | content started notIdle isStarted fits =>
    exact Tracks.quiet (old.goesOn (Nat.le_refl _) (old.opened _ _ isStarted) rfl
      (notYet isStarted) not_arrived_started)
  | contentTooLong started notIdle isStarted long =>
    exact old.ends (request := .error .bodyTooLong) (Nat.le_refl _) (old.opened _ _ isStarted) rfl
      (notYet isStarted)
  | lastContent started notIdle isStarted arrives =>
    exact old.ends (Nat.le_refl _) (old.opened _ _ isStarted) rfl (notYet isStarted)
  | resetBeforeEnd started notIdle isStarted =>
    exact Tracks.quiet (old.goesOn (Nat.le_refl _) (old.opened _ _ isStarted) rfl
      (notYet isStarted) not_arrived_failed)
  | resetAfterEnd started notIdle notStarted => exact Tracks.quiet old
  | settings isOk => exact Tracks.quiet (old.sameRequests rfl rfl)
  | settingsAck started => exact Tracks.quiet old
  | ping started => exact Tracks.quiet (old.sameRequests rfl rfl)
  | pingAck started => exact Tracks.quiet old
  | goaway started => exact Tracks.quiet old
  | connectionWindow started => exact Tracks.quiet (old.sameRequests rfl rfl)
  | streamWindow started notConnection notIdle => exact Tracks.quiet (old.sameRequests rfl rfl)
  | priority started => exact Tracks.quiet old
  | unknown started => exact Tracks.quiet old

/-- 5.4.2: a stream error. -/
theorem Tracks.failStream {connection : Conn} {state : State Table} {H : List Event}
    (old : Tracks connection state H) (stream : Nat) :
    Tracks connection { state with client := state.client.failStream stream } H := by
  unfold ClientSide.failStream
  split
  · next fields content isStarted =>
    exact old.goesOn (Nat.le_refl _) (old.opened _ _ isStarted) rfl
      (fun before isBefore => by
        rw [isStarted] at isBefore
        cases isBefore
        exact not_arrived_started)
      not_arrived_failed
  · exact old

/-- 5.4.2: a stream error of a frame. -/
theorem Tracks.streamError {connection : Conn} {reading : Reading Table} {H : List Event}
    (old : Tracks connection reading.state H) (stream : Nat) :
    Tracks connection (reading.streamError stream).state H := by
  unfold Reading.streamError
  split
  · exact old
  · exact old.failStream stream

/-- A frame of the client keeps `Tracks`, and a request that it completes has a name that no
request before it has. -/
theorem Tracks.receiveRaw {connection : Conn} {reading : Reading hpack.Table} {H : List Event}
    (old : Tracks connection reading.state H) (raw : RawFrame) :
    Tracks connection (receiveRaw limits hpack reading raw).1.state
        (H ++ (receiveRaw limits hpack reading raw).2.toList.map (arrivedEvent connection)) ∧
      WfFrom H ((receiveRaw limits hpack reading raw).2.toList.map (arrivedEvent connection)) := by
  generalize result : H2.receiveRaw limits hpack reading raw = step
  unfold H2.receiveRaw at result
  split at result
  · split at result <;> subst result
    · exact old.quiet
    · exact (old.streamError _).quiet
  · split at result
    · subst result; exact old.quiet
    · subst result; exact (old.streamError _).quiet
    · split at result
      · subst result; exact old.quiet
      · subst result; exact old.quiet
      · next receiving piece assembled =>
        split at result
        · subst result; exact old.quiet
        · next client arrived received =>
          subst result
          have receives := receive_receives limits reading.state (assemble_proper assembled)
          rw [received] at receives
          exact old.receives receives

/-- Frames of the client keep `Tracks`, and the requests that they complete have names that no
request before them has. -/
theorem Tracks.receiveFrames {connection : Conn} (frames : List (RawFrame × Bytes)) :
    ∀ {reading : Reading hpack.Table} {H : List Event}, Tracks connection reading.state H →
      Tracks connection (receiveFrames limits hpack reading frames).1.state
          (H ++ (receiveFrames limits hpack reading frames).2.map (arrivedEvent connection)) ∧
        WfFrom H ((receiveFrames limits hpack reading frames).2.map (arrivedEvent connection)) := by
  induction frames with
  | nil => exact fun old => ⟨by simpa [H2.receiveFrames] using old, trivial⟩
  | cons frame frames ih =>
    intro reading H old
    obtain ⟨raw, octets⟩ := frame
    unfold H2.receiveFrames
    split
    · exact ⟨by simpa using old, trivial⟩
    · obtain ⟨first, allowed⟩ := old.receiveRaw (limits := limits) (hpack := hpack) raw
      obtain ⟨rest, allowedRest⟩ := ih first
      simp only [List.map_append, ← List.append_assoc]
      exact ⟨rest, (wfFrom_append _ _ _).2 ⟨allowed, allowedRest⟩⟩

theorem afterPreface_state (reading : Reading Table) :
    reading.afterPreface.state = reading.state := by
  unfold Reading.afterPreface
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

/-- Whatever a client sends, the state of its connection tracks the history, and the requests that
arrive have names that no request before them has. -/
theorem Tracks.receive {connection : Conn} {reading : Reading hpack.Table} {H : List Event}
    (old : Tracks connection reading.state H) (octets : Bytes) :
    Tracks connection (reading.receive limits hpack octets).1.state
        (H ++ (reading.receive limits hpack octets).2.map (arrivedEvent connection)) ∧
      WfFrom H ((reading.receive limits hpack octets).2.map (arrivedEvent connection)) := by
  unfold Reading.receive
  split
  · exact ⟨by simpa using old, trivial⟩
  · have prefaced : Tracks connection
        ({ reading with received := reading.received ++ octets }.afterPreface).state H := by
      rw [afterPreface_state]; exact old
    dsimp only
    split
    · exact ⟨by simpa using prefaced, trivial⟩
    · exact Tracks.receiveFrames _ prefaced

/-! ## What the server sends -/

theorem responded_resp {connection : Conn} {stream other : Nat} {v : Response} :
    Responded [Event.resp ⟨connection, stream⟩ v] ⟨connection, other⟩ ↔ other = stream := by
  simp [Responded]

theorem not_arrived_resp {i j : ReqId} {v : Response} : ¬ Arrived [Event.resp i v] j := by
  simp [Arrived]

theorem not_arrived_junk {i j : ReqId} : ¬ Arrived [Event.junk i] j := by
  simp [Arrived]

theorem not_responded_junk {i j : ReqId} : ¬ Responded [Event.junk i] j := by
  simp [Responded]

theorem responsesOf_dataPart (connection : Conn) (stream : Nat) (data : Bytes)
    (parts : List (Nat × Part)) :
    responsesOf connection (dataPart stream data ++ parts) = responsesOf connection parts := by
  unfold dataPart
  split <;> rfl

theorem sentEvent_nil (connection : Conn) : sentEvent connection false [] = [] := rfl

theorem sentEvent_head (connection : Conn) (stream status : Nat) (fields : List Field) :
    sentEvent connection false [(stream, .head status fields)] = [] := rfl

theorem sentEvent_headEnded (connection : Conn) (stream status : Nat) (fields : List Field)
    (response : Response) :
    sentEvent connection false [(stream, .head status fields), (stream, .ended response)] =
      [.resp ⟨connection, stream⟩ response] := rfl

theorem sentEvent_data (connection : Conn) (stream : Nat) (data : Bytes) :
    sentEvent connection false (dataPart stream data) = [] := by
  have h := responsesOf_dataPart connection stream data []
  rw [List.append_nil] at h
  simp [sentEvent, h, responsesOf]

theorem sentEvent_dataEnded (connection : Conn) (stream : Nat) (data : Bytes)
    (response : Response) :
    sentEvent connection false (dataPart stream data ++ [(stream, .ended response)]) =
      [.resp ⟨connection, stream⟩ response] := by
  simp [sentEvent, responsesOf_dataPart, responsesOf]

/-- A step of the server. It does not answer fewer streams than it said, and the responses that
have left are those that the new events say. -/
theorem Tracks.server {connection : Conn} {state : State Table} {server : ServerSide Table}
    {H new : List Event} (old : Tracks connection state H)
    (ignores : ∀ stream, state.server.Ignores stream → server.Ignores stream)
    (responded : ∀ stream,
      Responded (H ++ new) ⟨connection, stream⟩ ↔ server.responses stream = .ended)
    (noArrivals : ∀ i, ¬ Arrived new i) :
    Tracks connection { state with server } (H ++ new) where
  opened := old.opened
  arrived stream isArrived :=
    old.arrived stream ((arrived_append.1 isArrived).resolve_right (noArrivals _))
  answers stream method answers :=
    arrived_append.2 (.inl (old.answers stream method
      ⟨answers.opened, answers.arrived, fun ignored => answers.heard (ignores stream ignored)⟩))
  responded := responded

/-- A step of the server with which no response ends: the response of one stream, which has not
ended, may change. -/
theorem Tracks.silent {connection : Conn} {state : State Table} {server : ServerSide Table}
    {H : List Event} (old : Tracks connection state H)
    (ignores : ∀ stream, state.server.Ignores stream → server.Ignores stream)
    (responses : ∀ stream, server.responses stream = .ended ↔
      state.server.responses stream = .ended) :
    Tracks connection { state with server } (H ++ sentEvent connection false []) ∧
      WfFrom H (sentEvent connection false []) := by
  rw [sentEvent_nil]
  refine ⟨old.server ignores (fun stream => ?_) (fun _ => not_arrived_nil), trivial⟩
  rw [List.append_nil, responses]
  exact old.responded stream

/-- A step of the server with which the response of a stream ends. The server may answer the
stream, so its request has arrived, and the response is the first. -/
theorem Tracks.responds {connection : Conn} {state : State Table} {server : ServerSide Table}
    {H : List Event} {stream : Nat} {method : Bytes} {response : Response}
    (old : Tracks connection state H) (answers : state.Answers stream method)
    (notEnded : state.server.responses stream ≠ .ended)
    (ignores : ∀ other, state.server.Ignores other → server.Ignores other)
    (responses : server.responses =
      fun other => if other = stream then .ended else state.server.responses other) :
    Tracks connection { state with server } (H ++ [.resp ⟨connection, stream⟩ response]) ∧
      WfFrom H [.resp ⟨connection, stream⟩ response] := by
  refine ⟨old.server ignores (fun other => ?_) (fun _ => not_arrived_resp),
    ⟨old.answers stream method answers, fun was => notEnded ((old.responded stream).1 was)⟩,
    trivial⟩
  rw [responded_append, congrFun responses other]
  by_cases here : other = stream
  · rw [ite_eq_left here]
    exact ⟨fun _ => rfl, fun _ => .inr (responded_resp.2 here)⟩
  · rw [ite_eq_right here]
    exact ⟨fun h => h.elim (old.responded other).1 fun now => absurd (responded_resp.1 now) here,
      fun h => .inl ((old.responded other).2 h)⟩

/-- A piece that the server may send keeps `Tracks`, and a response that it completes goes to a
request that has arrived and has no response yet. -/
theorem Tracks.sends {connection : Conn} {state : State hpack.Table} {piece : Piece}
    {server : ServerSide hpack.Table} {parts : List (Nat × Part)} {H : List Event}
    (old : Tracks connection state H) (sends : Sends hpack state piece server parts) :
    Tracks connection { state with server } (H ++ sentEvent connection false parts) ∧
      WfFrom H (sentEvent connection false parts) := by
  have changed : ∀ {stream : Nat} {before after : ResponseState},
      state.server.responses stream = before → before ≠ .ended → after ≠ .ended →
      ∀ other, (if other = stream then after else state.server.responses other) = .ended ↔
        state.server.responses other = .ended :=
    fun {stream before after} isBefore wasNot isNot other => by
    by_cases here : other = stream
    · rw [ite_eq_left here, here, isBefore]
      exact ⟨fun h => absurd h isNot, fun h => absurd h wasNot⟩
    · rw [ite_eq_right here]
  cases sends with
  | settings allowed => exact old.silent (fun _ h => h) (fun _ => Iff.rfl)
  | settingsAck started pending => exact old.silent (fun _ h => h) (fun _ => Iff.rfl)
  | interim started may isBlock signals => exact old.silent (fun _ h => h) (fun _ => Iff.rfl)
  | responseHead started answers isNone isBlock signals isResponse =>
    rw [sentEvent_head, ← sentEvent_nil connection]
    exact old.silent (fun _ h => h) (changed isNone nofun nofun)
  | responseWithoutContent started answers isNone isBlock signals isResponse =>
    rw [sentEvent_headEnded]
    exact old.responds answers (by rw [isNone]; exact nofun) (fun _ h => h) rfl
  | content started answers isOpen fitsStream fits goesOn =>
    rw [sentEvent_data, ← sentEvent_nil connection]
    exact old.silent (fun _ h => h) (changed isOpen nofun nofun)
  | lastContent started answers isOpen fits isResponse =>
    rw [sentEvent_dataEnded]
    exact old.responds answers (by rw [isOpen]; exact nofun) (fun _ h => h) rfl
  | reset started notIdle notRefused =>
    exact old.silent (fun _ ignored => ignored.imp (List.mem_cons_of_mem _) id) (fun _ => Iff.rfl)
  | pingAck started owed => exact old.silent (fun _ h => h) (fun _ => Iff.rfl)
  | @goaway lastStream code debug started notHigher notBelow =>
    refine old.silent (fun other ignored => ?_) (fun _ => Iff.rfl)
    rcases ignored with wasReset | ⟨last, isLast, below⟩
    · exact .inl wasReset
    · exact .inr ⟨lastStream, rfl, Nat.lt_of_le_of_lt (notHigher last isLast) below⟩
  | windowUpdate started allowed small => exact old.silent (fun _ h => h) (fun _ => Iff.rfl)

/-- Events that are not about the connection change nothing for it. -/
theorem Tracks.elsewhere {connection : Conn} {state : State Table} {H new : List Event}
    (old : Tracks connection state H)
    (arrivals : ∀ stream, ¬ Arrived new ⟨connection, stream⟩)
    (responses : ∀ stream, ¬ Responded new ⟨connection, stream⟩) :
    Tracks connection state (H ++ new) where
  opened := old.opened
  arrived stream isArrived :=
    old.arrived stream ((arrived_append.1 isArrived).resolve_right (arrivals stream))
  answers stream method answers := arrived_append.2 (.inl (old.answers stream method answers))
  responded stream := by
    rw [responded_append]
    exact ⟨fun h => h.elim (old.responded stream).1 fun now => absurd now (responses stream),
      fun h => .inl ((old.responded stream).2 h)⟩

/-- A frame of the server keeps `Tracks`. Unless the server may not send it, a response that it
completes goes to a request that has arrived and has no response yet. -/
theorem Tracks.sendRaw {connection : Conn} {reading : Reading hpack.Table} {H : List Event}
    (old : Tracks connection reading.state H) (clean : reading.junk = false) (raw : RawFrame)
    (octets : Bytes) :
    Tracks connection (sendRaw hpack reading raw octets).1.state
        (H ++ sentEvent connection (sendRaw hpack reading raw octets).1.junk
          (sendRaw hpack reading raw octets).2) ∧
      ((sendRaw hpack reading raw octets).1.junk = false →
        WfFrom H (sentEvent connection (sendRaw hpack reading raw octets).1.junk
          (sendRaw hpack reading raw octets).2)) := by
  have junk : Tracks connection reading.state (H ++ sentEvent connection true []) ∧
      (true = false → WfFrom H (sentEvent connection true [])) :=
    ⟨old.elsewhere (fun _ => not_arrived_junk) (fun _ => not_responded_junk), nofun⟩
  generalize result : H2.sendRaw hpack reading raw octets = step
  unfold H2.sendRaw at result
  split at result
  · subst result; exact junk
  · split at result
    · split at result
      · subst result; exact junk
      · subst result
        exact ⟨by simpa [sentEvent, responsesOf, clean] using old,
          fun _ => by simp [sentEvent, responsesOf, clean, WfFrom]⟩
      · split at result
        · subst result; exact junk
        · next server parts sent =>
          subst result
          obtain ⟨tracked, allowed⟩ := old.sends (connection := connection) (sends_of_send sent)
          exact ⟨by simpa [clean] using tracked, fun _ => by simpa [clean] using allowed⟩
    · subst result; exact junk

theorem junk_mem_sentEvent (connection : Conn) (parts : List (Nat × Part)) :
    Event.junk ⟨connection, 0⟩ ∈ sentEvent connection true parts := by
  simp [sentEvent]

/-- Frames of the server keep `Tracks`. If none of them is one that the server may not send, the
responses that they complete go to requests that have arrived and have no response yet. -/
theorem Tracks.sendFrames {connection : Conn} (frames : List (RawFrame × Bytes)) :
    ∀ {reading : Reading hpack.Table} {H : List Event}, Tracks connection reading.state H →
      Tracks connection (sendFrames hpack connection reading frames).1.state
          (H ++ (sendFrames hpack connection reading frames).2) ∧
        ((∀ i, Event.junk i ∉ (sendFrames hpack connection reading frames).2) →
          WfFrom H (sendFrames hpack connection reading frames).2) := by
  induction frames with
  | nil => exact fun old => ⟨by simpa [H2.sendFrames] using old, fun _ => trivial⟩
  | cons frame frames ih =>
    intro reading H old
    obtain ⟨raw, octets⟩ := frame
    unfold H2.sendFrames
    split
    · exact ⟨by simpa using old, fun _ => trivial⟩
    · next clean =>
      obtain ⟨first, allowed⟩ :=
        old.sendRaw (hpack := hpack) (Bool.not_eq_true _ ▸ clean) raw octets
      obtain ⟨rest, allowedRest⟩ := ih first
      dsimp only
      rw [← List.append_assoc]
      refine ⟨rest, fun noJunk => (wfFrom_append _ _ _).2 ⟨allowed ?_, allowedRest fun i mem =>
        noJunk i (List.mem_append_right _ mem)⟩⟩
      cases isJunk : (H2.sendRaw hpack reading raw octets).1.junk with
      | false => rfl
      | true =>
        exact absurd (List.mem_append_left _ (isJunk ▸ junk_mem_sentEvent connection _))
          (noJunk _)

/-- Whatever the server sends, the state of the connection tracks the history. If it sends nothing
that it may not send, its responses go to requests that have arrived and have no response yet. -/
theorem Tracks.send {connection : Conn} {reading : Reading hpack.Table} {H : List Event}
    (old : Tracks connection reading.state H) (octets : Bytes) :
    Tracks connection (reading.send hpack connection octets).1.state
        (H ++ (reading.send hpack connection octets).2) ∧
      ((∀ i, Event.junk i ∉ (reading.send hpack connection octets).2) →
        WfFrom H (reading.send hpack connection octets).2) := by
  unfold Reading.send
  split
  · exact ⟨by simpa using old, fun _ => trivial⟩
  · dsimp only
    exact Tracks.sendFrames _ old

/-! ## The history is well-formed unless the server sends what it may not send -/

theorem h2From_recv (readings : Conn → Reading hpack.Table) (connection : Conn) (octets : Bytes) :
    h2From limits hpack readings [.recv connection octets] =
      ((readings connection).receive limits hpack octets).2.map (arrivedEvent connection) := by
  simp [h2From]

theorem h2From_send (readings : Conn → Reading hpack.Table) (connection : Conn) (octets : Bytes) :
    h2From limits hpack readings [.send connection octets] =
      ((readings connection).send hpack connection octets).2 := by
  simp [h2From]

/-- What octets of a client add to the history. -/
theorem h2Of_recv (history : List NetEvent) (connection : Conn) (octets : Bytes) :
    h2Of limits hpack (history ++ [.recv connection octets]) =
      h2Of limits hpack history ++
        ((readingsAfter limits hpack history connection).receive limits hpack octets).2.map
          (arrivedEvent connection) := by
  rw [h2Of_snoc, h2From_recv]

/-- What octets of the server add to the history. -/
theorem h2Of_send (history : List NetEvent) (connection : Conn) (octets : Bytes) :
    h2Of limits hpack (history ++ [.send connection octets]) =
      h2Of limits hpack history ++
        ((readingsAfter limits hpack history connection).send hpack connection octets).2 := by
  rw [h2Of_snoc, h2From_send]

theorem readingsAfter_nil (connection : Conn) :
    readingsAfter limits hpack [] connection = Reading.initial hpack := rfl

theorem readingsAfter_recv (history : List NetEvent) (connection : Conn) (octets : Bytes) :
    readingsAfter limits hpack (history ++ [.recv connection octets]) connection =
      ((readingsAfter limits hpack history connection).receive limits hpack octets).1 := by
  rw [readingsAfter_snoc]
  simp [readingsFrom]

theorem readingsAfter_send (history : List NetEvent) (connection : Conn) (octets : Bytes) :
    readingsAfter limits hpack (history ++ [.send connection octets]) connection =
      ((readingsAfter limits hpack history connection).send hpack connection octets).1 := by
  rw [readingsAfter_snoc]
  simp [readingsFrom]

/-- What arrives on a connection is about that connection. -/
theorem arrived_map_arrivedEvent {connection : Conn} {arrived : List (Nat × Except Refusal Request)}
    {i : ReqId} (h : Arrived (arrived.map (arrivedEvent connection)) i) : i.conn = connection := by
  have about : ∀ r, Event.req i r ∉ arrived.map (arrivedEvent connection) ∨ i.conn = connection :=
    fun r => by
      by_cases mem : Event.req i r ∈ arrived.map (arrivedEvent connection)
      · obtain ⟨⟨stream, request⟩, _, same⟩ := List.mem_map.1 mem
        cases request <;> cases same
        exact .inr rfl
      · exact .inl mem
  rcases h with ⟨r, mem⟩ | ⟨why, mem⟩
  · exact (about r).resolve_left fun absent => absent mem
  · obtain ⟨⟨stream, request⟩, _, same⟩ := List.mem_map.1 mem
    cases request <;> cases same
    rfl

theorem not_responded_map_arrivedEvent {connection : Conn}
    {arrived : List (Nat × Except Refusal Request)} {i : ReqId} :
    ¬ Responded (arrived.map (arrivedEvent connection)) i := by
  rintro ⟨v, mem⟩
  obtain ⟨⟨stream, request⟩, _, same⟩ := List.mem_map.1 mem
  cases request <;> cases same

theorem responsesOf_events {connection : Conn} (parts : List (Nat × Part)) :
    ∀ e ∈ responsesOf connection parts, ∃ stream v, e = .resp ⟨connection, stream⟩ v := by
  induction parts with
  | nil => exact fun _ mem => by cases mem
  | cons part parts ih =>
    obtain ⟨stream, part⟩ := part
    cases part with
    | head status fields => exact ih
    | data content => exact ih
    | ended response =>
      intro e mem
      rcases List.mem_cons.1 mem with rfl | rest
      · exact ⟨stream, response, rfl⟩
      · exact ih e rest

/-- What the server sends on a connection is a response on that connection, or junk. -/
theorem sendFrames_events {connection : Conn} (frames : List (RawFrame × Bytes)) :
    ∀ (reading : Reading hpack.Table), ∀ e ∈ (sendFrames hpack connection reading frames).2,
      (∃ stream v, e = .resp ⟨connection, stream⟩ v) ∨ e = .junk ⟨connection, 0⟩ := by
  induction frames with
  | nil => exact fun _ _ mem => by simp [H2.sendFrames] at mem
  | cons frame frames ih =>
    intro reading e mem
    obtain ⟨raw, octets⟩ := frame
    unfold H2.sendFrames at mem
    split at mem
    · cases mem
    · dsimp only at mem
      rcases List.mem_append.1 mem with first | rest
      · simp only [sentEvent, List.mem_append] at first
        rcases first with response | junk
        · exact .inl (responsesOf_events _ e response)
        · split at junk
          · exact .inr (List.mem_singleton.1 junk)
          · cases junk
      · exact ih _ e rest

theorem send_events {connection : Conn} (reading : Reading hpack.Table) (octets : Bytes) :
    ∀ e ∈ (reading.send hpack connection octets).2,
      (∃ stream v, e = .resp ⟨connection, stream⟩ v) ∨ e = .junk ⟨connection, 0⟩ := by
  unfold Reading.send
  split
  · exact fun _ mem => by cases mem
  · exact sendFrames_events _ _

/-- The state of every connection tracks the history, whatever the client and the server send. -/
theorem tracks_h2Of (history : List NetEvent) :
    ∀ connection : Conn,
      Tracks connection (readingsAfter limits hpack history connection).state
        (h2Of limits hpack history) := by
  induction history using snocInduction with
  | nil => exact fun connection => tracks_initial hpack connection
  | snoc history event ih =>
    intro connection
    rw [h2Of_snoc, readingsAfter_snoc]
    cases event with
    | accept other => simpa [h2From, readingsFrom] using ih connection
    | close other => simpa [h2From, readingsFrom] using ih connection
    | recv other octets =>
      rw [h2From_recv]
      simp only [readingsFrom]
      by_cases here : connection = other
      · subst here
        rw [ite_eq_left rfl]
        exact ((ih connection).receive octets).1
      · rw [ite_eq_right here]
        exact (ih connection).elsewhere
          (fun identifier arrived => here (arrived_map_arrivedEvent arrived))
          (fun identifier => not_responded_map_arrivedEvent)
    | send other octets =>
      rw [h2From_send]
      simp only [readingsFrom]
      by_cases here : connection = other
      · subst here
        rw [ite_eq_left rfl]
        exact ((ih connection).send octets).1
      · rw [ite_eq_right here]
        refine (ih connection).elsewhere (fun identifier arrived => ?_) (fun identifier sent => ?_)
        · rcases arrived with ⟨r, mem⟩ | ⟨why, mem⟩
          · rcases send_events _ _ _ mem with ⟨_, _, same⟩ | same <;> cases same
          · rcases send_events _ _ _ mem with ⟨_, _, same⟩ | same <;> cases same
        · obtain ⟨v, mem⟩ := sent
          rcases send_events _ _ _ mem with ⟨_, _, same⟩ | same
          · cases same; exact here rfl
          · cases same

/-- Whatever a client sends, a well-formed history stays well-formed. -/
theorem wf_recv {history : List NetEvent} (connection : Conn) (octets : Bytes)
    (wf : Wf (h2Of limits hpack history)) :
    Wf (h2Of limits hpack (history ++ [.recv connection octets])) := by
  rw [h2Of_snoc, h2From_recv]
  exact (wf_append _ _).2 ⟨wf, ((tracks_h2Of history connection).receive octets).2⟩

/-- What the server sends keeps a well-formed history well-formed, unless it sends what it may not
send: octets that are not frames, or a frame that `Sends` does not allow. -/
theorem wf_send {history : List NetEvent} (connection : Conn) (octets : Bytes)
    (wf : Wf (h2Of limits hpack history))
    (allowed : ∀ i, Event.junk i ∉ h2Of limits hpack (history ++ [.send connection octets])) :
    Wf (h2Of limits hpack (history ++ [.send connection octets])) := by
  rw [h2Of_snoc, h2From_send] at allowed ⊢
  exact (wf_append _ _).2 ⟨wf, ((tracks_h2Of history connection).send octets).2 fun i mem =>
    allowed i (List.mem_append_right _ mem)⟩

theorem h2Of_accept (history : List NetEvent) (connection : Conn) :
    h2Of limits hpack (history ++ [.accept connection]) = h2Of limits hpack history := by
  simp [h2Of_snoc, h2From]

theorem h2Of_close (history : List NetEvent) (connection : Conn) :
    h2Of limits hpack (history ++ [.close connection]) = h2Of limits hpack history := by
  simp [h2Of_snoc, h2From]

theorem not_junk_of_wfFrom {past H : List Event} (wf : WfFrom past H) (i : ReqId) :
    Event.junk i ∉ H := by
  induction H generalizing past with
  | nil => exact nofun
  | cons e H ih =>
    intro mem
    rcases List.mem_cons.1 mem with rfl | rest
    · exact wf.1
    · exact ih wf.2 rest

/-- A history of connections that speak HTTP/2 is well-formed exactly if the server has not sent
what it may not send. So no client can make it ill-formed, and a server keeps it well-formed by
sending only frames that `Sends` allows. -/
theorem wf_h2Of_iff (history : List NetEvent) :
    Wf (h2Of limits hpack history) ↔ ∀ i, Event.junk i ∉ h2Of limits hpack history := by
  refine ⟨fun wf i => not_junk_of_wfFrom wf i, ?_⟩
  induction history using snocInduction with
  | nil => exact fun _ => trivial
  | snoc history event ih =>
    intro allowed
    have before : Wf (h2Of limits hpack history) := ih fun i mem => allowed i (by
      rw [h2Of_snoc]; exact List.mem_append_left _ mem)
    cases event with
    | accept connection => rwa [h2Of_accept]
    | close connection => rwa [h2Of_close]
    | recv connection octets => exact wf_recv connection octets before
    | send connection octets => exact wf_send connection octets before allowed

/-! ## A frame that the server may send

What a proof about a server uses: the server writes the octets of one frame, and `Sends` says what
the frame does. -/

theorem rawFramesWith_nil (fuel : Nat) : rawFramesWith fuel [] = ([], []) := by
  cases fuel <;> rfl

/-- Octets that `readRaw` reads to their end are one raw frame. -/
theorem isRawFrame_of_read {octets : Bytes} {raw : RawFrame}
    (h : readRaw octets = some (raw, [])) : IsRawFrame octets raw := by
  obtain ⟨frame, rfl, isRaw⟩ := isRawFrame_of_readRaw h
  rwa [List.append_nil]

/-- The octets of one raw frame are read as that frame, and none are left. -/
theorem rawFrames_of_isRawFrame {octets : Bytes} {raw : RawFrame} (h : IsRawFrame octets raw) :
    rawFrames octets = ([(raw, octets)], []) := by
  have read := readRaw_of_isRawFrame h []
  rw [List.append_nil] at read
  have positive : octets.length ≠ 0 := by
    cases h
    simp
  obtain ⟨fuel, isFuel⟩ := Nat.exists_eq_succ_of_ne_zero positive
  unfold rawFrames
  rw [isFuel]
  simp [rawFramesWith, read, rawFramesWith_nil]

/-- What the octets of one frame do, if the frame ends a piece that the server may send: what
`Sends` says of the piece. -/
theorem Reading.send_frame (unique : hpack.Unique) {connection : Conn}
    {reading : Reading hpack.Table} {frame : Frame} {sending : Option Unfinished} {piece : Piece}
    {server : ServerSide hpack.Table} {parts : List (Nat × Part)}
    (whole : reading.sent = []) (clean : reading.junk = false)
    (maySend : MaySend reading.state frame) (small : frame.payloadLength < 2 ^ 24)
    (assembled : assemble reading.sending frame = .ok (sending, some piece))
    (sends : Sends hpack reading.state piece server parts) :
    reading.send hpack connection frame.encode =
      ({ reading with sending, state := { reading.state with server } },
        sentEvent connection false parts) := by
  obtain ⟨raw, isRaw, isFrame⟩ := isFrame_encode maySend.1 small
  obtain ⟨before, prefaced, received, receiving, failed, sent, unfinished, junk⟩ := reading
  cases whole
  cases clean
  have one := sendRaw_of_sends unique
    (reading := ⟨before, prefaced, received, receiving, failed, [], unfinished, false⟩)
    isFrame maySend assembled sends
  simp [Reading.send, rawFrames_of_isRawFrame isRaw, H2.sendFrames, one]

/-- What the octets of one frame do, if the frame is a part of a field block that goes on (4.3):
nothing yet. -/
theorem Reading.send_part {connection : Conn} {reading : Reading hpack.Table} {frame : Frame}
    {sending : Option Unfinished}
    (whole : reading.sent = []) (clean : reading.junk = false)
    (maySend : MaySend reading.state frame) (small : frame.payloadLength < 2 ^ 24)
    (assembled : assemble reading.sending frame = .ok (sending, none)) :
    reading.send hpack connection frame.encode = ({ reading with sending }, []) := by
  obtain ⟨raw, isRaw, isFrame⟩ := isFrame_encode maySend.1 small
  obtain ⟨before, prefaced, received, receiving, failed, sent, unfinished, junk⟩ := reading
  cases whole
  cases clean
  have one : H2.sendRaw hpack ⟨before, prefaced, received, receiving, failed, [], unfinished, false⟩
      raw frame.encode =
        (⟨before, prefaced, received, receiving, failed, [], sending, false⟩, []) := by
    unfold H2.sendRaw
    simp only [readFrame_of_isFrame isFrame, assembled]
    rw [ite_eq_left ⟨rfl, maySend⟩]
  simp [Reading.send, rawFrames_of_isRawFrame isRaw, H2.sendFrames, one, sentEvent, responsesOf]

/-- A server that sends a frame that it may send keeps the history well-formed. The history grows
by the response that the frame completes, if it completes one. Before the frame, the server has
sent whole frames (`whole`), and nothing that it may not send (`clean`). -/
theorem wf_send_frame (unique : hpack.Unique) {history : List NetEvent} {connection : Conn}
    {reading : Reading hpack.Table} {frame : Frame} {sending : Option Unfinished} {piece : Piece}
    {server : ServerSide hpack.Table} {parts : List (Nat × Part)}
    (wf : Wf (h2Of limits hpack history))
    (after : readingsAfter limits hpack history connection = reading)
    (whole : reading.sent = []) (clean : reading.junk = false)
    (maySend : MaySend reading.state frame) (small : frame.payloadLength < 2 ^ 24)
    (assembled : assemble reading.sending frame = .ok (sending, some piece))
    (sends : Sends hpack reading.state piece server parts) :
    h2Of limits hpack (history ++ [.send connection frame.encode]) =
        h2Of limits hpack history ++ sentEvent connection false parts ∧
      Wf (h2Of limits hpack (history ++ [.send connection frame.encode])) := by
  subst after
  rw [h2Of_snoc, h2From_send, Reading.send_frame unique whole clean maySend small assembled sends]
  exact ⟨rfl, (wf_append _ _).2 ⟨wf, ((tracks_h2Of history connection).sends sends).2⟩⟩

/-- The reading of the connection after such a frame. That of every other connection is as it
was. -/
theorem readingsAfter_send_frame (unique : hpack.Unique) {history : List NetEvent}
    {connection : Conn} {reading : Reading hpack.Table} {frame : Frame}
    {sending : Option Unfinished} {piece : Piece} {server : ServerSide hpack.Table}
    {parts : List (Nat × Part)}
    (after : readingsAfter limits hpack history connection = reading)
    (whole : reading.sent = []) (clean : reading.junk = false)
    (maySend : MaySend reading.state frame) (small : frame.payloadLength < 2 ^ 24)
    (assembled : assemble reading.sending frame = .ok (sending, some piece))
    (sends : Sends hpack reading.state piece server parts) (other : Conn) :
    readingsAfter limits hpack (history ++ [.send connection frame.encode]) other =
      if other = connection then { reading with sending, state := { reading.state with server } }
      else readingsAfter limits hpack history other := by
  subst after
  rw [readingsAfter_snoc]
  simp only [readingsFrom]
  rw [Reading.send_frame unique whole clean maySend small assembled sends]

/-! ## A frame that the client sends

The same for the other direction: the client sends its preface, and then the octets of one frame
at a time. -/

/-- 3.4: the client's preface, on a connection on which nothing has arrived. -/
theorem Reading.receive_preface {reading : Reading hpack.Table}
    (whole : reading.received = []) (first : reading.prefaced = false)
    (alive : reading.failed = false) :
    reading.receive limits hpack clientPreface = ({ reading with prefaced := true }, []) := by
  obtain ⟨state, prefaced, received, receiving, failed, sent, sending, junk⟩ := reading
  cases whole
  cases first
  cases alive
  have read : (⟨state, false, clientPreface, receiving, false, sent, sending, junk⟩ :
      Reading hpack.Table).afterPreface =
      ⟨state, true, [], receiving, false, sent, sending, junk⟩ := by
    unfold Reading.afterPreface
    rw [ite_eq_right (by simp), ite_eq_left (by simp)]
    simp
  simp [Reading.receive, read, rawFrames, rawFramesWith, H2.receiveFrames]

/-- What the octets of one frame of the client do, if the frame ends a piece: what `Receives` says
of the piece. -/
theorem Reading.receive_frame (unique : hpack.Unique) {reading : Reading hpack.Table}
    {octets : Bytes} {raw : RawFrame} {frame : Frame} {receiving : Option Unfinished}
    {piece : Piece} {client : ClientSide hpack.Table}
    {arrived : Option (Nat × Except Refusal Request)}
    (whole : reading.received = []) (prefaced : reading.prefaced = true)
    (alive : reading.failed = false)
    (isRaw : IsRawFrame octets raw) (small : raw.payload.length ≤ serverSettings.maxFrameSize)
    (isFrame : IsFrame raw frame)
    (assembled : assemble reading.receiving frame = .ok (receiving, some piece))
    (receives : Receives limits hpack reading.state piece (.next client arrived)) :
    reading.receive limits hpack octets =
      ({ reading with receiving, state := { reading.state with client } }, arrived.toList) := by
  obtain ⟨before, wasPrefaced, received, unfinished, failed, sent, sending, junk⟩ := reading
  cases whole
  cases prefaced
  cases alive
  have one := receiveRaw_of_receives unique
    (reading := ⟨before, true, [], unfinished, false, sent, sending, junk⟩)
    small isFrame assembled receives
  simp [Reading.receive, Reading.afterPreface, rawFrames_of_isRawFrame isRaw, H2.receiveFrames,
    one]

end Wandler.H2
