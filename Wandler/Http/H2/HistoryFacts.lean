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
noncomputable def readingsFrom (hpack : Compression) (readings : Conn → Reading hpack.Table) :
    List NetEvent → Conn → Reading hpack.Table
  | [] => readings
  | .recv connection octets :: history =>
    readingsFrom hpack
      (fun other =>
        if other = connection then ((readings connection).receive hpack octets).1
        else readings other)
      history
  | .send connection octets :: history =>
    readingsFrom hpack
      (fun other =>
        if other = connection then ((readings connection).send hpack connection octets).1
        else readings other)
      history
  | .accept _ :: history => readingsFrom hpack readings history
  | .close _ :: history => readingsFrom hpack readings history

/-- The readings of the connections after a history of octets. -/
noncomputable def readingsAfter (hpack : Compression) (history : List NetEvent) :
    Conn → Reading hpack.Table :=
  readingsFrom hpack (fun _ => Reading.initial hpack) history

variable {hpack : Compression}

theorem h2From_append (readings : Conn → Reading hpack.Table) (history later : List NetEvent) :
    h2From hpack readings (history ++ later) =
      h2From hpack readings history ++ h2From hpack (readingsFrom hpack readings history) later := by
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
    readingsFrom hpack readings (history ++ later) =
      readingsFrom hpack (readingsFrom hpack readings history) later := by
  induction history generalizing readings with
  | nil => rfl
  | cons event history ih =>
    cases event <;> simp only [List.cons_append, readingsFrom, ih]

/-- What one more network event adds to the history. -/
theorem h2Of_snoc (history : List NetEvent) (event : NetEvent) :
    h2Of hpack (history ++ [event]) =
      h2Of hpack history ++ h2From hpack (readingsAfter hpack history) [event] :=
  h2From_append _ history [event]

theorem readingsAfter_snoc (history : List NetEvent) (event : NetEvent) :
    readingsAfter hpack (history ++ [event]) =
      readingsFrom hpack (readingsAfter hpack history) [event] :=
  readingsFrom_append _ history [event]

/-! ## What the state knows of the history -/

/-- What the state of the connection `connection` knows of its part of the history `H`: the
requests that have arrived on it and the responses that have left on it. The history keeps every
stream, and the state only those that are neither idle nor closed (`State.streams`), so the two
agree in this way. -/
structure Tracks (connection : Conn) (state : State Table) (H : List Event) : Prop where
  /-- 5.1.1: the client has opened every stream of the table. -/
  known : ∀ identifier stream, state.streams identifier = some stream →
    identifier ≤ state.lastStream
  /-- A request has arrived only on a stream that the client has opened. So it has not on a stream
  that is idle. -/
  arrivedKnown : ∀ identifier, Arrived H ⟨connection, identifier⟩ →
    identifier ≤ state.lastStream
  /-- A request that has arrived is not still under way. -/
  arrivedOver : ∀ identifier stream fields content, Arrived H ⟨connection, identifier⟩ →
    state.streams identifier = some stream → stream.request ≠ .started fields content
  /-- A request that the state says has arrived is in the history. -/
  arrived : ∀ identifier stream, state.streams identifier = some stream →
    stream.request.Arrived → Arrived H ⟨connection, identifier⟩
  /-- A response has left only on a stream that the client has opened. -/
  respondedKnown : ∀ identifier, Responded H ⟨connection, identifier⟩ →
    identifier ≤ state.lastStream
  /-- A response that has left has ended. -/
  respondedOver : ∀ identifier stream, Responded H ⟨connection, identifier⟩ →
    state.streams identifier = some stream → stream.response = .ended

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

/-- A connection that is accepted, and a history without events. -/
theorem tracks_initial (hpack : Compression) (connection : Conn) :
    Tracks connection (State.initial hpack) [] where
  known _ _ h := by cases h
  arrivedKnown _ h := by rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  arrivedOver _ _ _ _ h := by rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  arrived _ _ h := by cases h
  respondedKnown _ h := by obtain ⟨_, h⟩ := h; cases h
  respondedOver _ _ h := by obtain ⟨_, h⟩ := h; cases h

/-- One step of a connection keeps `Tracks`, if the state and the new events change together: the
last stream does not go down; a stream of the new table is not above it; a request is under way
only if it was, or on a stream that was above the last stream; a request has arrived only if it
had, or if it arrives with the new events; a response that had ended has ended; a stream that is
new in the table was above the last stream; and what arrives and leaves with the new events is
over in the new state. -/
theorem Tracks.step {connection : Conn} {state next : State Table} {H new : List Event}
    (old : Tracks connection state H) (last : state.lastStream ≤ next.lastStream)
    (streams : ∀ identifier after, next.streams identifier = some after →
      identifier ≤ next.lastStream ∧
      (∀ fields content, after.request = .started fields content →
        (∃ before fields' content', state.streams identifier = some before ∧
          before.request = .started fields' content') ∨ state.lastStream < identifier) ∧
      (after.request.Arrived →
        (∃ before, state.streams identifier = some before ∧ before.request.Arrived) ∨
          Arrived new ⟨connection, identifier⟩) ∧
      (∀ before, state.streams identifier = some before → before.response = .ended →
        after.response = .ended) ∧
      (state.streams identifier = none → state.lastStream < identifier))
    (arrivals : ∀ identifier, Arrived new ⟨connection, identifier⟩ →
      identifier ≤ next.lastStream ∧
        ∀ after fields content, next.streams identifier = some after →
          after.request ≠ .started fields content)
    (responses : ∀ identifier, Responded new ⟨connection, identifier⟩ →
      identifier ≤ next.lastStream ∧
        ∀ after, next.streams identifier = some after → after.response = .ended) :
    Tracks connection next (H ++ new) where
  known identifier after isStream := (streams identifier after isStream).1
  arrivedKnown identifier arrived := by
    rcases arrived_append.1 arrived with before | now
    · exact Nat.le_trans (old.arrivedKnown identifier before) last
    · exact (arrivals identifier now).1
  arrivedOver identifier after fields content arrived isStream isStarted := by
    rcases arrived_append.1 arrived with before | now
    · rcases (streams identifier after isStream).2.1 fields content isStarted with
        ⟨stream, fields', content', wasStream, wasStarted⟩ | above
      · exact old.arrivedOver identifier stream fields' content' before wasStream wasStarted
      · exact Nat.not_lt.2 (old.arrivedKnown identifier before) above
    · exact (arrivals identifier now).2 after fields content isStream isStarted
  arrived identifier after isStream hasArrived := by
    rcases (streams identifier after isStream).2.2.1 hasArrived with ⟨stream, wasStream, had⟩ | now
    · exact arrived_append.2 (.inl (old.arrived identifier stream wasStream had))
    · exact arrived_append.2 (.inr now)
  respondedKnown identifier responded := by
    rcases responded_append.1 responded with before | now
    · exact Nat.le_trans (old.respondedKnown identifier before) last
    · exact (responses identifier now).1
  respondedOver identifier after responded isStream := by
    rcases responded_append.1 responded with before | now
    · cases wasStream : state.streams identifier with
      | none =>
        exact absurd ((streams identifier after isStream).2.2.2.2 wasStream)
          (Nat.not_lt.2 (old.respondedKnown identifier before))
      | some stream =>
        exact (streams identifier after isStream).2.2.2.1 stream wasStream
          (old.respondedOver identifier stream before wasStream)
    · exact (responses identifier now).2 after isStream

/-! ### Steps of one kind

Most steps of a connection change one stream of the table, or none. -/

/-- A step that takes streams out of the table, and may open streams that it does not put there:
the client or the server resets a stream (6.4), or the server sends GOAWAY (6.8). -/
theorem Tracks.remove {connection : Conn} {state next : State Table} {H : List Event}
    (old : Tracks connection state H) (last : state.lastStream ≤ next.lastStream)
    (streams : ∀ identifier,
      next.streams identifier = state.streams identifier ∨ next.streams identifier = none) :
    Tracks connection next H := by
  have kept : ∀ identifier after, next.streams identifier = some after →
      state.streams identifier = some after := fun identifier after isStream => by
    rcases streams identifier with same | gone
    · exact same ▸ isStream
    · rw [gone] at isStream; cases isStream
  exact
    { known := fun identifier after isStream =>
        Nat.le_trans (old.known identifier after (kept _ _ isStream)) last
      arrivedKnown := fun identifier arrived =>
        Nat.le_trans (old.arrivedKnown identifier arrived) last
      arrivedOver := fun identifier after fields content arrived isStream =>
        old.arrivedOver identifier after fields content arrived (kept _ _ isStream)
      arrived := fun identifier after isStream => old.arrived identifier after (kept _ _ isStream)
      respondedKnown := fun identifier responded =>
        Nat.le_trans (old.respondedKnown identifier responded) last
      respondedOver := fun identifier after responded isStream =>
        old.respondedOver identifier after responded (kept _ _ isStream) }

/-- A step that leaves the table as it is. -/
theorem Tracks.same {connection : Conn} {state next : State Table} {H : List Event}
    (old : Tracks connection state H) (last : state.lastStream ≤ next.lastStream)
    (streams : next.streams = state.streams) : Tracks connection next H :=
  old.remove last fun identifier => .inl (congrFun streams identifier)

/-- Events that are not about the connection change nothing for it. -/
theorem Tracks.elsewhere {connection : Conn} {state : State Table} {H new : List Event}
    (old : Tracks connection state H)
    (arrivals : ∀ identifier, ¬ Arrived new ⟨connection, identifier⟩)
    (responses : ∀ identifier, ¬ Responded new ⟨connection, identifier⟩) :
    Tracks connection state (H ++ new) :=
  old.step (Nat.le_refl _)
    (fun identifier after isStream =>
      ⟨old.known identifier after isStream,
        fun fields content isStarted => .inl ⟨after, fields, content, isStream, isStarted⟩,
        fun hasArrived => .inl ⟨after, isStream, hasArrived⟩,
        fun before wasStream ended => Option.some.inj (wasStream.symm.trans isStream) ▸ ended,
        fun wasNone => by rw [wasNone] at isStream; cases isStream⟩)
    (fun identifier now => absurd now (arrivals identifier))
    (fun identifier now => absurd now (responses identifier))

/-- A step that changes one stream of the table, from `before` to `after`. What arrives or leaves
with the step does so on that stream. -/
theorem Tracks.change {connection : Conn} {state next : State Table} {H new : List Event}
    {identifier : Nat} {before after : Stream}
    (old : Tracks connection state H) (isStream : state.streams identifier = some before)
    (last : next.lastStream = state.lastStream)
    (streams : next.streams =
      fun other => if other = identifier then some after else state.streams other)
    (started : ∀ fields content, after.request = .started fields content →
      ∃ fields' content', before.request = .started fields' content')
    (hasArrived : after.request.Arrived →
      before.request.Arrived ∨ Arrived new ⟨connection, identifier⟩)
    (ended : before.response = .ended → after.response = .ended)
    (arrivals : ∀ other, Arrived new ⟨connection, other⟩ →
      other = identifier ∧ ∀ fields content, after.request ≠ .started fields content)
    (responses : ∀ other, Responded new ⟨connection, other⟩ →
      other = identifier ∧ after.response = .ended) :
    Tracks connection next (H ++ new) := by
  have streams : ∀ other, next.streams other =
      if other = identifier then some after else state.streams other :=
    fun other => congrFun streams other
  have known := old.known identifier before isStream
  refine old.step (Nat.le_of_eq last.symm) (fun other found isFound => ?_)
    (fun other now => ?_) (fun other now => ?_)
  · rw [streams] at isFound
    by_cases here : other = identifier
    · subst here
      rw [ite_eq_left rfl] at isFound
      cases isFound
      refine ⟨last ▸ known, fun fields content isStarted => ?_, fun arrived => ?_,
        fun stream wasStream wasEnded => ?_, fun wasNone => ?_⟩
      · obtain ⟨fields', content', wasStarted⟩ := started fields content isStarted
        exact .inl ⟨before, fields', content', isStream, wasStarted⟩
      · exact (hasArrived arrived).imp (fun had => ⟨before, isStream, had⟩) id
      · cases Option.some.inj (wasStream.symm.trans isStream)
        exact ended wasEnded
      · rw [wasNone] at isStream; cases isStream
    · rw [ite_eq_right here] at isFound
      exact ⟨last ▸ old.known other found isFound,
        fun fields content isStarted => .inl ⟨found, fields, content, isFound, isStarted⟩,
        fun arrived => .inl ⟨found, isFound, arrived⟩,
        fun stream wasStream wasEnded => Option.some.inj (wasStream.symm.trans isFound) ▸ wasEnded,
        fun wasNone => by rw [wasNone] at isFound; cases isFound⟩
  · obtain ⟨rfl, notStarted⟩ := arrivals other now
    refine ⟨last ▸ known, fun found fields content isFound => ?_⟩
    rw [streams, ite_eq_left rfl] at isFound
    cases isFound
    exact notStarted fields content
  · obtain ⟨rfl, isEnded⟩ := responses other now
    refine ⟨last ▸ known, fun found isFound => ?_⟩
    rw [streams, ite_eq_left rfl] at isFound
    cases isFound
    exact isEnded

/-- 5.1.1: a step in which the client opens the stream `identifier`, which was idle. If the step
puts the stream into the table, it is as `after`. -/
theorem Tracks.opened {connection : Conn} {state next : State Table} {H new : List Event}
    {identifier : Nat} {entry : Option Stream}
    (old : Tracks connection state H) (idle : state.Idle identifier) (client : byClient identifier)
    (last : next.lastStream = identifier)
    (streams : next.streams =
      fun other => if other = identifier then entry else state.streams other)
    (hasArrived : ∀ after, entry = some after → after.request.Arrived →
      Arrived new ⟨connection, identifier⟩)
    (arrivals : ∀ other, Arrived new ⟨connection, other⟩ →
      other = identifier ∧ ∀ after fields content, entry = some after →
        after.request ≠ .started fields content)
    (responses : ∀ other, Responded new ⟨connection, other⟩ →
      other = identifier ∧ ∀ after, entry = some after → after.response = .ended) :
    Tracks connection next (H ++ new) := by
  have streams : ∀ other, next.streams other =
      if other = identifier then entry else state.streams other :=
    fun other => congrFun streams other
  have above : state.lastStream < identifier := idle.2.resolve_left fun server => server client
  refine old.step (last ▸ Nat.le_of_lt above) (fun other found isFound => ?_)
    (fun other now => ?_) (fun other now => ?_)
  · rw [streams] at isFound
    by_cases here : other = identifier
    · subst here
      rw [ite_eq_left rfl] at isFound
      exact ⟨Nat.le_of_eq last.symm, fun _ _ _ => .inr above,
        fun arrived => .inr (hasArrived found isFound arrived),
        fun stream wasStream => (by rw [idle.1] at wasStream; cases wasStream),
        fun _ => above⟩
    · rw [ite_eq_right here] at isFound
      exact ⟨last ▸ Nat.le_of_lt (Nat.lt_of_le_of_lt (old.known other found isFound) above),
        fun fields content isStarted => .inl ⟨found, fields, content, isFound, isStarted⟩,
        fun arrived => .inl ⟨found, isFound, arrived⟩,
        fun stream wasStream wasEnded => Option.some.inj (wasStream.symm.trans isFound) ▸ wasEnded,
        fun wasNone => by rw [wasNone] at isFound; cases isFound⟩
  · obtain ⟨rfl, notStarted⟩ := arrivals other now
    refine ⟨Nat.le_of_eq last.symm, fun found fields content isFound => ?_⟩
    rw [streams, ite_eq_left rfl] at isFound
    exact notStarted found fields content isFound
  · obtain ⟨rfl, isEnded⟩ := responses other now
    refine ⟨Nat.le_of_eq last.symm, fun found isFound => ?_⟩
    rw [streams, ite_eq_left rfl] at isFound
    exact isEnded found isFound

theorem not_arrived_nil {i : ReqId} : ¬ Arrived [] i := by
  rintro (⟨_, h⟩ | ⟨_, h⟩) <;> cases h

theorem not_responded_nil {i : ReqId} : ¬ Responded [] i := by
  rintro ⟨_, h⟩
  cases h

/-- A step that changes one stream of the table, and with which nothing arrives or leaves. -/
theorem Tracks.changed {connection : Conn} {state next : State Table} {H : List Event}
    {identifier : Nat} {before after : Stream}
    (old : Tracks connection state H) (isStream : state.streams identifier = some before)
    (last : next.lastStream = state.lastStream)
    (streams : next.streams =
      fun other => if other = identifier then some after else state.streams other)
    (started : ∀ fields content, after.request = .started fields content →
      ∃ fields' content', before.request = .started fields' content')
    (hasArrived : after.request.Arrived → before.request.Arrived)
    (ended : before.response = .ended → after.response = .ended) :
    Tracks connection next H := by
  have tracked := old.change (new := []) isStream last streams started
    (fun arrived => .inl (hasArrived arrived)) ended
    (fun _ now => absurd now not_arrived_nil) (fun _ now => absurd now not_responded_nil)
  rwa [List.append_nil] at tracked

theorem not_arrived_started {fields : List Field} {content : Bytes} :
    ¬ (RequestState.started fields content).Arrived := by
  rintro (ended | refused) <;> contradiction

theorem not_arrived_failed : ¬ RequestState.failed.Arrived := by
  rintro (ended | refused) <;> contradiction

/-- 5.1.1: a step in which the client opens a stream that was idle, and on which no request has
arrived yet. -/
theorem Tracks.opens {connection : Conn} {state next : State Table} {H : List Event}
    {identifier : Nat} {after : Stream}
    (old : Tracks connection state H) (idle : state.Idle identifier) (client : byClient identifier)
    (last : next.lastStream = identifier)
    (streams : next.streams =
      fun other => if other = identifier then some after else state.streams other)
    (notArrived : ¬ after.request.Arrived) : Tracks connection next H := by
  have tracked := old.opened (new := []) idle client last streams
    (fun found isEntry arrived => absurd (Option.some.inj isEntry ▸ arrived) notArrived)
    (fun _ now => absurd now not_arrived_nil) (fun _ now => absurd now not_responded_nil)
  rwa [List.append_nil] at tracked

/-- A step that takes one stream out of the table. -/
theorem Tracks.removed {connection : Conn} {state next : State Table} {H : List Event}
    {identifier : Nat} (old : Tracks connection state H)
    (last : next.lastStream = state.lastStream)
    (streams : next.streams =
      fun other => if other = identifier then none else state.streams other) :
    Tracks connection next H :=
  old.remove (Nat.le_of_eq last.symm) fun other => by
    simp only [streams]
    by_cases here : other = identifier
    · exact .inr (ite_eq_left here)
    · exact .inl (ite_eq_right here)

/-- 5.1: a stream whose two sides have ended leaves the table. -/
theorem Tracks.closedIfEnded {connection : Conn} {state : State Table} {H : List Event}
    {identifier : Nat} {stream : Stream}
    (tracked : Tracks connection (state.setStream identifier (some stream)) H) :
    Tracks connection (state.setStream identifier stream.closedIfEnded) H :=
  tracked.remove (Nat.le_refl _) fun other => by
    show (if other = identifier then stream.closedIfEnded else state.streams other) =
        (if other = identifier then some stream else state.streams other) ∨
      (if other = identifier then stream.closedIfEnded else state.streams other) = none
    by_cases here : other = identifier
    · rw [ite_eq_left here, ite_eq_left here]
      unfold Stream.closedIfEnded
      split
      · exact .inr rfl
      · exact .inl rfl
    · rw [ite_eq_right here, ite_eq_right here]
      exact .inl rfl

/-- 6.9.2: a step that changes the streams of the table, but not their requests and responses. -/
theorem Tracks.windows {connection : Conn} {state next : State Table} {H : List Event}
    (change : Stream → Stream) (old : Tracks connection state H)
    (last : next.lastStream = state.lastStream)
    (streams : next.streams = fun identifier => (state.streams identifier).map change)
    (request : ∀ stream, (change stream).request = stream.request)
    (response : ∀ stream, (change stream).response = stream.response) :
    Tracks connection next H := by
  have was : ∀ identifier after, next.streams identifier = some after →
      ∃ before, state.streams identifier = some before ∧ after = change before :=
    fun identifier after isStream => by
      simp only [streams] at isStream
      cases wasStream : state.streams identifier with
      | none => rw [wasStream] at isStream; cases isStream
      | some before => rw [wasStream] at isStream; exact ⟨before, rfl, (Option.some.inj isStream).symm⟩
  exact
    { known := fun identifier after isStream => by
        obtain ⟨before, wasStream, rfl⟩ := was identifier after isStream
        exact last ▸ old.known identifier before wasStream
      arrivedKnown := fun identifier arrived => last ▸ old.arrivedKnown identifier arrived
      arrivedOver := fun identifier after fields content arrived isStream isStarted => by
        obtain ⟨before, wasStream, rfl⟩ := was identifier after isStream
        exact old.arrivedOver identifier before fields content arrived wasStream
          ((request before).symm.trans isStarted)
      arrived := fun identifier after isStream hasArrived => by
        obtain ⟨before, wasStream, rfl⟩ := was identifier after isStream
        exact old.arrived identifier before wasStream (request before ▸ hasArrived)
      respondedKnown := fun identifier responded => last ▸ old.respondedKnown identifier responded
      respondedOver := fun identifier after responded isStream => by
        obtain ⟨before, wasStream, rfl⟩ := was identifier after isStream
        exact (response before).trans (old.respondedOver identifier before responded wasStream) }

/-- 5.4.2: a stream error. -/
theorem Tracks.failStream {connection : Conn} {state : State Table} {H : List Event}
    (old : Tracks connection state H) (identifier : Nat) :
    Tracks connection (state.failStream identifier) H := by
  unfold State.failStream
  split
  · next stream isStream =>
    exact old.changed isStream rfl rfl (fun _ _ isStarted => nomatch isStarted)
      (fun arrived => absurd arrived not_arrived_failed) id
  · exact old

/-! ## What the client sends -/

theorem arrived_arrivedEvent {connection : Conn} {stream other : Nat} {request : Option Request} :
    Arrived [arrivedEvent connection (stream, request)] ⟨connection, other⟩ ↔ other = stream := by
  cases request <;> simp [Arrived, arrivedEvent]

theorem not_responded_arrivedEvent {connection : Conn} {arrived : Nat × Option Request}
    {i : ReqId} : ¬ Responded [arrivedEvent connection arrived] i := by
  obtain ⟨stream, request⟩ := arrived
  cases request <;> simp [Responded, arrivedEvent]

theorem allowed_arrivedEvent {connection : Conn} {stream : Nat} {request : Option Request}
    {H : List Event} :
    Allowed H (arrivedEvent connection (stream, request)) ↔ ¬ Arrived H ⟨connection, stream⟩ := by
  cases request <;> rfl

theorem arrivedState_ne_started {request : Option Request} {fields : List Field}
    {content : Bytes} :
    (if request.isSome then RequestState.ended else .refused) ≠ .started fields content := by
  split <;> exact nofun

/-- A step with which nothing arrives. -/
theorem Tracks.quiet {connection : Conn} {next : State Table} {H : List Event}
    (tracked : Tracks connection next H) :
    Tracks connection next
        (H ++ (none : Option (Nat × Option Request)).toList.map (arrivedEvent connection)) ∧
      WfFrom H ((none : Option (Nat × Option Request)).toList.map (arrivedEvent connection)) :=
  ⟨by simpa using tracked, trivial⟩

variable {hpack : Compression}

/-- A piece of the client keeps `Tracks`, and a request that it completes has a name that no
request before it has. -/
theorem Tracks.receives {connection : Conn} {state next : State hpack.Table} {piece : Piece}
    {arrived : Option (Nat × Option Request)} {H : List Event}
    (old : Tracks connection state H) (receives : Receives hpack state piece (.next next arrived)) :
    Tracks connection next (H ++ arrived.toList.map (arrivedEvent connection)) ∧
      WfFrom H (arrived.toList.map (arrivedEvent connection)) := by
  cases receives with
  | headersDiscarded started isBlock closed discards =>
    exact Tracks.quiet (old.same (Nat.le_refl _) rfl)
  | opensAfterGoaway started isBlock idle client isGoaway above =>
    exact Tracks.quiet
      (old.same (Nat.le_of_lt (idle.2.resolve_left fun server => server client)) rfl)
  | opens started isBlock idle client allowed =>
    exact Tracks.quiet (old.opens idle client rfl rfl not_arrived_started)
  | opensAndEnds started isBlock idle client allowed arrives =>
    refine ⟨old.opened idle client rfl rfl (fun _ _ _ => arrived_arrivedEvent.2 rfl)
        (fun other now =>
          ⟨arrived_arrivedEvent.1 now, fun after fields content isEntry isStarted => ?_⟩)
        (fun other now => absurd now not_responded_arrivedEvent),
      allowed_arrivedEvent.2 fun before => ?_, trivial⟩
    · cases isEntry
      exact arrivedState_ne_started isStarted
    · exact Nat.not_lt.2 (old.arrivedKnown _ before)
        (idle.2.resolve_left fun server => server client)
  | trailers started isBlock isStream isStarted arrives =>
    exact ⟨Tracks.closedIfEnded (old.change isStream rfl rfl
        (fun _ _ nowStarted => absurd nowStarted arrivedState_ne_started)
        (fun _ => .inr (arrived_arrivedEvent.2 rfl)) id
        (fun other now => ⟨arrived_arrivedEvent.1 now, fun _ _ => arrivedState_ne_started⟩)
        (fun other now => absurd now not_responded_arrivedEvent)),
      allowed_arrivedEvent.2 fun before => old.arrivedOver _ _ _ _ before isStream isStarted,
      trivial⟩
  | secondHeaders started isBlock isStream isStarted =>
    exact ⟨old.change isStream rfl rfl (fun _ _ nowStarted => nomatch nowStarted)
        (fun _ => .inr (arrived_arrivedEvent.2 rfl)) id
        (fun other now => ⟨arrived_arrivedEvent.1 now, fun _ _ => nofun⟩)
        (fun other now => absurd now not_responded_arrivedEvent),
      allowed_arrivedEvent.2 fun before => old.arrivedOver _ _ _ _ before isStream isStarted,
      trivial⟩
  | headersAfterEnd started isBlock isStream over =>
    exact Tracks.quiet (old.same (Nat.le_refl _) rfl)
  | dataDiscarded started notIdle notStarted => exact old.quiet
  | content started isStream isStarted =>
    exact Tracks.quiet (old.changed isStream rfl rfl (fun _ _ _ => ⟨_, _, isStarted⟩)
      (fun arrived => absurd arrived not_arrived_started) id)
  | lastContent started isStream isStarted arrives =>
    exact ⟨Tracks.closedIfEnded (old.change isStream rfl rfl
        (fun _ _ nowStarted => absurd nowStarted arrivedState_ne_started)
        (fun _ => .inr (arrived_arrivedEvent.2 rfl)) id
        (fun other now => ⟨arrived_arrivedEvent.1 now, fun _ _ => arrivedState_ne_started⟩)
        (fun other now => absurd now not_responded_arrivedEvent)),
      allowed_arrivedEvent.2 fun before => old.arrivedOver _ _ _ _ before isStream isStarted,
      trivial⟩
  | resetByClient started notIdle => exact Tracks.quiet (old.removed rfl rfl)
  | settings isClient fits =>
    exact Tracks.quiet (old.windows _ rfl rfl (fun _ => rfl) (fun _ => rfl))
  | settingsAck started => exact old.quiet
  | ping started => exact Tracks.quiet (old.same (Nat.le_refl _) rfl)
  | pingAck started => exact old.quiet
  | goaway started => exact old.quiet
  | connectionWindow started fits => exact Tracks.quiet (old.same (Nat.le_refl _) rfl)
  | windowOnClosed started notConnection closed => exact old.quiet
  | streamWindow started notConnection isStream fits =>
    exact Tracks.quiet
      (old.changed isStream rfl rfl (fun _ _ isStarted => ⟨_, _, isStarted⟩) id id)
  | streamWindowTooLarge started notConnection isStream tooLarge =>
    exact Tracks.quiet (old.changed isStream rfl rfl (fun _ _ isStarted => nomatch isStarted)
      (fun arrived => absurd arrived not_arrived_failed) id)
  | priority started => exact old.quiet
  | unknown started => exact old.quiet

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
    Tracks connection (receiveRaw hpack reading raw).1.state
        (H ++ (receiveRaw hpack reading raw).2.toList.map (arrivedEvent connection)) ∧
      WfFrom H ((receiveRaw hpack reading raw).2.toList.map (arrivedEvent connection)) := by
  generalize result : H2.receiveRaw hpack reading raw = step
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
        · next state arrived received =>
          subst result
          have receives := receive_receives reading.state (assemble_proper assembled)
          rw [received] at receives
          exact old.receives receives

/-- Frames of the client keep `Tracks`, and the requests that they complete have names that no
request before them has. -/
theorem Tracks.receiveFrames {connection : Conn} (frames : List (RawFrame × Bytes)) :
    ∀ {reading : Reading hpack.Table} {H : List Event}, Tracks connection reading.state H →
      Tracks connection (receiveFrames hpack reading frames).1.state
          (H ++ (receiveFrames hpack reading frames).2.map (arrivedEvent connection)) ∧
        WfFrom H ((receiveFrames hpack reading frames).2.map (arrivedEvent connection)) := by
  induction frames with
  | nil => exact fun old => ⟨by simpa [H2.receiveFrames] using old, trivial⟩
  | cons frame frames ih =>
    intro reading H old
    obtain ⟨raw, octets⟩ := frame
    unfold H2.receiveFrames
    split
    · exact ⟨by simpa using old, trivial⟩
    · obtain ⟨first, allowed⟩ := old.receiveRaw (hpack := hpack) raw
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
    Tracks connection (reading.receive hpack octets).1.state
        (H ++ (reading.receive hpack octets).2.map (arrivedEvent connection)) ∧
      WfFrom H ((reading.receive hpack octets).2.map (arrivedEvent connection)) := by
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

/-- A step with which nothing leaves. -/
theorem Tracks.silent {connection : Conn} {next : State Table} {H : List Event}
    (tracked : Tracks connection next H) :
    Tracks connection next (H ++ sentEvent connection false none) ∧
      WfFrom H (sentEvent connection false none) :=
  ⟨by simpa [sentEvent] using tracked, trivial⟩

/-- A piece that the server may send keeps `Tracks`, and a response that it completes goes to a
request that has arrived and has no response yet. -/
theorem Tracks.sends {connection : Conn} {state next : State hpack.Table} {piece : Piece}
    {response : Option (Nat × Response)} {H : List Event}
    (old : Tracks connection state H) (sends : Sends hpack state piece next response) :
    Tracks connection next (H ++ sentEvent connection false response) ∧
      WfFrom H (sentEvent connection false response) := by
  cases sends with
  | settings => exact Tracks.silent (old.same (Nat.le_refl _) rfl)
  | settingsAck started isOldest => exact Tracks.silent (old.same (Nat.le_refl _) rfl)
  | responseHead started isStream isNone arrived isBlock isResponse =>
    exact Tracks.silent (old.changed isStream rfl rfl (fun _ _ isStarted => ⟨_, _, isStarted⟩) id
      (fun ended => by rw [isNone] at ended; cases ended))
  | responseWithoutContent started isStream isNone arrived isBlock isResponse =>
    refine ⟨Tracks.closedIfEnded (old.change isStream rfl rfl
        (fun _ _ isStarted => ⟨_, _, isStarted⟩) .inl (fun _ => rfl)
        (fun other now => absurd now not_arrived_resp)
        (fun other now => ⟨responded_resp.1 now, rfl⟩)),
      ⟨old.arrived _ _ isStream arrived, fun responded => ?_⟩, trivial⟩
    have ended := old.respondedOver _ _ responded isStream
    rw [isNone] at ended
    cases ended
  | content started isStream isOpen arrived fitsStream fitsConnection =>
    exact Tracks.silent (old.changed isStream rfl rfl (fun _ _ isStarted => ⟨_, _, isStarted⟩) id
      (fun ended => by rw [isOpen] at ended; cases ended))
  | lastContent started isStream isOpen arrived fits isResponse =>
    refine ⟨Tracks.closedIfEnded (old.change isStream rfl rfl
        (fun _ _ isStarted => ⟨_, _, isStarted⟩) .inl (fun _ => rfl)
        (fun other now => absurd now not_arrived_resp)
        (fun other now => ⟨responded_resp.1 now, rfl⟩)),
      ⟨old.arrived _ _ isStream arrived, fun responded => ?_⟩, trivial⟩
    have ended := old.respondedOver _ _ responded isStream
    rw [isOpen] at ended
    cases ended
  | reset started notIdle => exact Tracks.silent (old.removed rfl rfl)
  | pingAck started isPing => exact Tracks.silent (old.same (Nat.le_refl _) rfl)
  | goaway started notHigher =>
    refine Tracks.silent (old.remove (Nat.le_refl _) fun other => ?_)
    show (if _ < other then none else state.streams other) = state.streams other ∨
      (if _ < other then none else state.streams other) = none
    split
    · exact .inr rfl
    · exact .inl rfl
  | windowUpdate started allowed => exact old.silent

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
  have junk : Tracks connection reading.state (H ++ sentEvent connection true none) ∧
      (true = false → WfFrom H (sentEvent connection true none)) :=
    ⟨old.elsewhere (fun _ => not_arrived_junk) (fun _ => not_responded_junk), nofun⟩
  generalize result : H2.sendRaw hpack reading raw octets = step
  unfold H2.sendRaw at result
  split at result
  · subst result; exact junk
  · split at result
    · split at result
      · subst result; exact junk
      · subst result
        exact ⟨by simpa [sentEvent, clean] using old, fun _ => by simp [sentEvent, clean, WfFrom]⟩
      · split at result
        · subst result; exact junk
        · next state response sent =>
          subst result
          obtain ⟨tracked, allowed⟩ := old.sends (connection := connection) (sends_of_send sent)
          exact ⟨by simpa [clean] using tracked, fun _ => by simpa [clean] using allowed⟩
    · subst result; exact junk

theorem junk_mem_sentEvent (connection : Conn) (response : Option (Nat × Response)) :
    Event.junk ⟨connection, 0⟩ ∈ sentEvent connection true response := by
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
    h2From hpack readings [.recv connection octets] =
      ((readings connection).receive hpack octets).2.map (arrivedEvent connection) := by
  simp [h2From]

theorem h2From_send (readings : Conn → Reading hpack.Table) (connection : Conn) (octets : Bytes) :
    h2From hpack readings [.send connection octets] =
      ((readings connection).send hpack connection octets).2 := by
  simp [h2From]

/-- What octets of a client add to the history. -/
theorem h2Of_recv (history : List NetEvent) (connection : Conn) (octets : Bytes) :
    h2Of hpack (history ++ [.recv connection octets]) =
      h2Of hpack history ++
        ((readingsAfter hpack history connection).receive hpack octets).2.map
          (arrivedEvent connection) := by
  rw [h2Of_snoc, h2From_recv]

/-- What octets of the server add to the history. -/
theorem h2Of_send (history : List NetEvent) (connection : Conn) (octets : Bytes) :
    h2Of hpack (history ++ [.send connection octets]) =
      h2Of hpack history ++
        ((readingsAfter hpack history connection).send hpack connection octets).2 := by
  rw [h2Of_snoc, h2From_send]

theorem readingsAfter_nil (connection : Conn) :
    readingsAfter hpack [] connection = Reading.initial hpack := rfl

theorem readingsAfter_recv (history : List NetEvent) (connection : Conn) (octets : Bytes) :
    readingsAfter hpack (history ++ [.recv connection octets]) connection =
      ((readingsAfter hpack history connection).receive hpack octets).1 := by
  rw [readingsAfter_snoc]
  simp [readingsFrom]

theorem readingsAfter_send (history : List NetEvent) (connection : Conn) (octets : Bytes) :
    readingsAfter hpack (history ++ [.send connection octets]) connection =
      ((readingsAfter hpack history connection).send hpack connection octets).1 := by
  rw [readingsAfter_snoc]
  simp [readingsFrom]

/-- What arrives on a connection is about that connection. -/
theorem arrived_map_arrivedEvent {connection : Conn} {arrived : List (Nat × Option Request)}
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
    {arrived : List (Nat × Option Request)} {i : ReqId} :
    ¬ Responded (arrived.map (arrivedEvent connection)) i := by
  rintro ⟨v, mem⟩
  obtain ⟨⟨stream, request⟩, _, same⟩ := List.mem_map.1 mem
  cases request <;> cases same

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
      · simp only [sentEvent, List.mem_append, Option.mem_toList, Option.map_eq_some_iff] at first
        rcases first with ⟨⟨stream, v⟩, _, rfl⟩ | junk
        · exact .inl ⟨stream, v, rfl⟩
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
      Tracks connection (readingsAfter hpack history connection).state (h2Of hpack history) := by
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
    (wf : Wf (h2Of hpack history)) : Wf (h2Of hpack (history ++ [.recv connection octets])) := by
  rw [h2Of_snoc, h2From_recv]
  exact (wf_append _ _).2 ⟨wf, ((tracks_h2Of history connection).receive octets).2⟩

/-- What the server sends keeps a well-formed history well-formed, unless it sends what it may not
send: octets that are not frames, or a frame that `Sends` does not allow. -/
theorem wf_send {history : List NetEvent} (connection : Conn) (octets : Bytes)
    (wf : Wf (h2Of hpack history))
    (allowed : ∀ i, Event.junk i ∉ h2Of hpack (history ++ [.send connection octets])) :
    Wf (h2Of hpack (history ++ [.send connection octets])) := by
  rw [h2Of_snoc, h2From_send] at allowed ⊢
  exact (wf_append _ _).2 ⟨wf, ((tracks_h2Of history connection).send octets).2 fun i mem =>
    allowed i (List.mem_append_right _ mem)⟩

theorem h2Of_accept (history : List NetEvent) (connection : Conn) :
    h2Of hpack (history ++ [.accept connection]) = h2Of hpack history := by
  simp [h2Of_snoc, h2From]

theorem h2Of_close (history : List NetEvent) (connection : Conn) :
    h2Of hpack (history ++ [.close connection]) = h2Of hpack history := by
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
    Wf (h2Of hpack history) ↔ ∀ i, Event.junk i ∉ h2Of hpack history := by
  refine ⟨fun wf i => not_junk_of_wfFrom wf i, ?_⟩
  induction history using snocInduction with
  | nil => exact fun _ => trivial
  | snoc history event ih =>
    intro allowed
    have before : Wf (h2Of hpack history) := ih fun i mem => allowed i (by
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
    {state : State hpack.Table} {response : Option (Nat × Response)}
    (whole : reading.sent = []) (clean : reading.junk = false)
    (maySend : MaySend reading.state frame) (small : frame.payloadLength < 2 ^ 24)
    (assembled : assemble reading.sending frame = .ok (sending, some piece))
    (sends : Sends hpack reading.state piece state response) :
    reading.send hpack connection frame.encode =
      ({ reading with sending, state }, sentEvent connection false response) := by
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
        (⟨before, prefaced, received, receiving, failed, [], sending, false⟩, none) := by
    unfold H2.sendRaw
    simp only [readFrame_of_isFrame isFrame, assembled]
    rw [ite_eq_left ⟨rfl, maySend⟩]
  simp [Reading.send, rawFrames_of_isRawFrame isRaw, H2.sendFrames, one, sentEvent]

/-- A server that sends a frame that it may send keeps the history well-formed. The history grows
by the response that the frame completes, if it completes one. Before the frame, the server has
sent whole frames (`whole`), and nothing that it may not send (`clean`). -/
theorem wf_send_frame (unique : hpack.Unique) {history : List NetEvent} {connection : Conn}
    {reading : Reading hpack.Table} {frame : Frame} {sending : Option Unfinished} {piece : Piece}
    {state : State hpack.Table} {response : Option (Nat × Response)}
    (wf : Wf (h2Of hpack history))
    (after : readingsAfter hpack history connection = reading)
    (whole : reading.sent = []) (clean : reading.junk = false)
    (maySend : MaySend reading.state frame) (small : frame.payloadLength < 2 ^ 24)
    (assembled : assemble reading.sending frame = .ok (sending, some piece))
    (sends : Sends hpack reading.state piece state response) :
    h2Of hpack (history ++ [.send connection frame.encode]) =
        h2Of hpack history ++ sentEvent connection false response ∧
      Wf (h2Of hpack (history ++ [.send connection frame.encode])) := by
  subst after
  rw [h2Of_snoc, h2From_send, Reading.send_frame unique whole clean maySend small assembled sends]
  exact ⟨rfl, (wf_append _ _).2 ⟨wf, ((tracks_h2Of history connection).sends sends).2⟩⟩

/-- The reading of the connection after such a frame. That of every other connection is as it
was. -/
theorem readingsAfter_send_frame (unique : hpack.Unique) {history : List NetEvent}
    {connection : Conn} {reading : Reading hpack.Table} {frame : Frame}
    {sending : Option Unfinished} {piece : Piece} {state : State hpack.Table}
    {response : Option (Nat × Response)}
    (after : readingsAfter hpack history connection = reading)
    (whole : reading.sent = []) (clean : reading.junk = false)
    (maySend : MaySend reading.state frame) (small : frame.payloadLength < 2 ^ 24)
    (assembled : assemble reading.sending frame = .ok (sending, some piece))
    (sends : Sends hpack reading.state piece state response) (other : Conn) :
    readingsAfter hpack (history ++ [.send connection frame.encode]) other =
      if other = connection then { reading with sending, state }
      else readingsAfter hpack history other := by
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
    reading.receive hpack clientPreface = ({ reading with prefaced := true }, []) := by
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
    {piece : Piece} {state : State hpack.Table} {arrived : Option (Nat × Option Request)}
    (whole : reading.received = []) (prefaced : reading.prefaced = true)
    (alive : reading.failed = false)
    (isRaw : IsRawFrame octets raw) (small : raw.payload.length ≤ serverSettings.maxFrameSize)
    (isFrame : IsFrame raw frame)
    (assembled : assemble reading.receiving frame = .ok (receiving, some piece))
    (receives : Receives hpack reading.state piece (.next state arrived)) :
    reading.receive hpack octets = ({ reading with receiving, state }, arrived.toList) := by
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
