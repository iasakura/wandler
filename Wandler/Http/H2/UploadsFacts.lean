/-
Facts about the requests that are arriving on a connection of HTTP/2
(`Wandler/Http/H2/Uploads.lean`).

* `beginning_iff`: `beginning` is the one request that `Begins` says.
* `beginning_eq_readRequest`: it is a program.
* `Uploading.step_of_right`: a server that answers only complete requests adds the events of
  `Wandler/Http/H2/Stream.lean`, and the requests that were arriving.
-/
module

public import Wandler.Http.H2.ReadMessage
public import Wandler.Http.H2.StreamFacts
public import Wandler.Http.H2.Uploads
public import Wandler.Http.UploadsFacts

@[expose] public section

namespace Wandler.H2

variable {limits : Limits} {hpack : Compression}

/-! ## What has arrived of a request -/

/-- At most one request has arrived. -/
theorem Begins.unique {fields : List Field} {content : Bytes} {r r' : Request}
    (h : Begins limits fields content r) (h' : Begins limits fields content r') : r = r' := by
  obtain ⟨whole, ⟨isRequest, -⟩, rfl⟩ := h
  obtain ⟨whole', ⟨isRequest', -⟩, rfl⟩ := h'
  generalize whole.body = body at isRequest
  generalize whole'.body = body' at isRequest'
  obtain ⟨isSection, -⟩ := isRequest
  obtain ⟨isSection', -⟩ := isRequest'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := isSection.unique isSection'
  rfl

theorem beginning_iff {fields : List Field} {content : Bytes} {r : Request} :
    beginning limits fields content = some r ↔ Begins limits fields content r := by
  unfold beginning
  constructor
  · intro h
    split at h
    · next found => cases h; exact found.choose_spec
    · cases h
  · intro h
    have found : ∃ r, Begins limits fields content r := ⟨r, h⟩
    rw [dite_eq_left found]
    exact congrArg some (found.choose_spec.unique h)

theorem beginning_none {fields : List Field} {content : Bytes} :
    beginning limits fields content = none ↔ ∀ r, ¬ Begins limits fields content r := by
  rw [Option.eq_none_iff_forall_ne_some]
  exact forall_congr' fun r => not_congr beginning_iff

/-- A request that is complete had begun, and with the same head. -/
theorem begins_of_arrives {fields : List Field} {content : Bytes} {whole : Request}
    (arrives : Arrives limits fields content (.ok whole)) (before : Bytes) :
    Begins limits fields before { whole with body := before } := by
  have isBody := arrives.1.body_eq
  subst isBody
  exact ⟨whole, arrives, rfl⟩

/-- More content is more of the same request. -/
theorem Begins.more {fields : List Field} {content : Bytes} {r : Request}
    (h : Begins limits fields content r) (more : Bytes) :
    Begins limits fields more { r with body := more } := by
  obtain ⟨whole, arrives, rfl⟩ := h
  exact ⟨whole, arrives, rfl⟩

theorem Begins.body {fields : List Field} {content : Bytes} {r : Request}
    (h : Begins limits fields content r) : r.body = content := by
  obtain ⟨whole, -, rfl⟩ := h; rfl

/-- The length that the header section says, or else 0. -/
def saidLength (fields : List Field) : Nat :=
  match Fields.values fields (ascii "content-length") with
  | value :: _ => (Bytes.toNat? value).getD 0
  | [] => 0

theorem values_pseudo {pseudo regular : List Field} (isPseudo : ∀ field ∈ pseudo,
    H2.isPseudo field = true) :
    Fields.values (pseudo ++ regular) (ascii "content-length") =
      Fields.values regular (ascii "content-length") := by
  have none : Fields.values pseudo (ascii "content-length") = [] := by
    unfold Fields.values
    rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro field mem same
    have same : Bytes.toLower field.name = ascii "content-length" := by simpa using same
    have colon := isPseudo field mem
    unfold H2.isPseudo at colon
    have colon : field.name.head? = some 0x3a := by simpa using colon
    cases isName : field.name with
    | nil => rw [isName] at colon; cases colon
    | cons first rest =>
      rw [isName] at colon same
      cases colon
      exact absurd same (by
        unfold Bytes.toLower
        rw [List.map_cons]
        intro same
        exact absurd (congrArg List.head? same) (by
          rw [List.head?_cons]; decide))
  unfold Fields.values at none ⊢
  rw [List.filter_append, List.map_append, none, List.nil_append]

/-- `beginning` is the request that the header section is with some content that is as long as it
says. -/
theorem beginning_eq_readRequest (limits : Limits) (fields : List Field) (content : Bytes) :
    beginning limits fields content =
      match readRequest limits fields (List.replicate (saidLength fields) 0) with
      | .ok whole => some { whole with body := content }
      | .error _ => none := by
  split
  · next whole read =>
    rw [beginning_iff]
    have both := readRequest_iff.1 read
    refine ⟨whole, ?_, rfl⟩
    rw [both.1.body_eq]; exact both
  · next why read =>
    rw [beginning_none]
    rintro r ⟨whole, ⟨isRequest, supported⟩, -⟩
    have fits := supported.body
    generalize whole.body = body at isRequest fits
    obtain ⟨isSection, valid, noConnection, agrees, length⟩ := isRequest
    next regular method path authority =>
    obtain ⟨pseudo, scheme, split, plain, perm, rest⟩ := isSection
    have same : Fields.values fields (ascii "content-length") =
        Fields.values regular (ascii "content-length") := by
      rw [split]
      exact values_pseudo fun field mem => controlData_isPseudo field (perm.subset mem)
    have isLength : ContentLengthIs regular (List.replicate (saidLength fields) (0 : Byte)).length ∧
        saidLength fields ≤ limits.body := by
      rw [List.length_replicate]
      unfold saidLength
      rw [same]
      cases values : Fields.values regular (ascii "content-length") with
      | nil => exact ⟨fun value mem => (by rw [values] at mem; cases mem), Nat.zero_le _⟩
      | cons value more =>
        have said := length value (by rw [values]; exact List.mem_cons_self)
        dsimp only
        rw [said]
        exact ⟨length, fits⟩
    have read' : readRequest limits fields (List.replicate (saidLength fields) 0) = .ok
        ⟨method, path, handlerFields authority regular, List.replicate (saidLength fields) 0,
          ascii "HTTP/2.0"⟩ :=
      readRequest_iff.2 ⟨.request ⟨pseudo, scheme, split, plain, perm, rest⟩ valid noConnection
        agrees isLength.1, supported.head, supported.scheme, supported.host, supported.length, by
          rw [List.length_replicate]; exact isLength.2⟩
    rw [read'] at read; cases read

/-! ## What the server may send anyway -/

variable {Table : Type}

/-- To take the requests that are arriving for complete ones is as if more had arrived. -/
theorem ClientSide.completed_grows (client : ClientSide Table) :
    client.Grows (client.completed limits) :=
  { ClientSide.Grows.refl client with
    requests := fun stream request _ isRequest arrived => by
      unfold ClientSide.completed
      dsimp only
      rw [isRequest]
      cases request with
      | started fields content => exact absurd arrived id
      | _ => rfl }

/-- A server shows parts only of responses to requests that are complete. -/
theorem Sends.answers {state : State hpack.Table} {piece : Piece} {server : ServerSide hpack.Table}
    {parts : List (Nat × Part)} (sends : Sends hpack state piece server parts) {stream : Nat}
    {part : Part} (mem : (stream, part) ∈ parts) : ∃ method, state.Answers stream method := by
  have ofData : ∀ {other : Nat} {data : Bytes}, (stream, part) ∈ dataPart other data →
      stream = other := fun {other data} mem => by
    unfold dataPart at mem
    split at mem
    · cases mem
    · cases List.mem_singleton.1 mem; rfl
  cases sends with
  | responseHead _ answers => cases List.mem_singleton.1 mem; exact ⟨_, answers⟩
  | responseWithoutContent _ answers =>
    rcases List.mem_cons.1 mem with same | mem
    · cases same; exact ⟨_, answers⟩
    · cases List.mem_singleton.1 mem; exact ⟨_, answers⟩
  | content _ answers => cases ofData mem; exact ⟨_, answers⟩
  | lastContent _ answers =>
    rcases List.mem_append.1 mem with mem | mem
    · cases ofData mem; exact ⟨_, answers⟩
    · cases List.mem_singleton.1 mem; exact ⟨_, answers⟩
  | _ => cases mem

/-- If the server may send a frame, it may send it when the client's side has grown, and the frame
does the same. -/
theorem sendRaw_grows (unique : hpack.Unique) {reading : Reading hpack.Table}
    {client : ClientSide hpack.Table} (sound : reading.state.Sound)
    (grows : reading.state.client.Grows client) {raw : RawFrame} {octets : Bytes}
    (clean : (sendRaw hpack reading raw octets).1.junk = false) :
    sendRaw hpack { reading with state := { reading.state with client } } raw octets =
        ({ (sendRaw hpack reading raw octets).1 with
            state := { (sendRaw hpack reading raw octets).1.state with client } },
          (sendRaw hpack reading raw octets).2) ∧
      (sendRaw hpack reading raw octets).1.state.Sound ∧
      (sendRaw hpack reading raw octets).1.state.client = reading.state.client ∧
      ∀ stream part, (stream, part) ∈ (sendRaw hpack reading raw octets).2 →
        ∃ method, reading.state.Answers stream method := by
  have peer := State.peer_grows sound grows
  unfold sendRaw at clean ⊢
  split at clean
  · cases clean
  · next frame isFrame =>
    dsimp only at clean ⊢
    have may : MaySend { reading.state with client } frame ↔ MaySend reading.state frame := by
      unfold MaySend; rw [peer]
    split at clean
    · next ok =>
      rw [ite_eq_left ok, ite_eq_left ⟨ok.1, may.2 ok.2⟩]
      split at clean
      · cases clean
      · next sending assembled =>
        exact ⟨rfl, sound, rfl, fun _ _ mem => by cases mem⟩
      · next sending piece assembled =>
        split at clean
        · cases clean
        · next server parts isSend =>
          have sends := sends_of_send isSend
          rw [send_of_sends unique (sends.of_grows sound grows)]
          exact ⟨rfl, Sends.sound sound sends, rfl, fun _ _ mem => sends.answers mem⟩
    · cases clean

/-- If no part is of a request that is arriving, or of an early answer, no event is early. -/
theorem partEvents_of_arrived (connection : Conn) (client : ClientSide Table)
    (parts : List (Nat × Part)) (notArriving : ∀ stream part, (stream, part) ∈ parts →
      client.isArriving stream = false) :
    partEvents connection client (fun _ => none) parts =
      (fun _ => none, (parts.map (partEvent connection)).map .stream) := by
  induction parts with
  | nil => rfl
  | cons part parts ih =>
    obtain ⟨stream, part⟩ := part
    unfold partEvents
    rw [notArriving stream part List.mem_cons_self,
      ih fun stream part mem => notArriving stream part (List.mem_cons_of_mem _ mem)]
    rfl

theorem State.Answers.not_arriving {state : State Table} {stream : Nat} {method : Bytes}
    (answers : state.Answers stream method) : state.client.isArriving stream = false := by
  obtain ⟨request, isRequest, arrived, -⟩ := answers.arrived
  unfold ClientSide.isArriving
  rw [isRequest]
  cases request with
  | started => exact absurd arrived id
  | _ => rfl

/-- A frame that the server may send anyway does what it does in the history of complete
requests. -/
theorem Uploading.sendRaw_of_right (unique : hpack.Unique) {reading : Reading hpack.Table}
    (connection : Conn) (sound : reading.state.Sound) {raw : RawFrame} {octets : Bytes}
    (clean : (H2.sendRaw hpack reading raw octets).1.junk = false) :
    ({ reading } : Uploading hpack.Table).sendRaw limits hpack connection raw octets =
      ({ reading := (H2.sendRaw hpack reading raw octets).1 },
        (sentParts connection false (H2.sendRaw hpack reading raw octets).2).map .stream) := by
  obtain ⟨same, -, sameClient, answers⟩ :=
    sendRaw_grows unique sound (reading.state.client.completed_grows (limits := limits)) clean
  unfold Uploading.sendRaw
  dsimp only
  rw [same]
  dsimp only
  have events := partEvents_of_arrived connection reading.state.client
    (H2.sendRaw hpack reading raw octets).2 fun stream part mem => by
      obtain ⟨_, answers⟩ := answers stream part mem
      exact answers.not_arriving
  rw [events, clean]
  have sameRequests : ({ reading.state.client with
      requests := fun stream =>
        if stream ∈ (H2.sendRaw hpack reading raw octets).2.map (·.1) then
          (reading.state.client.completed limits).requests stream
        else reading.state.client.requests stream } : ClientSide hpack.Table) =
      reading.state.client := by
    have each : ∀ stream, (if stream ∈ (H2.sendRaw hpack reading raw octets).2.map (·.1) then
          (reading.state.client.completed limits).requests stream
        else reading.state.client.requests stream) = reading.state.client.requests stream := by
      intro stream
      split
      · next isPart =>
        obtain ⟨⟨other, part⟩, mem, isStream⟩ := List.mem_map.1 isPart
        cases isStream
        obtain ⟨_, answers⟩ := answers _ part mem
        obtain ⟨request, isRequest, arrived, -⟩ := answers.arrived
        rw [isRequest]
        exact (reading.state.client.completed_grows (limits := limits)).requests _ _ answers.opened
          isRequest arrived
      · rfl
    rw [funext each]
  rw [sameRequests]
  generalize H2.sendRaw hpack reading raw octets = result at clean sameClient
  obtain ⟨⟨⟨client, server⟩, prefaced, received, receiving, failed, sent, sending, junk⟩, parts⟩ :=
    result
  cases clean
  cases sameClient
  simp [sentParts]

/-- The same for frames, one after the other. -/
theorem Uploading.sendFrames_of_right (unique : hpack.Unique) (connection : Conn)
    (frames : List (RawFrame × Bytes)) :
    ∀ reading : Reading hpack.Table, reading.state.Sound →
      (H2.sendFrames hpack connection reading frames).1.junk = false →
      ({ reading } : Uploading hpack.Table).sendFrames limits hpack connection frames =
          ({ reading := (H2.sendFrames hpack connection reading frames).1 },
            (framesParts hpack connection reading frames).map .stream) ∧
        (H2.sendFrames hpack connection reading frames).1.state.Sound := by
  induction frames with
  | nil => exact fun _ sound _ => ⟨rfl, sound⟩
  | cons frame frames ih =>
    intro reading sound clean
    obtain ⟨raw, octets⟩ := frame
    unfold H2.sendFrames at clean ⊢
    unfold Uploading.sendFrames framesParts
    by_cases junk : reading.junk = true
    · rw [ite_eq_left junk] at clean
      rw [junk] at clean; cases clean
    · simp only [junk, Bool.false_eq_true, ↓reduceIte] at clean ⊢
      have now : (H2.sendRaw hpack reading raw octets).1.junk = false := by
        cases isJunk : (H2.sendRaw hpack reading raw octets).1.junk with
        | false => rfl
        | true => rw [sendFrames_junk isJunk, isJunk] at clean; cases clean
      obtain ⟨-, soundNext, -⟩ :=
        sendRaw_grows unique sound (.refl reading.state.client) now
      rw [Uploading.sendRaw_of_right unique connection sound now]
      dsimp only
      obtain ⟨same, soundLast⟩ := ih _ soundNext clean
      rw [same, now]
      exact ⟨by rw [List.map_append], soundLast⟩

/-! ## The same history -/

/-- The requests that are arriving are all that `framesUploads` adds to what has arrived. -/
theorem streamIn_framesUploads (connection : Conn) (frames : List (RawFrame × Bytes)) :
    ∀ reading : Reading hpack.Table,
      streamIn (framesUploads limits hpack connection reading frames) =
        ((receiveFrames limits hpack reading frames).2.map (arrivedEvent connection)).map
          .whole := by
  induction frames with
  | nil => exact fun _ => rfl
  | cons frame frames ih =>
    intro reading
    obtain ⟨raw, octets⟩ := frame
    unfold framesUploads receiveFrames
    split
    · rfl
    · dsimp only
      rw [streamIn_append, streamIn_append, ih, List.map_append, List.map_append]
      congr 1
      have quiet : ∀ before after : ClientSide hpack.Table,
          streamIn (arrivingEvents limits connection raw.stream before after) = [] := by
        intro before after
        unfold arrivingEvents
        split
        · rfl
        · split
          · next fields content _ => cases beginning limits fields content <;> rfl
          · rfl
      rw [quiet, List.append_nil]
      cases (receiveRaw limits hpack reading raw).2 <;> rfl

theorem streamIn_receiveUploads (connection : Conn) (reading : Reading hpack.Table)
    (octets : Bytes) :
    streamIn (reading.receiveUploads limits hpack connection octets) =
      ((reading.receive limits hpack octets).2.map (arrivedEvent connection)).map .whole := by
  unfold Reading.receiveUploads Reading.receive
  split
  · rfl
  · dsimp only
    split
    · rfl
    · exact streamIn_framesUploads connection _ _

/-- What the client sends lets its side grow. -/
theorem Reading.receive_grows (reading : Reading hpack.Table) (octets : Bytes) :
    reading.state.client.Grows (reading.receive limits hpack octets).1.state.client := by
  unfold Reading.receive
  split
  · exact .refl _
  · dsimp only
    have same : ({ reading with received := reading.received ++ octets } :
        Reading hpack.Table).afterPreface.state = reading.state := afterPreface_state _
    generalize ({ reading with received := reading.received ++ octets } :
      Reading hpack.Table).afterPreface = arrived at same ⊢
    rw [← same]
    split
    · exact .refl _
    · exact receiveFrames_grows { arrived with received := (rawFrames arrived.received).2 } _

theorem Reading.receive_sound {reading : Reading hpack.Table} (sound : reading.state.Sound)
    (octets : Bytes) : (reading.receive limits hpack octets).1.state.Sound := by
  have server := reading.receive_server (limits := limits) octets
  have grows := reading.receive_grows (limits := limits) octets
  have next := sound.grows grows
  unfold State.Sound at next ⊢
  rw [server]; exact next

theorem Reading.receive_junk (reading : Reading hpack.Table) (octets : Bytes) :
    (reading.receive limits hpack octets).1.junk = reading.junk := by
  unfold Reading.receive
  split
  · rfl
  · dsimp only
    have same : ({ reading with received := reading.received ++ octets } :
        Reading hpack.Table).afterPreface.junk = reading.junk := by
      unfold Reading.afterPreface
      repeat' split
      all_goals rfl
    generalize ({ reading with received := reading.received ++ octets } :
      Reading hpack.Table).afterPreface = arrived at same ⊢
    rw [← same]
    split
    · rfl
    · exact (receiveFrames_same { arrived with received := (rawFrames arrived.received).2 } _).junk

/-- What a network event of the connection adds, if the server answers only complete requests: what
`Reading.receive` and `Reading.sendParts` say, and the requests that were arriving. -/
theorem Uploading.step_of_right (unique : hpack.Unique) {connection : Conn}
    {reading : Reading hpack.Table} (sound : reading.state.Sound) (e : NetEvent)
    (clean : ∀ c octets, e = .send c octets →
      (reading.send hpack connection octets).1.junk = false) :
    (({ reading } : Uploading hpack.Table).step limits hpack connection e).1 =
        { reading := match e with
            | .recv _ octets => (reading.receive limits hpack octets).1
            | .send _ octets => (reading.send hpack connection octets).1
            | _ => reading } ∧
      streamIn (({ reading } : Uploading hpack.Table).step limits hpack connection e).2 =
        (match e with
        | .recv _ octets =>
          ((reading.receive limits hpack octets).2.map (arrivedEvent connection)).map .whole
        | .send _ octets => reading.sendParts hpack connection octets
        | _ => []) ∧
      (({ reading } : Uploading hpack.Table).step limits hpack connection
        e).1.reading.state.Sound := by
  cases e with
  | accept c => exact ⟨rfl, rfl, sound⟩
  | close c => exact ⟨rfl, rfl, sound⟩
  | recv c octets =>
    exact ⟨rfl, streamIn_receiveUploads connection reading octets,
      Reading.receive_sound sound octets⟩
  | send c octets =>
    have clean := clean c octets rfl
    unfold Uploading.step Reading.send Reading.sendParts
    unfold Reading.send at clean
    dsimp only at clean ⊢
    by_cases junk : reading.junk = true
    · rw [ite_eq_left junk, junk] at clean; cases clean
    · simp only [ite_eq_right junk] at clean ⊢
      obtain ⟨same, next⟩ := Uploading.sendFrames_of_right (limits := limits) unique connection
        (rawFrames (reading.sent ++ octets)).1
        { reading with sent := (rawFrames (reading.sent ++ octets)).2 } sound clean
      rw [same]
      exact ⟨rfl, streamIn_stream _, next⟩

/-- If the server sends what it may not send, there is an event. -/
theorem junk_of_sendFrames (connection : Conn) (frames : List (RawFrame × Bytes)) :
    ∀ reading : Reading hpack.Table, reading.junk = false →
      (H2.sendFrames hpack connection reading frames).1.junk = true →
      Event.junk ⟨connection, 0⟩ ∈ (H2.sendFrames hpack connection reading frames).2 := by
  induction frames with
  | nil => exact fun _ clean junk => by cases clean.symm.trans junk
  | cons frame frames ih =>
    intro reading clean junk
    obtain ⟨raw, octets⟩ := frame
    unfold H2.sendFrames at junk ⊢
    have notJunk : ¬ reading.junk = true := by rw [clean]; exact Bool.false_ne_true
    simp only [ite_eq_right notJunk] at junk ⊢
    cases isJunk : (H2.sendRaw hpack reading raw octets).1.junk with
    | false => exact List.mem_append_right _ (ih _ isJunk junk)
    | true => exact List.mem_append_left _ (junk_mem_sentEvent connection _)

theorem junk_of_send {connection : Conn} {reading : Reading hpack.Table} {octets : Bytes}
    (clean : reading.junk = false) (junk : (reading.send hpack connection octets).1.junk = true) :
    Event.junk ⟨connection, 0⟩ ∈ (reading.send hpack connection octets).2 := by
  have notJunk : ¬ reading.junk = true := by rw [clean]; exact Bool.false_ne_true
  unfold Reading.send at junk ⊢
  simp only [ite_eq_right notJunk] at junk ⊢
  exact junk_of_sendFrames connection _ _ clean junk

theorem Uploading.run_snoc (connection : Conn) (own : List NetEvent) (e : NetEvent) :
    ∀ uploading : Uploading hpack.Table,
      uploading.run limits hpack connection (own ++ [e]) =
        (((uploading.run limits hpack connection own).1.step limits hpack connection e).1,
          (uploading.run limits hpack connection own).2 ++
            ((uploading.run limits hpack connection own).1.step limits hpack connection e).2) := by
  induction own with
  | nil => intro uploading; simp [Uploading.run]
  | cons first own ih =>
    intro uploading
    rw [List.cons_append, Uploading.run, Uploading.run]
    dsimp only
    rw [ih]
    simp

end Wandler.H2
