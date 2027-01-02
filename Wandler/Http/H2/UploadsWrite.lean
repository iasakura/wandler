/-
A write of a server of HTTP/2 whose handlers read bodies while they arrive, which the network may take in
several parts.

* `Uploading.step_two`: two parts that are sent one after the other do what they do together.
* `LeavesWhole`, `LeavesEarly`: the events that a write still adds may leave next, as parts of the
  response to a complete request, or of an early answer.
* `Uploading.Hears.leavesWhole`, `Uploading.Hears.leavesEarly`: they may at the start of a write.
-/
module

public import Wandler.Http.H2.UploadsHeard
public import Wandler.Http.VersionsUploadsHttp1

@[expose] public section

namespace Wandler.H2

variable {Table : Type} {limits : Limits} {hpack : Compression} {c : Conn}

/-! ## Two parts of a write -/

theorem Uploading.sendRaw_sent (uploading : Uploading hpack.Table) (sent : Bytes) (raw : RawFrame)
    (octets : Bytes) :
    ({ uploading with reading := { uploading.reading with sent } } :
        Uploading hpack.Table).sendRaw limits hpack c raw octets =
      ({ (uploading.sendRaw limits hpack c raw octets).1 with
          reading := { (uploading.sendRaw limits hpack c raw octets).1.reading with sent } },
        (uploading.sendRaw limits hpack c raw octets).2) := by
  unfold Uploading.sendRaw
  dsimp only
  rw [H2.sendRaw_sent { uploading.reading with
    state := { uploading.reading.state with
      client := uploading.reading.state.client.completed limits } } sent raw octets]

theorem Uploading.sendFrames_sent (sent : Bytes) (frames : List (RawFrame × Bytes)) :
    ∀ uploading : Uploading hpack.Table,
      ({ uploading with reading := { uploading.reading with sent } } :
          Uploading hpack.Table).sendFrames limits hpack c frames =
        ({ (uploading.sendFrames limits hpack c frames).1 with
            reading := { (uploading.sendFrames limits hpack c frames).1.reading with sent } },
          (uploading.sendFrames limits hpack c frames).2) := by
  induction frames with
  | nil => exact fun _ => rfl
  | cons frame frames ih =>
    intro uploading
    obtain ⟨raw, octets⟩ := frame
    unfold Uploading.sendFrames
    dsimp only
    split
    · rfl
    · rw [Uploading.sendRaw_sent]
      dsimp only
      rw [ih]

theorem Uploading.sendFrames_cons {uploading : Uploading hpack.Table}
    (clean : ¬ uploading.reading.junk = true) (raw : RawFrame) (octets : Bytes)
    (frames : List (RawFrame × Bytes)) :
    uploading.sendFrames limits hpack c ((raw, octets) :: frames) =
      (((uploading.sendRaw limits hpack c raw octets).1.sendFrames limits hpack c frames).1,
        (uploading.sendRaw limits hpack c raw octets).2 ++
          ((uploading.sendRaw limits hpack c raw octets).1.sendFrames limits hpack c frames).2) :=
  ite_eq_right clean

theorem Uploading.sendFrames_append (first second : List (RawFrame × Bytes)) :
    ∀ uploading : Uploading hpack.Table,
      uploading.sendFrames limits hpack c (first ++ second) =
        (((uploading.sendFrames limits hpack c first).1.sendFrames limits hpack c second).1,
          (uploading.sendFrames limits hpack c first).2 ++
            ((uploading.sendFrames limits hpack c first).1.sendFrames limits hpack c second).2) := by
  induction first with
  | nil => exact fun _ => rfl
  | cons frame first ih =>
    intro uploading
    obtain ⟨raw, octets⟩ := frame
    by_cases junk : uploading.reading.junk = true
    · rw [Uploading.sendFrames_junk junk, Uploading.sendFrames_junk junk,
        Uploading.sendFrames_junk junk]
      rfl
    · rw [List.cons_append, Uploading.sendFrames_cons junk, Uploading.sendFrames_cons junk, ih,
        List.append_assoc]

theorem Uploading.step_send_eq {uploading : Uploading hpack.Table}
    (clean : uploading.reading.junk = false) (c' : Conn) (octets : Bytes) :
    uploading.step limits hpack c (.send c' octets) =
      ({ (uploading.sendFrames limits hpack c (rawFrames (uploading.reading.sent ++ octets)).1).1 with
          reading := { (uploading.sendFrames limits hpack c
            (rawFrames (uploading.reading.sent ++ octets)).1).1.reading with
              sent := (rawFrames (uploading.reading.sent ++ octets)).2 } },
        (uploading.sendFrames limits hpack c (rawFrames (uploading.reading.sent ++ octets)).1).2) := by
  unfold Uploading.step
  dsimp only
  rw [ite_eq_right (by rw [clean]; exact Bool.false_ne_true), Uploading.sendFrames_sent]

/-- Octets that leave in two parts do what they do together. -/
theorem Uploading.step_two (uploading : Uploading hpack.Table) (c' : Conn) (first second : Bytes)
    (clean : (uploading.step limits hpack c (.send c' first)).1.reading.junk = false) :
    uploading.step limits hpack c (.send c' (first ++ second)) =
      (((uploading.step limits hpack c (.send c' first)).1.step limits hpack c (.send c' second)).1,
        (uploading.step limits hpack c (.send c' first)).2 ++
          ((uploading.step limits hpack c (.send c' first)).1.step limits hpack c
            (.send c' second)).2) := by
  cases junk : uploading.reading.junk with
  | true =>
    have same : uploading.step limits hpack c (.send c' first) = (uploading, []) := ite_eq_left junk
    rw [same, junk] at clean; cases clean
  | false =>
    rw [Uploading.step_send_eq junk c' first] at clean ⊢
    rw [Uploading.step_send_eq junk, Uploading.step_send_eq clean, ← List.append_assoc,
      rawFrames_append]
    dsimp only
    rw [Uploading.sendFrames_append, Uploading.sendFrames_sent (rawFrames
      (uploading.reading.sent ++ first)).2 _ (uploading.sendFrames limits hpack c
        (rawFrames (uploading.reading.sent ++ first)).1).1]

/-- If two parts that leave one after the other show no error of the server, nor does the first. -/
theorem Uploading.step_first (uploading : Uploading hpack.Table) (c' : Conn) (first second : Bytes)
    (clean : (uploading.step limits hpack c (.send c' (first ++ second))).1.reading.junk = false) :
    (uploading.step limits hpack c (.send c' first)).1.reading.junk = false := by
  cases junk : uploading.reading.junk with
  | true =>
    have same : uploading.step limits hpack c (.send c' (first ++ second)) = (uploading, []) :=
      ite_eq_left junk
    rw [same, junk] at clean; cases clean
  | false =>
    cases now : (uploading.step limits hpack c (.send c' first)).1.reading.junk with
    | false => rfl
    | true =>
      rw [Uploading.step_send_eq junk c' first] at now
      rw [Uploading.step_send_eq junk, ← List.append_assoc, rawFrames_append] at clean
      dsimp only at now clean
      rw [Uploading.sendFrames_append, Uploading.sendFrames_junk now, now] at clean
      cases clean

theorem Uploading.step_nothing {uploading : Uploading hpack.Table}
    (whole : uploading.reading.sent = []) (c' : Conn) :
    uploading.step limits hpack c (.send c' []) = (uploading, []) := by
  obtain ⟨reading, early⟩ := uploading
  dsimp only at whole
  cases junk : reading.junk with
  | true => exact ite_eq_left junk
  | false =>
    rw [Uploading.step_send_eq junk]
    dsimp only
    rw [whole, List.append_nil, rawFrames_none (by rfl)]
    unfold Uploading.sendFrames
    rw [← whole]

/-! ## What is left of a write -/

/-- The events `left` are the next parts of the response to the message `message`, which is in the
history. `parts` are all parts of the write. -/
def LeavesWhole (c : Conn) (one : Answer) (message : Except Refusal Request)
    (parts : List (Nat × Part)) (uploads left : List UploadEvent) : Prop :=
  ∃ events, left = events.map .stream ∧
    MayLeave (streamIn uploads) ⟨c, one.stream⟩ one.response events ∧
    inEvent c one.stream message ∈ wholeOf (streamIn uploads) ∧
    Allowed (wholeOf (streamIn uploads)) (.resp ⟨c, one.stream⟩ one.response) ∧
    (.whole (.resp ⟨c, one.stream⟩ one.response) ∈ events →
      one.ended = true ∧ (one.stream, .ended one.response) ∈ parts)

/-- The events `left` are the next parts of an early answer, whose handler has read `seen`. -/
def LeavesEarly (c : Conn) (one : Answer) (seen : Request) (parts : List (Nat × Part))
    (uploads left : List UploadEvent) : Prop :=
  ∃ lefts, left = lefts.map (.early ⟨c, one.stream⟩) ∧ MayLeaveEarly one.response lefts ∧
    ¬ Arrived (wholeOf (streamIn uploads)) ⟨c, one.stream⟩ ∧
    (∃ r, arrivedIn uploads ⟨c, one.stream⟩ = some r ∧ seen.Begins r) ∧
    ((∃ left ∈ lefts, left.ended = true) → (one.stream, .ended one.response) ∈ parts)

/-- The first of the events that are left leave. -/
theorem LeavesWhole.next {one : Answer} {message : Except Refusal Request}
    {parts : List (Nat × Part)} {uploads now later : List UploadEvent}
    (h : LeavesWhole c one message parts uploads (now ++ later)) :
    ∃ events, now = events.map .stream ∧
      MayLeave (streamIn uploads) ⟨c, one.stream⟩ one.response events ∧
      inEvent c one.stream message ∈ wholeOf (streamIn uploads) ∧
      Allowed (wholeOf (streamIn uploads)) (.resp ⟨c, one.stream⟩ one.response) ∧
      (.whole (.resp ⟨c, one.stream⟩ one.response) ∈ events →
        one.ended = true ∧ (one.stream, .ended one.response) ∈ parts ∧ later = []) ∧
      (.whole (.resp ⟨c, one.stream⟩ one.response) ∉ events →
        LeavesWhole c one message parts (uploads ++ now) later) := by
  obtain ⟨events, same, leave, arrived, allowed, last⟩ := h
  obtain ⟨first, second, rfl, rfl, rfl⟩ := List.append_eq_map_iff.1 same
  obtain ⟨leaveNow, leaveLater, complete⟩ := mayLeave_append.1 leave
  refine ⟨first, rfl, leaveNow, arrived, allowed, fun mem => ?_, fun notMem => ?_⟩
  · obtain ⟨isEnd, isPart⟩ := last (List.mem_append_left _ mem)
    exact ⟨isEnd, isPart, by rw [complete mem]; rfl⟩
  · have same : streamIn (uploads ++ first.map .stream) = streamIn uploads ++ first := by
      rw [streamIn_append, streamIn_stream]
    have sameWhole : wholeOf (streamIn uploads ++ first) = wholeOf (streamIn uploads) := by
      rw [wholeOf_append, leaveNow.wholeOf, ite_eq_right notMem, List.append_nil]
    unfold LeavesWhole
    rw [same, sameWhole]
    exact ⟨second, rfl, leaveLater, arrived, allowed, fun mem => last (List.mem_append_right _ mem)⟩

theorem LeavesEarly.next {one : Answer} {seen : Request} {parts : List (Nat × Part)}
    {uploads now later : List UploadEvent}
    (h : LeavesEarly c one seen parts uploads (now ++ later)) :
    ∃ lefts, now = lefts.map (.early ⟨c, one.stream⟩) ∧ MayLeaveEarly one.response lefts ∧
      ¬ Arrived (wholeOf (streamIn uploads)) ⟨c, one.stream⟩ ∧
      (∃ r, arrivedIn uploads ⟨c, one.stream⟩ = some r ∧ seen.Begins r) ∧
      ((∃ left ∈ lefts, left.ended = true) →
        (one.stream, .ended one.response) ∈ parts ∧ later = []) ∧
      LeavesEarly c one seen parts (uploads ++ now) later := by
  obtain ⟨lefts, same, leave, notArrived, arrived, last⟩ := h
  obtain ⟨first, second, rfl, rfl, rfl⟩ := List.append_eq_map_iff.1 same
  obtain ⟨leaveNow, leaveLater, complete⟩ := mayLeaveEarly_append leave
  have quiet : streamIn (first.map (UploadEvent.early ⟨c, one.stream⟩)) = [] := by
    unfold streamIn
    rw [List.filterMap_eq_nil_iff]
    intro e mem
    obtain ⟨left, -, rfl⟩ := List.mem_map.1 mem
    rfl
  have quiet' : arrivedIn (first.map (UploadEvent.early ⟨c, one.stream⟩)) ⟨c, one.stream⟩ = none := by
    unfold arrivedIn
    rw [List.findSome?_eq_none_iff]
    intro e mem
    obtain ⟨left, -, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 mem)
    rfl
  refine ⟨first, rfl, leaveNow, notArrived, arrived, fun ⟨left, mem, isEnd⟩ =>
    ⟨last ⟨left, List.mem_append_left _ mem, isEnd⟩, by rw [complete left mem isEnd]; rfl⟩,
    second, rfl, leaveLater, ?_, ?_, fun ⟨left, mem, isEnd⟩ =>
      last ⟨left, List.mem_append_right _ mem, isEnd⟩⟩
  · rw [streamIn_append, quiet, List.append_nil]; exact notArrived
  · rw [arrivedIn_append, quiet', Option.none_or]; exact arrived

/-! ## At the start -/

/-- A request whose answer is early, or would be, is not in the history of the complete requests. -/
theorem Uploading.Knows.not_arrived {uploading : Uploading Table} {uploads : List UploadEvent}
    (knows : uploading.Knows limits c uploads) {stream : Nat} (early : uploading.AnswersEarly stream) :
    ¬ Arrived (wholeOf (streamIn uploads)) ⟨c, stream⟩ := by
  obtain ⟨full, tracks, hides⟩ := knows.tracks.hides
  by_cases isEarly : uploading.early stream = none
  · intro arrived
    obtain ⟨request, isRequest, isArrived⟩ :=
      tracks.arrived stream ((hides.arrived stream fun h => h isEarly).2 arrived)
    have arriving := early.resolve_right fun h => h isEarly
    unfold ClientSide.isArriving at arriving
    rw [isRequest] at arriving
    cases request with
    | started => exact isArrived
    | _ => cases arriving
  · exact (hides.absent stream isEarly).1

theorem Uploading.Knows.not_responded {uploading : Uploading Table} {uploads : List UploadEvent}
    (knows : uploading.Knows limits c uploads) {stream : Nat} (notEarly : uploading.early stream = none)
    (notEnded : uploading.reading.state.server.responses stream ≠ .ended) :
    ¬ Responded (wholeOf (streamIn uploads)) ⟨c, stream⟩ := by
  obtain ⟨full, tracks, hides⟩ := knows.tracks.hides
  rw [← hides.responded stream fun h => h notEarly, tracks.responded]
  exact notEnded

/-- The server answers a message that is in the history. -/
theorem Uploading.Knows.leavesWhole {uploading : Uploading Table} {uploads : List UploadEvent}
    (knows : uploading.Knows limits c uploads) {one : Answer} {message : Except Refusal Request}
    (arrived : inEvent c one.stream message ∈ wholeOf (streamIn uploads))
    {parts : List (Nat × Part)} (all : ∀ part ∈ parts, part.1 = one.stream)
    (notEnded : uploading.reading.state.server.responses one.stream ≠ .ended)
    (leave : MayLeaveAfter c one.stream (uploading.reading.state.server.responses one.stream)
      one.response parts)
    (last : (one.stream, .ended one.response) ∈ parts → one.ended = true) :
    LeavesWhole c one message parts uploads
      (partEvents c uploading.reading.state.client uploading.early parts).2 := by
  have isArrived : Arrived (wholeOf (streamIn uploads)) ⟨c, one.stream⟩ := by
    cases message with
    | ok r => exact .inl ⟨r, arrived⟩
    | error why => exact .inr ⟨why, arrived⟩
  have notEarly : ¬ uploading.AnswersEarly one.stream := fun early => knows.not_arrived early isArrived
  obtain ⟨events, may⟩ := (knows.leaves all notEnded leave).1 notEarly
  refine ⟨_, events, may, arrived, ⟨isArrived, knows.not_responded
    (Classical.byContradiction fun h => notEarly (.inr h)) notEnded⟩, fun mem => ?_⟩
  obtain ⟨⟨its, part⟩, isPart, same⟩ := List.mem_map.1 mem
  cases part with
  | ended v =>
    have same : StreamEvent.whole (.resp ⟨c, its⟩ v) =
      .whole (.resp ⟨c, one.stream⟩ one.response) := same
    cases same
    exact ⟨last isPart, isPart⟩
  | head => cases same
  | data => cases same

/-- The server answers a request that is not in the history of the complete requests. -/
theorem Uploading.Knows.leavesEarly {uploading : Uploading Table} {uploads : List UploadEvent}
    (knows : uploading.Knows limits c uploads) {one : Answer}
    (early : uploading.AnswersEarly one.stream) {seen r : Request}
    (arrived : arrivedIn uploads ⟨c, one.stream⟩ = some r) (begins : seen.Begins r)
    {parts : List (Nat × Part)} (all : ∀ part ∈ parts, part.1 = one.stream)
    (notEnded : uploading.reading.state.server.responses one.stream ≠ .ended)
    (leave : MayLeaveAfter c one.stream (uploading.reading.state.server.responses one.stream)
      one.response parts) :
    LeavesEarly c one seen parts uploads
      (partEvents c uploading.reading.state.client uploading.early parts).2 := by
  obtain ⟨lefts, events, may, last⟩ := (knows.leaves all notEnded leave).2 early
  exact ⟨lefts, events, may, knows.not_arrived early, ⟨r, arrived, begins⟩, last.1⟩

/-- The parts that may leave next of the response on `stream` are all of that stream. -/
theorem parts_of_mayLeave {stream : Nat} {response : Response} (parts : List (Nat × Part)) :
    ∀ {events : List StreamEvent},
      MayLeave events ⟨c, stream⟩ response (parts.map (partEvent c)) →
      ∀ part ∈ parts, part.1 = stream := by
  induction parts with
  | nil => exact fun _ _ mem => by cases mem
  | cons part parts ih =>
    intro events leave other mem
    obtain ⟨its, part⟩ := part
    have here : its = stream ∧ ∀ one ∈ parts, one.1 = stream := by
      cases part with
      | head status fields =>
        obtain ⟨next, more⟩ := leave
        refine ⟨?_, ih more⟩
        generalize isPart : partEvent c (its, .head status fields) = event at next
        cases next with
        | head => cases isPart; rfl
        | data => cases isPart
      | data content =>
        obtain ⟨next, more⟩ := leave
        refine ⟨?_, ih more⟩
        generalize isPart : partEvent c (its, .data content) = event at next
        cases next with
        | head => cases isPart
        | data => cases isPart; rfl
      | ended v =>
        obtain ⟨same, -, none⟩ := leave
        cases same
        rw [List.map_eq_nil_iff.1 none]
        exact ⟨rfl, nofun⟩
    rcases List.mem_cons.1 mem with rfl | mem
    · exact here.1
    · exact here.2 other mem

theorem Uploading.Knows.parts_of {uploading : Uploading Table} {uploads : List UploadEvent}
    (knows : uploading.Knows limits c uploads) {stream : Nat} {response : Response}
    {parts : List (Nat × Part)}
    (leave : MayLeaveAfter c stream (uploading.reading.state.server.responses stream) response parts) :
    ∀ part ∈ parts, part.1 = stream := by
  by_cases isEarly : uploading.early stream = none
  · exact parts_of_mayLeave parts (leave _ (knows.parts stream isEarly))
  · exact parts_of_mayLeave parts (leave _ ((knows.early stream isEarly).shows _))

end Wandler.H2
