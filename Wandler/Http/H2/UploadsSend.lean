/-
What a write of a server does to the history with arriving requests.

`Uploading.sendRaw` says it for one frame. A write is many frames, and the server knows its effect
from `Sends`, one piece after the other (`MaySendAll`).

* `Uploading.send_all`: what the server may send, if the requests that are arriving are taken for
  complete, it may send to the history. The parts that it shows become the events that `partEvents`
  says.
-/
module

public import Wandler.Http.H2.StreamFacts
public import Wandler.Http.H2.UploadsTracks

@[expose] public section

namespace Wandler.H2

variable {Table : Type} {limits : Limits} {hpack : Compression}

/-- The reading, with the requests that are arriving taken for complete: the server may send what
`Sends` allows by it. -/
noncomputable def Uploading.answerable (limits : Limits) (uploading : Uploading Table) :
    Reading Table :=
  { uploading.reading with
    state := { uploading.reading.state with
      client := uploading.reading.state.client.completed limits } }

theorem Uploading.Begun.not_arriving {uploading : Uploading Table} (begun : uploading.Begun)
    {stream : Nat} (some : uploading.reading.state.server.responses stream ≠ .none) :
    uploading.reading.state.client.isArriving stream = false := by
  obtain ⟨request, isRequest, arrived⟩ := begun stream some
  unfold ClientSide.isArriving
  rw [isRequest]
  cases request with
  | started => exact absurd arrived id
  | _ => rfl

/-! ## Requests that the server answers -/

/-- The requests that are over are over, and the others could be. -/
theorem ClientSide.completed_answering (client : ClientSide Table) (streams : List Nat) :
    (client.answering limits streams).completed limits = client.completed limits := by
  have each : ∀ stream, ((client.answering limits streams).completed limits).requests stream =
      (client.completed limits).requests stream := by
    intro stream
    unfold ClientSide.answering
    by_cases mem : stream ∈ streams
    · unfold ClientSide.completed
      dsimp only
      rw [ite_eq_left mem]
      cases client.requests stream with
      | none => rfl
      | some request =>
        cases request with
        | started fields content =>
          dsimp only
          cases isBeginning : beginning limits fields content with
          | none => dsimp only; rw [isBeginning]
          | some r => rfl
        | _ => rfl
    · unfold ClientSide.completed
      dsimp only
      rw [ite_eq_right mem]
  have same : ((client.answering limits streams).completed limits) =
      { client.completed limits with
        requests := ((client.answering limits streams).completed limits).requests } := rfl
  rw [same, funext each]

theorem ClientSide.answering_answering (client : ClientSide Table) (first second : List Nat) :
    (client.answering limits first).answering limits second =
      client.answering limits (first ++ second) := by
  have each : ∀ stream, ((client.answering limits first).answering limits second).requests stream =
      (client.answering limits (first ++ second)).requests stream := by
    intro stream
    have whole : ((client.answering limits first).answering limits second).requests stream =
        if stream ∈ second then ((client.answering limits first).completed limits).requests stream
        else (client.answering limits first).requests stream := rfl
    rw [whole, ClientSide.completed_answering]
    unfold ClientSide.answering
    dsimp only
    by_cases mem : stream ∈ second
    · rw [ite_eq_left mem, ite_eq_left (List.mem_append_right _ mem)]
    · rw [ite_eq_right mem]
      by_cases mem' : stream ∈ first
      · rw [ite_eq_left mem', ite_eq_left (List.mem_append_left _ mem')]
      · rw [ite_eq_right mem', ite_eq_right fun h => (List.mem_append.1 h).elim mem' mem]
  have same : (client.answering limits first).answering limits second =
      { client.answering limits (first ++ second) with
        requests := ((client.answering limits first).answering limits second).requests } := rfl
  rw [same, funext each]

theorem ClientSide.isArriving_answering (client : ClientSide Table) (streams : List Nat)
    (stream : Nat) (arriving : (client.answering limits streams).isArriving stream = true) :
    client.isArriving stream = true := by
  unfold ClientSide.isArriving ClientSide.answering ClientSide.completed at arriving
  dsimp only at arriving
  unfold ClientSide.isArriving
  cases isRequest : client.requests stream with
  | none => rw [isRequest] at arriving; simp at arriving
  | some request =>
    cases request with
    | started => rfl
    | _ => rw [isRequest] at arriving; simp at arriving

/-! ## The events of several frames -/

/-- A request that is over does not change the events of its parts, if its answer is early. -/
theorem partEvents_over (connection : Conn) {client after : ClientSide Table}
    (less : ∀ stream, after.isArriving stream = true → client.isArriving stream = true)
    (parts : List (Nat × Part)) :
    ∀ early : Nat → Option Seen,
      (∀ stream, client.isArriving stream = true → after.isArriving stream = false →
        (early stream).isSome = true) →
      partEvents connection client early parts = partEvents connection after early parts := by
  induction parts with
  | nil => exact fun _ _ => rfl
  | cons part parts ih =>
    intro early over
    obtain ⟨stream, part⟩ := part
    have same : (client.isArriving stream || (early stream).isSome) =
        (after.isArriving stream || (early stream).isSome) := by
      cases now : after.isArriving stream with
      | true => rw [less stream now]
      | false =>
        cases was : client.isArriving stream with
        | false => rfl
        | true => rw [over stream was now]; rfl
    unfold partEvents
    rw [same]
    dsimp only
    split
    · rw [ih _ fun other was now => ?_]
      by_cases is : other = stream
      · rw [ite_eq_left is]
        have isEarly := over other was now
        rw [is] at isEarly
        cases isLeft : early stream with
        | none => rw [isLeft] at isEarly; cases isEarly
        | some left => cases part <;> rfl
      · rw [ite_eq_right is]
        exact over other was now
    · rw [ih early over]

theorem partEvents_early (connection : Conn) {client : ClientSide Table} {early : Nat → Option Seen}
    {stream : Nat} (part : Part) (parts : List (Nat × Part))
    (goes : (client.isArriving stream || (early stream).isSome) = true) :
    partEvents connection client early ((stream, part) :: parts) =
      ((partEvents connection client (fun other =>
          if other = stream then seenWith (early stream) part else early other) parts).1,
        (seenWith (early stream) part).toList.map (.early ⟨connection, stream⟩) ++
          (partEvents connection client (fun other =>
            if other = stream then seenWith (early stream) part else early other) parts).2) := by
  conv => lhs; unfold partEvents
  rw [ite_eq_left goes]

theorem partEvents_whole (connection : Conn) {client : ClientSide Table} {early : Nat → Option Seen}
    {stream : Nat} (part : Part) (parts : List (Nat × Part))
    (stays : ¬ (client.isArriving stream || (early stream).isSome) = true) :
    partEvents connection client early ((stream, part) :: parts) =
      ((partEvents connection client early parts).1,
        .stream (partEvent connection (stream, part)) ::
          (partEvents connection client early parts).2) := by
  conv => lhs; unfold partEvents
  rw [ite_eq_right stays]

/-- The events of parts that leave one after the other. When the later parts leave, the requests of
the streams of the first are over. -/
theorem partEvents_append (connection : Conn) {client after : ClientSide Table}
    (less : ∀ stream, after.isArriving stream = true → client.isArriving stream = true)
    (first second : List (Nat × Part)) :
    ∀ early : Nat → Option Seen,
      (∀ stream, client.isArriving stream = true → after.isArriving stream = false →
        ((partEvents connection client early first).1 stream).isSome = true) →
      partEvents connection client early (first ++ second) =
        ((partEvents connection after (partEvents connection client early first).1 second).1,
          (partEvents connection client early first).2 ++
            (partEvents connection after (partEvents connection client early first).1 second).2) := by
  induction first with
  | nil => exact fun early over => partEvents_over connection less second early over
  | cons part first ih =>
    intro early over
    obtain ⟨stream, part⟩ := part
    rw [List.cons_append]
    by_cases goes : (client.isArriving stream || (early stream).isSome) = true
    · rw [partEvents_early _ _ _ goes] at over ⊢
      rw [partEvents_early _ _ _ goes, ih _ over, List.append_assoc]
    · rw [partEvents_whole _ _ _ goes] at over ⊢
      rw [partEvents_whole _ _ _ goes, ih _ over, List.cons_append]

/-! ## The parts that frames show -/

/-- The parts that frames of the server show to the client, one after the other. -/
noncomputable def framesShow (hpack : Compression) (reading : Reading hpack.Table) :
    List (RawFrame × Bytes) → List (Nat × Part)
  | [] => []
  | (raw, octets) :: frames =>
    (sendRaw hpack reading raw octets).2 ++
      framesShow hpack (sendRaw hpack reading raw octets).1 frames

theorem partEvent_injective (connection : Conn) {first second : Nat × Part}
    (same : partEvent connection first = partEvent connection second) : first = second := by
  obtain ⟨stream, part⟩ := first
  obtain ⟨stream', part'⟩ := second
  cases part <;> cases part' <;> simp_all [partEvent]

theorem sendRaw_client (reading : Reading hpack.Table) (raw : RawFrame) (octets : Bytes) :
    (sendRaw hpack reading raw octets).1.state.client = reading.state.client := by
  unfold sendRaw
  repeat' split
  all_goals rfl

theorem sendRaw_clean {reading : Reading hpack.Table} {raw : RawFrame} {octets : Bytes}
    {connection : Conn} (frames : List (RawFrame × Bytes))
    (clean : (sendFrames hpack connection (sendRaw hpack reading raw octets).1 frames).1.junk =
      false) : (sendRaw hpack reading raw octets).1.junk = false := by
  cases junk : (sendRaw hpack reading raw octets).1.junk with
  | false => rfl
  | true => rw [sendFrames_junk junk, junk] at clean; cases clean

theorem framesParts_eq_show (connection : Conn) (frames : List (RawFrame × Bytes)) :
    ∀ {reading : Reading hpack.Table}, reading.junk = false →
      (sendFrames hpack connection reading frames).1.junk = false →
      framesParts hpack connection reading frames =
        (framesShow hpack reading frames).map (partEvent connection) := by
  induction frames with
  | nil => exact fun _ _ => rfl
  | cons frame frames ih =>
    intro reading junk clean
    obtain ⟨raw, octets⟩ := frame
    unfold sendFrames at clean
    rw [ite_eq_right (by simp [junk])] at clean
    have now := sendRaw_clean frames clean
    unfold framesParts framesShow
    rw [ite_eq_right (by simp [junk])]
    dsimp only
    rw [ih now clean, List.map_append]
    unfold sentParts
    rw [now]
    simp

/-! ## What the server sends -/

/-- A piece that the server may send, if the requests that are arriving are taken for complete. After
it, the server has still begun to answer only requests that are over. And if it answers a request
that was arriving, its answer is early. -/
theorem Uploading.Begun.sends {uploading : Uploading hpack.Table} (begun : uploading.Begun)
    {piece : Piece} {server : ServerSide hpack.Table} {parts : List (Nat × Part)}
    (sends : Sends hpack (uploading.answerable limits).state piece server parts)
    (connection : Conn) :
    (∀ stream, server.responses stream ≠ .none →
      ∃ request, (uploading.reading.state.client.answering limits (parts.map (·.1))).requests
        stream = some request ∧ request.Arrived) ∧
      ∀ stream, uploading.reading.state.client.isArriving stream = true →
        (uploading.reading.state.client.answering limits (parts.map (·.1))).isArriving stream =
          false →
        ((partEvents connection uploading.reading.state.client uploading.early parts).1
          stream).isSome = true := by
  refine ⟨fun stream some => ?_, fun stream arriving over => ?_⟩
  · rcases (begun.answered sends).begins stream some with before | ⟨method, answers⟩
    · obtain ⟨request, isRequest, arrived⟩ := begun stream before
      refine ⟨request, ?_, arrived⟩
      unfold ClientSide.answering
      dsimp only
      split
      · exact ClientSide.completed_arrived isRequest arrived
      · exact isRequest
    · obtain ⟨request, isRequest, arrived, -⟩ := answers.arrived
      exact ⟨request, isRequest, arrived⟩
  · by_cases mem : stream ∈ parts.map (·.1)
    · obtain ⟨part, isPart, rfl⟩ := List.mem_map.1 mem
      obtain ⟨its, method, -, -, all, start⟩ := sends.parts_of (List.ne_nil_of_mem isPart)
      have isIts := all part isPart
      rw [isIts] at arriving ⊢
      obtain ⟨-, -, stays⟩ := partEvents_hidden connection uploading.reading.state.client parts
        uploading.early all (.inl arriving) (start.imp (fun some => by
          rw [begun.not_arriving some] at arriving; cases arriving) id)
      exact Option.isSome_iff_ne_none.2 stays
    · unfold ClientSide.isArriving ClientSide.answering at over
      dsimp only at over
      rw [ite_eq_right mem] at over
      unfold ClientSide.isArriving at arriving
      rw [over] at arriving
      cases arriving

/-- A frame that the server may send, if the requests that are arriving are taken for complete. -/
theorem Uploading.Begun.sendRaw {uploading : Uploading hpack.Table} (begun : uploading.Begun)
    {raw : RawFrame} {octets : Bytes}
    (clean : (H2.sendRaw hpack (uploading.answerable limits) raw octets).1.junk = false)
    (connection : Conn) :
    (uploading.sendRaw limits hpack connection raw octets).1.Begun ∧
      ∀ stream, uploading.reading.state.client.isArriving stream = true →
        ((uploading.reading.state.client.answering limits
          ((H2.sendRaw hpack (uploading.answerable limits) raw octets).2.map (·.1))).isArriving
            stream) = false →
        ((partEvents connection uploading.reading.state.client uploading.early
          (H2.sendRaw hpack (uploading.answerable limits) raw octets).2).1 stream).isSome = true := by
  have shape : ((H2.sendRaw hpack (uploading.answerable limits) raw octets).2 = [] ∧
        (H2.sendRaw hpack (uploading.answerable limits) raw octets).1.state.server =
          uploading.reading.state.server) ∨
      ∃ piece, Sends hpack (uploading.answerable limits).state piece
        (H2.sendRaw hpack (uploading.answerable limits) raw octets).1.state.server
        (H2.sendRaw hpack (uploading.answerable limits) raw octets).2 := by
    generalize result : H2.sendRaw hpack (uploading.answerable limits) raw octets = step at clean ⊢
    unfold H2.sendRaw at result
    split at result
    · subst result; cases clean
    · split at result
      · split at result
        · subst result; cases clean
        · subst result; exact .inl ⟨rfl, rfl⟩
        · split at result
          · subst result; cases clean
          · next isSend => subst result; exact .inr ⟨_, sends_of_send isSend⟩
      · subst result; cases clean
  rcases shape with ⟨none, same⟩ | ⟨piece, sends⟩
  · refine ⟨fun stream some => ?_, fun stream arriving over => ?_⟩
    · unfold Uploading.sendRaw at some ⊢
      dsimp only at some ⊢
      change (H2.sendRaw hpack (uploading.answerable limits) raw octets).1.state.server.responses
        stream ≠ .none at some
      rw [same] at some
      obtain ⟨request, isRequest, arrived⟩ := begun stream some
      refine ⟨request, ?_, arrived⟩
      split
      · exact ClientSide.completed_arrived isRequest arrived
      · exact isRequest
    · rw [none] at over
      change uploading.reading.state.client.isArriving stream = false at over
      rw [arriving] at over; cases over
  · exact begun.sends sends connection

/-- After the server has sent frames that show `parts`, and that take its reading to `next`, if the
requests that are arriving are taken for complete. -/
noncomputable def Uploading.shown (limits : Limits) (connection : Conn)
    (uploading : Uploading Table) (next : Reading Table) (parts : List (Nat × Part)) :
    Uploading Table × List UploadEvent :=
  let client := uploading.reading.state.client.answering limits (parts.map (·.1))
  let (early, events) := partEvents connection uploading.reading.state.client uploading.early parts
  ({ reading := { next with state := { next.state with client } }, early }, events)

/-- What frames of the server do, if the server may send them when the requests that are arriving are
taken for complete. -/
theorem Uploading.sendFrames_all (connection : Conn) (frames : List (RawFrame × Bytes)) :
    ∀ {uploading : Uploading hpack.Table}, uploading.Begun → uploading.reading.junk = false →
      (H2.sendFrames hpack connection (uploading.answerable limits) frames).1.junk = false →
      uploading.sendFrames limits hpack connection frames =
        uploading.shown limits connection
          (H2.sendFrames hpack connection (uploading.answerable limits) frames).1
          (framesShow hpack (uploading.answerable limits) frames) := by
  induction frames with
  | nil => exact fun _ _ _ => rfl
  | cons frame frames ih =>
    intro uploading begun junk clean
    obtain ⟨raw, octets⟩ := frame
    unfold H2.sendFrames at clean
    have isClean : (uploading.answerable limits).junk = false := junk
    rw [ite_eq_right (by simp [isClean])] at clean
    have now := sendRaw_clean frames clean
    obtain ⟨next, over⟩ := begun.sendRaw now connection
    have isNext : uploading.sendRaw limits hpack connection raw octets =
        uploading.shown limits connection
          (H2.sendRaw hpack (uploading.answerable limits) raw octets).1
          (H2.sendRaw hpack (uploading.answerable limits) raw octets).2 := by
      unfold Uploading.sendRaw
      dsimp only
      change (_, _ ++ if (H2.sendRaw hpack (uploading.answerable limits) raw octets).1.junk = true
        then _ else _) = _
      rw [now]
      simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
      rfl
    have sameView : Uploading.answerable limits
        (uploading.sendRaw limits hpack connection raw octets).1 =
        (H2.sendRaw hpack (uploading.answerable limits) raw octets).1 := by
      rw [isNext]
      unfold Uploading.shown Uploading.answerable
      dsimp only
      rw [ClientSide.completed_answering]
      have client := sendRaw_client (uploading.answerable limits) raw octets
      change _ = uploading.reading.state.client.completed limits at client
      have put : ∀ (reading : Reading hpack.Table) (client : ClientSide hpack.Table),
          reading.state.client = client →
          ({ reading with state := { reading.state with client } } : Reading hpack.Table) =
            reading := fun reading client same => by rw [← same]
      exact put _ _ client
    unfold Uploading.sendFrames H2.sendFrames framesShow
    rw [ite_eq_right (by simp [junk]), ite_eq_right (by simp [isClean])]
    dsimp only
    rw [ih next (by rw [isNext]; exact now) (by rw [sameView]; exact clean), sameView, isNext]
    unfold Uploading.shown
    dsimp only
    rw [List.map_append, ← ClientSide.answering_answering,
      partEvents_append connection (ClientSide.isArriving_answering _ _) _ _ _ over]

/-- What the server may send, if the requests that are arriving are taken for complete, it may send to
the history. The parts that it shows become the events that `partEvents` says. -/
theorem Uploading.send_all (unique : hpack.Unique) {connection : Conn}
    {uploading : Uploading hpack.Table} (begun : uploading.Begun)
    (whole : uploading.reading.sent = []) (between : uploading.reading.sending = none)
    (clean : uploading.reading.junk = false) (sound : uploading.reading.state.Sound) {out : Bytes}
    {server : ServerSide hpack.Table} {parts : List (Nat × Part)}
    (maySend : MaySendAll hpack (uploading.answerable limits).state out server parts) (c : Conn) :
    uploading.step limits hpack connection (.send c out) =
      uploading.shown limits connection (uploading.reading.withServer server) parts := by
  have isSound : (uploading.answerable limits).state.Sound := sound
  obtain ⟨sent, -, -⟩ := maySend.send unique (connection := connection)
    (now := uploading.answerable limits) whole between clean isSound (.refl _) rfl
  have shows := maySend.sendParts unique (connection := connection)
    (now := uploading.answerable limits) whole between clean isSound (.refl _) rfl
  have isClean : (uploading.answerable limits).junk = false := clean
  have isWhole : (uploading.answerable limits).sent = [] := whole
  rw [Reading.sendParts_eq isClean, isWhole, List.nil_append] at shows
  unfold Reading.send at sent
  rw [ite_eq_right (by simp [isClean]), isWhole, List.nil_append] at sent
  dsimp only at sent
  have shape : uploading.step limits hpack connection (.send c out) =
      ({ uploading with reading := { uploading.reading with sent := (rawFrames out).2 } } :
        Uploading hpack.Table).sendFrames limits hpack connection (rawFrames out).1 := by
    unfold Uploading.step
    dsimp only
    rw [ite_eq_right (by simp [clean]), whole, List.nil_append]
  have sentView : ({ uploading with reading := { uploading.reading with
      sent := (rawFrames out).2 } } : Uploading hpack.Table).answerable limits =
      { uploading.answerable limits with sent := (rawFrames out).2 } := rfl
  have final : (H2.sendFrames hpack connection
      { uploading.answerable limits with sent := (rawFrames out).2 } (rawFrames out).1).1.junk =
      false := by rw [sent]; exact clean
  rw [shape, Uploading.sendFrames_all connection (rawFrames out).1 (uploading :=
    { uploading with reading := { uploading.reading with sent := (rawFrames out).2 } }) begun clean
    (by rw [sentView]; exact final), sentView, sent]
  have isParts : framesShow hpack { uploading.answerable limits with sent := (rawFrames out).2 }
      (rawFrames out).1 = parts := by
    have same := framesParts_eq_show (hpack := hpack) connection (rawFrames out).1
      (reading := { uploading.answerable limits with sent := (rawFrames out).2 }) isClean final
    rw [framesParts_sent, shows] at same
    exact ((List.map_inj_right fun _ _ => partEvent_injective connection).1 same).symm
  rw [isParts]
  rfl

/-! ## By the view of the server -/

/-- What the server may send, it may send whatever has arrived since. -/
theorem MaySendAll.of_grows {state : State hpack.Table} {out : Bytes}
    {server : ServerSide hpack.Table} {parts : List (Nat × Part)}
    (maySend : MaySendAll hpack state out server parts) {client : ClientSide hpack.Table} :
    state.Sound → state.client.Grows client →
      MaySendAll hpack { state with client } out server parts := by
  induction maySend with
  | @nothing state => exact fun _ _ => .nothing (state := { state with client })
  | @piece state piece octets more server last parts others encodes sends rest ih =>
    intro sound grows
    have peer : State.peer { state with client } = state.peer := State.peer_grows sound grows
    exact .piece (peer ▸ encodes) (sends.of_grows sound grows) (ih (sends.sound sound) grows)

/-- If a piece begins a response, it shows a part of it. -/
theorem Sends.begins_part {state : State hpack.Table} {piece : Piece}
    {server : ServerSide hpack.Table} {parts : List (Nat × Part)}
    (sends : Sends hpack state piece server parts) (stream : Nat)
    (some : server.responses stream ≠ .none) :
    state.server.responses stream ≠ .none ∨ stream ∈ parts.map (·.1) := by
  have set : ∀ {other : Nat} {after : ResponseState},
      (if stream = other then after else state.server.responses stream) ≠ .none →
      state.server.responses stream ≠ .none ∨ stream = other := fun {other after} h => by
    by_cases is : stream = other
    · exact .inr is
    · rw [ite_eq_right is] at h; exact .inl h
  cases sends with
  | responseHead => exact (set some).imp id fun is => by simp [is]
  | responseWithoutContent => exact (set some).imp id fun is => by simp [is]
  | content _ _ isStarted =>
    exact .inl ((set some).elim id fun is => by rw [is, isStarted]; exact nofun)
  | lastContent => exact (set some).imp id fun is => by simp [is]
  | _ => exact .inl some

/-- What the server may send by its view, it may send if the requests that are arriving are taken for
complete. -/
theorem MaySendAll.handed {handed : Nat → Option Bytes} {now seen : ClientSide hpack.Table}
    (h : now.Handed limits handed seen) {state : State hpack.Table} {out : Bytes}
    {server : ServerSide hpack.Table} {parts : List (Nat × Part)}
    (maySend : MaySendAll hpack state out server parts) :
    state.client = seen →
      (∀ stream method, handed stream = some method →
        state.server.responses stream ≠ .none ∨ stream ∈ parts.map (·.1) →
        ∀ request, now.requests stream = some request → request.Answerable) →
      MaySendAll hpack { state with client := now.completed limits } out server parts := by
  induction maySend with
  | @nothing state =>
    exact fun _ _ => .nothing (state := { state with client := now.completed limits })
  | @piece state piece octets more server last parts others encodes sends rest ih =>
    intro isSeen able
    subst isSeen
    have isCompleted : now.completed limits =
        { state.client with
          requests := (now.completed limits).requests, early := (now.completed limits).early } := by
      rw [h.same]; rfl
    have peer : State.peer { state with client := now.completed limits } = state.peer := by
      rw [isCompleted]; rfl
    refine .piece (peer ▸ encodes) ?_ (ih rfl fun stream method isHanded shows => ?_)
    · rw [isCompleted]
      refine sends.with_requests (fun stream method responds shows answers => ?_)
        fun stream isEnded blameless => by
          dsimp only
          rw [← isCompleted]
          exact h.blameless blameless fun its isIts => able stream its isIts
            (.inl (by rw [isEnded]; exact nofun))
      dsimp only
      rw [← isCompleted]
      refine h.answers answers fun its isIts => able stream its isIts ?_
      refine shows.symm.imp id fun one => ?_
      obtain ⟨its, _, isIts, _, all, -⟩ := sends.parts_of one
      cases isIts.symm.trans responds
      obtain ⟨part, tail, rfl⟩ := List.exists_cons_of_ne_nil one
      rw [List.map_append]
      exact List.mem_append_left _ (List.mem_map.2
        ⟨part, List.mem_cons_self, all part List.mem_cons_self⟩)
    · refine able stream method isHanded ?_
      rw [List.map_append]
      rcases shows with begun | later
      · exact (sends.begins_part stream begun).imp id (List.mem_append_left _)
      · exact .inr (List.mem_append_right _ later)

end Wandler.H2
