/-
Facts about the parts of responses on a connection of HTTP/2 (`Wandler/Http/H2/Stream.lean`).

* `wholeOf_sendParts`: without the parts, the events are those of `Reading.send`.
* `Behind.sendParts`: what the server may send by what it has read adds the parts that `Sends`
  says, in order.
* `TracksParts`: the state of the connection knows which parts of each response have left.
-/
module

public import Wandler.Http.H2.Behind
public import Wandler.Http.H2.Stream
public import Wandler.Http.Parts

@[expose] public section

namespace Wandler.H2

variable {limits : Limits} {hpack : Compression}

/-! ## Without the parts -/

theorem wholeOf_sentParts (connection : Conn) (junk : Bool) (parts : List (Nat × Part)) :
    wholeOf (sentParts connection junk parts) = sentEvent connection junk parts := by
  unfold sentParts sentEvent
  rw [wholeOf_append]
  congr 1
  · induction parts with
    | nil => rfl
    | cons part parts ih =>
      obtain ⟨stream, part⟩ := part
      cases part <;> simp_all [partEvent, wholeOf, responsesOf]
  · cases junk <;> rfl

theorem wholeOf_framesParts (connection : Conn) (frames : List (RawFrame × Bytes)) :
    ∀ reading : Reading hpack.Table,
      wholeOf (framesParts hpack connection reading frames) =
        (sendFrames hpack connection reading frames).2 := by
  induction frames with
  | nil => exact fun _ => rfl
  | cons frame frames ih =>
    intro reading
    obtain ⟨raw, octets⟩ := frame
    unfold framesParts sendFrames
    split
    · rfl
    · dsimp only
      rw [wholeOf_append, wholeOf_sentParts, ih]

/-- Without the parts, what the server sends adds the events of whole responses. -/
theorem wholeOf_sendParts (connection : Conn) (reading : Reading hpack.Table) (octets : Bytes) :
    wholeOf (reading.sendParts hpack connection octets) =
      (reading.send hpack connection octets).2 := by
  unfold Reading.sendParts Reading.send
  split
  · rfl
  · exact wholeOf_framesParts connection _ _

/-- The parts are about the connection. -/
theorem noParts_sendParts {connection : Conn} {i : ReqId} (ne : i.conn ≠ connection)
    (reading : Reading hpack.Table) (octets : Bytes) :
    headOf (reading.sendParts hpack connection octets) i = none ∧
      shownOf (reading.sendParts hpack connection octets) i = [] := by
  have one : ∀ (junk : Bool) (parts : List (Nat × Part)),
      headOf (sentParts connection junk parts) i = none ∧
        shownOf (sentParts connection junk parts) i = [] := by
    intro junk parts
    have other : ∀ stream : Nat, (⟨connection, stream⟩ : ReqId) ≠ i := fun stream same =>
      ne (by rw [← same])
    unfold sentParts
    rw [headOf_append, shownOf_append]
    have isJunk : headOf (if junk then [.whole (.junk ⟨connection, 0⟩)] else []) i = none ∧
        shownOf (if junk then [.whole (.junk ⟨connection, 0⟩)] else []) i = [] := by
      cases junk <;> exact ⟨rfl, rfl⟩
    rw [isJunk.1, isJunk.2, Option.or_none, List.append_nil]
    induction parts with
    | nil => exact ⟨rfl, rfl⟩
    | cons part parts ih =>
      have first : headOf [partEvent connection part] i = none ∧
          shownOf [partEvent connection part] i = [] := by
        obtain ⟨stream, part⟩ := part
        cases part <;> simp [partEvent, headOf, shownOf, other stream]
      rw [List.map_cons, ← List.singleton_append, headOf_append, shownOf_append, first.1, first.2,
        ih.1, ih.2]
      exact ⟨rfl, rfl⟩
  have all : ∀ (frames : List (RawFrame × Bytes)) (reading : Reading hpack.Table),
      headOf (framesParts hpack connection reading frames) i = none ∧
        shownOf (framesParts hpack connection reading frames) i = [] := by
    intro frames
    induction frames with
    | nil => exact fun _ => ⟨rfl, rfl⟩
    | cons frame frames ih =>
      intro reading
      unfold framesParts
      split
      · exact ⟨rfl, rfl⟩
      · dsimp only
        rw [headOf_append, shownOf_append, (one _ _).1, (one _ _).2, (ih _).1, (ih _).2]
        exact ⟨rfl, rfl⟩
  unfold Reading.sendParts
  split
  · exact ⟨rfl, rfl⟩
  · exact all _ _

/-! ## Octets one after the other -/

theorem framesParts_append {connection : Conn} (reading : Reading hpack.Table)
    (first second : List (RawFrame × Bytes)) :
    framesParts hpack connection reading (first ++ second) =
      framesParts hpack connection reading first ++
        framesParts hpack connection (sendFrames hpack connection reading first).1 second := by
  induction first generalizing reading with
  | nil => rfl
  | cons frame first ih =>
    obtain ⟨raw, octets⟩ := frame
    cases junk : reading.junk with
    | true =>
      rw [sendFrames_junk junk]
      cases second <;> simp [framesParts, junk]
    | false => simp [framesParts, sendFrames, junk, ih, List.append_assoc]

/-- The octets after the last whole frame do not matter to what frames add. -/
theorem framesParts_sent {connection : Conn} (reading : Reading hpack.Table) (sent : Bytes)
    (frames : List (RawFrame × Bytes)) :
    framesParts hpack connection { reading with sent } frames =
      framesParts hpack connection reading frames := by
  induction frames generalizing reading with
  | nil => rfl
  | cons frame frames ih =>
    obtain ⟨raw, octets⟩ := frame
    have one := sendRaw_sent reading sent raw octets
    unfold framesParts
    dsimp only
    split
    · rfl
    · rw [one]
      dsimp only
      rw [ih]

theorem Reading.sendParts_eq {connection : Conn} {reading : Reading hpack.Table}
    (clean : reading.junk = false) (octets : Bytes) :
    reading.sendParts hpack connection octets =
      framesParts hpack connection reading (rawFrames (reading.sent ++ octets)).1 := by
  unfold Reading.sendParts
  rw [ite_eq_right (by simp [clean])]
  exact framesParts_sent reading _ _

/-- No octets add nothing. -/
theorem Reading.sendParts_nothing {connection : Conn} {reading : Reading hpack.Table}
    (whole : reading.sent = []) : reading.sendParts hpack connection [] = [] := by
  unfold Reading.sendParts
  rw [whole]
  split <;> rfl

/-- What the server sends in two parts adds what it adds in one, if it may send the first. -/
theorem Reading.sendParts_two {connection : Conn} {reading : Reading hpack.Table}
    (first second : Bytes) (clean : (reading.send hpack connection first).1.junk = false) :
    reading.sendParts hpack connection (first ++ second) =
      reading.sendParts hpack connection first ++
        (reading.send hpack connection first).1.sendParts hpack connection second := by
  cases junk : reading.junk with
  | true => simp [Reading.send, junk] at clean
  | false =>
    rw [Reading.sendParts_eq clean, Reading.sendParts_eq junk, Reading.sendParts_eq junk,
      Reading.send_eq junk, ← List.append_assoc, rawFrames_append]
    dsimp only
    rw [framesParts_append, framesParts_sent
      (sendFrames hpack connection reading (rawFrames (reading.sent ++ first)).1).1
      (rawFrames (reading.sent ++ first)).2]

/-! ## What the server may send -/

theorem Reading.sendParts_frame (unique : hpack.Unique) {connection : Conn}
    {reading : Reading hpack.Table} {frame : Frame} {sending : Option Unfinished} {piece : Piece}
    {server : ServerSide hpack.Table} {parts : List (Nat × Part)}
    (whole : reading.sent = []) (clean : reading.junk = false)
    (maySend : MaySend reading.state frame) (small : frame.payloadLength < 2 ^ 24)
    (assembled : assemble reading.sending frame = .ok (sending, some piece))
    (sends : Sends hpack reading.state piece server parts) :
    reading.sendParts hpack connection frame.encode = parts.map (partEvent connection) := by
  obtain ⟨raw, isRaw, isFrame⟩ := isFrame_encode maySend.1 small
  rw [Reading.sendParts_eq clean, whole, List.nil_append, rawFrames_of_isRawFrame isRaw]
  simp [framesParts, clean, sendRaw_of_sends unique isFrame maySend assembled sends, sentParts]

theorem Reading.sendParts_part {connection : Conn} {reading : Reading hpack.Table} {frame : Frame}
    {sending : Option Unfinished}
    (whole : reading.sent = []) (clean : reading.junk = false)
    (maySend : MaySend reading.state frame) (small : frame.payloadLength < 2 ^ 24)
    (assembled : assemble reading.sending frame = .ok (sending, none)) :
    reading.sendParts hpack connection frame.encode = [] := by
  obtain ⟨raw, isRaw, isFrame⟩ := isFrame_encode maySend.1 small
  have one : H2.sendRaw hpack reading raw frame.encode = ({ reading with sending }, []) := by
    unfold H2.sendRaw
    simp only [readFrame_of_isFrame isFrame, assembled]
    rw [ite_eq_left ⟨rfl, maySend⟩]
  rw [Reading.sendParts_eq clean, whole, List.nil_append, rawFrames_of_isRawFrame isRaw]
  simp [framesParts, clean, one, sentParts]

section
variable {connection : Conn} {reading : Reading hpack.Table} {stream size : Nat}
  {endStream : Bool} {server : ServerSide hpack.Table} {parts : List (Nat × Part)}

theorem Reading.sendParts_continuations (unique : hpack.Unique)
    (isStream : stream ≠ 0 ∧ stream < 2 ^ 31) (fits : 0 < size ∧ size < 2 ^ 24) :
    ∀ {block fragments : Bytes} {reading : Reading hpack.Table},
      reading.sent = [] → reading.junk = false → size ≤ reading.state.peer.maxFrameSize →
      reading.sending = some ⟨stream, endStream, fragments⟩ →
      Sends hpack reading.state (.block stream endStream (fragments ++ block)) server parts →
      reading.sendParts hpack connection ((continuations stream size block).flatMap Frame.encode) =
        parts.map (partEvent connection) := by
  intro block
  induction n : block.length using Nat.strongRecOn generalizing block with
  | ind n ih =>
  intro fragments reading whole clean allowed sending sends
  unfold continuations
  split
  · next short =>
    have small : block.length ≤ size := by omega
    rw [List.flatMap_singleton]
    exact Reading.sendParts_frame unique (sending := none) whole clean
      ⟨isStream, by rw [payloadLength_continuation]; omega⟩
      (by rw [payloadLength_continuation]; omega)
      (by rw [sending]; simp [assemble]) sends
  · next long =>
    have length : (block.take size).length = size := by rw [List.length_take]; omega
    have maySend : MaySend reading.state (.continuation stream false (block.take size)) :=
      ⟨isStream, by rw [payloadLength_continuation]; omega⟩
    have small : (Frame.continuation stream false (block.take size)).payloadLength < 2 ^ 24 := by
      rw [payloadLength_continuation]; omega
    have assembled : assemble reading.sending (.continuation stream false (block.take size)) =
        .ok (some ⟨stream, endStream, fragments ++ block.take size⟩, none) := by
      rw [sending]; simp only [assemble, ↓reduceIte, Bool.false_eq_true]
    have one := Reading.send_part (hpack := hpack) (connection := connection) whole clean maySend
      small assembled
    rw [List.flatMap_cons, Reading.sendParts_two _ _ (by rw [one]; exact clean), one,
      Reading.sendParts_part whole clean maySend small assembled, List.nil_append]
    exact ih (block.drop size).length (by rw [List.length_drop]; omega) rfl
      whole clean allowed rfl (by rwa [List.append_assoc, List.take_append_drop])

theorem Reading.sendParts_block (unique : hpack.Unique) {block : Bytes}
    (whole : reading.sent = []) (clean : reading.junk = false) (between : reading.sending = none)
    (isStream : stream ≠ 0 ∧ stream < 2 ^ 31) (fits : 0 < size ∧ size < 2 ^ 24)
    (allowed : size ≤ reading.state.peer.maxFrameSize)
    (sends : Sends hpack reading.state (.block stream endStream block) server parts) :
    reading.sendParts hpack connection (encodeBlock stream endStream block size) =
      parts.map (partEvent connection) := by
  unfold encodeBlock blockFrames
  split
  · next short =>
    rw [List.flatMap_singleton]
    exact Reading.sendParts_frame unique whole clean
      ⟨⟨isStream.1, isStream.2, trivial, by simp⟩, by rw [payloadLength_headers]; omega⟩
      (by rw [payloadLength_headers]; omega) (by rw [between]; rfl) sends
  · next long =>
    have length : (block.take size).length = size := by rw [List.length_take]; omega
    have maySend :
        MaySend reading.state (.headers stream endStream false none (block.take size) none) :=
      ⟨⟨isStream.1, isStream.2, trivial, by simp⟩, by rw [payloadLength_headers]; omega⟩
    have small : (Frame.headers stream endStream false none (block.take size) none).payloadLength <
        2 ^ 24 := by rw [payloadLength_headers]; omega
    have assembled : assemble reading.sending
        (.headers stream endStream false none (block.take size) none) =
          .ok (some ⟨stream, endStream, block.take size⟩, none) := by rw [between]; rfl
    have one := Reading.send_part (hpack := hpack) (connection := connection) whole clean maySend
      small assembled
    rw [List.flatMap_cons, Reading.sendParts_two _ _ (by rw [one]; exact clean), one,
      Reading.sendParts_part whole clean maySend small assembled, List.nil_append]
    exact Reading.sendParts_continuations unique isStream fits
      whole clean allowed rfl (by rwa [List.take_append_drop])

end

theorem Encodes.sendParts (unique : hpack.Unique) {connection : Conn} {now : Reading hpack.Table}
    {piece : Piece} {octets : Bytes} {server : ServerSide hpack.Table} {parts : List (Nat × Part)}
    (encodes : Encodes now.state.peer piece octets)
    (whole : now.sent = []) (between : now.sending = none) (clean : now.junk = false)
    (sends : Sends hpack now.state piece server parts) :
    now.sendParts hpack connection octets = parts.map (partEvent connection) := by
  cases encodes with
  | block isStream fits allowed =>
    exact Reading.sendParts_block unique whole clean between isStream fits allowed sends
  | frame alone sendable small allowed =>
    exact Reading.sendParts_frame unique whole clean ⟨sendable, allowed⟩ small
      (by rw [between]; exact alone) sends

theorem MaySendAll.sendParts (unique : hpack.Unique) {connection : Conn} {state : State hpack.Table}
    {octets : Bytes} {server : ServerSide hpack.Table} {parts : List (Nat × Part)}
    (maySend : MaySendAll hpack state octets server parts) :
    ∀ {now : Reading hpack.Table}, now.sent = [] → now.sending = none → now.junk = false →
      state.Sound → state.client.Grows now.state.client → now.state.server = state.server →
      now.sendParts hpack connection octets = parts.map (partEvent connection) := by
  induction maySend with
  | nothing => exact fun whole _ _ _ _ _ => Reading.sendParts_nothing whole
  | @piece state piece octets more server last parts others encodes sends rest ih =>
    intro now whole between clean sound grows same
    have isState : now.state = { state with client := now.state.client } := by
      rw [← same]
    have peer : now.state.peer = state.peer := by
      rw [isState]; exact State.peer_grows sound grows
    have sends' : Sends hpack now.state piece server parts := by
      rw [isState]; exact sends.of_grows sound grows
    have first := Encodes.send unique (connection := connection) (peer ▸ encodes) whole between
      clean sends'
    rw [Reading.sendParts_two _ _ (by rw [first]; exact clean), first,
      Encodes.sendParts unique (peer ▸ encodes) whole between clean sends', List.map_append]
    congr 1
    exact ih (now := now.withServer server) whole between clean (sends.sound sound) grows rfl

/-- What the server may send by what it has read adds the parts that `Sends` says. -/
theorem Behind.sendParts (unique : hpack.Unique) {connection : Conn}
    {now seen : Reading hpack.Table} {octets out : Bytes} {server : ServerSide hpack.Table}
    {parts : List (Nat × Part)}
    (behind : Behind limits hpack now seen octets)
    (maySend : MaySendAll hpack seen.state out server parts) :
    now.sendParts hpack connection out = parts.map (partEvent connection) := by
  have same := Reading.readAll_same (limits := limits) seen octets
  obtain ⟨received, isNow, -⟩ := behind.reads
  have client : now.state = (seen.readAll limits hpack octets).1.state := by rw [isNow]
  exact maySend.sendParts unique behind.now_whole
    (by rw [isNow]; exact same.sending.trans behind.between) behind.now_clean behind.sound
    (by rw [client]; exact seen.readAll_grows octets) (by rw [client]; exact same.server)

/-! ## What the state knows of the parts -/

/-- `response` says which parts of the response to the request `i` have left, by the history
`events`: none if the header section has not left, and the content if it has. -/
def Shows (events : List StreamEvent) (i : ReqId) : (response : ResponseState) → Prop
  | .none => headOf events i = none ∧ shownOf events i = []
  | .started fields content =>
    shownOf events i = content ∧
      ∃ head, headOf events i = some head ∧
        ∀ (method content : Bytes) (response : Response),
          IsResponse method fields content response → response.head = head
  | .ended => True

/-- The state `state` of the connection `connection` knows which parts of each response have left,
by the history `events`. -/
def TracksParts {Table : Type} (connection : Conn) (state : State Table)
    (events : List StreamEvent) : Prop :=
  ∀ stream : Nat, Shows events ⟨connection, stream⟩ (state.server.responses stream)

/-- Two responses with the same header section have the same status and fields, also if they answer
requests with different methods. -/
theorem IsResponse.same_head {method method' : Bytes} {fields : List Field}
    {content content' : Bytes} {response response' : Response}
    (h : IsResponse method fields content response)
    (h' : IsResponse method' fields content' response') : response.head = response'.head := by
  obtain ⟨⟨code, isFields, -, isStatus, -⟩, -⟩ := h
  obtain ⟨⟨code', isFields', -, isStatus', -⟩, -⟩ := h'
  rw [isFields] at isFields'
  cases isFields'
  rw [isStatus] at isStatus'
  cases isStatus'
  rfl

/-- What the client sends changes nothing of what the server has sent. -/
theorem Reading.receive_server (reading : Reading hpack.Table) (octets : Bytes) :
    (reading.receive limits hpack octets).1.state.server = reading.state.server := by
  have preface : ∀ reading : Reading hpack.Table,
      reading.afterPreface.state.server = reading.state.server := by
    intro reading
    unfold Reading.afterPreface
    repeat' split
    all_goals rfl
  have arrived := preface { reading with received := reading.received ++ octets }
  unfold Reading.receive
  split
  · rfl
  · dsimp only
    split
    · exact arrived
    · exact (receiveFrames_same (limits := limits) _ _).server.trans arrived

theorem tracksParts_initial (hpack : Compression) (connection : Conn) :
    TracksParts connection (Reading.initial hpack).state [] :=
  fun _ => ⟨rfl, rfl⟩

/-- Events that are no parts of responses of the connection change nothing for it. -/
theorem TracksParts.elsewhere {Table : Type} {connection : Conn} {state state' : State Table}
    {events more : List StreamEvent} (old : TracksParts connection state events)
    (same : state'.server = state.server)
    (none : ∀ stream, headOf more ⟨connection, stream⟩ = none ∧
      shownOf more ⟨connection, stream⟩ = []) :
    TracksParts connection state' (events ++ more) := by
  intro stream
  have old := old stream
  rw [same]
  have isHead : headOf (events ++ more) ⟨connection, stream⟩ = headOf events ⟨connection, stream⟩ :=
    by rw [headOf_append, (none stream).1, Option.or_none]
  have isShown :
      shownOf (events ++ more) ⟨connection, stream⟩ = shownOf events ⟨connection, stream⟩ := by
    rw [shownOf_append, (none stream).2, List.append_nil]
  unfold Shows at old ⊢
  rw [isHead, isShown]
  exact old

/-- The response of one stream changes, with the parts `more`. -/
theorem TracksParts.changes {Table : Type} {connection : Conn} {state state' : State Table}
    {events more : List StreamEvent} {stream : Nat} {after : ResponseState}
    (old : TracksParts connection state events)
    (responses : state'.server.responses =
      fun other => if other = stream then after else state.server.responses other)
    (others : ∀ other, other ≠ stream → headOf more ⟨connection, other⟩ = none ∧
      shownOf more ⟨connection, other⟩ = [])
    (now : Shows (events ++ more) ⟨connection, stream⟩ after) :
    TracksParts connection state' (events ++ more) := by
  intro other
  rw [responses]
  by_cases here : other = stream
  · subst here
    dsimp only
    rw [ite_eq_left rfl]
    exact now
  · have old := old other
    have isHead : headOf (events ++ more) ⟨connection, other⟩ = headOf events ⟨connection, other⟩ :=
      by rw [headOf_append, (others other here).1, Option.or_none]
    have isShown :
        shownOf (events ++ more) ⟨connection, other⟩ = shownOf events ⟨connection, other⟩ := by
      rw [shownOf_append, (others other here).2, List.append_nil]
    dsimp only
    rw [ite_eq_right here]
    unfold Shows at old ⊢
    rw [isHead, isShown]
    exact old

/-- A piece that the server may send. -/
theorem TracksParts.sends {connection : Conn} {state : State hpack.Table} {piece : Piece}
    {server : ServerSide hpack.Table} {parts : List (Nat × Part)} {events : List StreamEvent}
    (old : TracksParts connection state events) (sends : Sends hpack state piece server parts) :
    TracksParts connection { state with server }
      (events ++ parts.map (partEvent connection)) := by
  have silent : ∀ {server : ServerSide hpack.Table},
      server.responses = state.server.responses →
      TracksParts connection { state with server } (events ++ [].map (partEvent connection)) :=
    fun same stream => by
      have old := old stream
      rw [List.map_nil, List.append_nil]
      dsimp only
      rw [same]
      exact old
  cases sends with
  | settings allowed => exact silent rfl
  | settingsAck started pending => exact silent rfl
  | interim started may isBlock signals => exact silent rfl
  | @responseHead stream method block fields encoder content response started answers isNone isBlock
      signals isResponse =>
    have before := old stream
    rw [isNone] at before
    refine old.changes rfl (fun other ne => ?_) ?_
    · simp [partEvent, headOf, shownOf, Ne.symm ne]
    · refine ⟨by rw [shownOf_append, before.2]; simp [partEvent, shownOf], response.head, ?_,
        fun method' content' response' isResponse' => ?_⟩
      · rw [headOf_append, before.1]; simp [partEvent, headOf, Response.head]
      · exact isResponse'.same_head isResponse
  | responseWithoutContent started answers isNone isBlock signals isResponse =>
    refine old.changes rfl (fun other ne => ?_) trivial
    simp [partEvent, headOf, shownOf, Ne.symm ne]
  | @content stream method data padding fields content more response started answers isOpen
      fitsStream fits goesOn =>
    have before := old stream
    rw [isOpen] at before
    obtain ⟨shown, head, isHead, unique⟩ := before
    refine old.changes rfl (fun other ne => ?_) ⟨?_, head, ?_, unique⟩
    · unfold dataPart
      split <;> simp [partEvent, headOf, shownOf, Ne.symm ne]
    · rw [shownOf_append, shown]
      unfold dataPart
      split
      · next nothing => simp [shownOf, nothing]
      · simp [partEvent, shownOf]
    · rw [headOf_append, isHead]; rfl
  | @lastContent stream method data padding fields content response started answers isOpen fits
      isResponse =>
    refine old.changes rfl (fun other ne => ?_) trivial
    unfold dataPart
    split <;> simp [partEvent, headOf, shownOf, Ne.symm ne]
  | reset started notIdle notRefused => exact silent rfl
  | pingAck started owed => exact silent rfl
  | goaway started notHigher notBelow => exact silent rfl
  | windowUpdate started allowed small => exact silent rfl

theorem TracksParts.sendRaw {connection : Conn} {reading : Reading hpack.Table}
    {events : List StreamEvent} (old : TracksParts connection reading.state events)
    (clean : reading.junk = false) (raw : RawFrame) (octets : Bytes) :
    TracksParts connection (sendRaw hpack reading raw octets).1.state
      (events ++ sentParts connection (sendRaw hpack reading raw octets).1.junk
        (sendRaw hpack reading raw octets).2) := by
  have nothing : ∀ (junk : Bool), TracksParts connection reading.state
      (events ++ sentParts connection junk []) := fun junk =>
    old.elsewhere rfl fun stream => by cases junk <;> exact ⟨rfl, rfl⟩
  generalize result : H2.sendRaw hpack reading raw octets = step
  unfold H2.sendRaw at result
  split at result
  · subst result; exact nothing true
  · split at result
    · split at result
      · subst result; exact nothing true
      · subst result; exact nothing _
      · split at result
        · subst result; exact nothing true
        · next server parts sent =>
          subst result
          have tracked := old.sends (connection := connection) (sends_of_send sent)
          simpa [clean, sentParts] using tracked
    · subst result; exact nothing true

theorem TracksParts.framesParts {connection : Conn} (frames : List (RawFrame × Bytes)) :
    ∀ {reading : Reading hpack.Table} {events : List StreamEvent},
      TracksParts connection reading.state events →
      TracksParts connection (sendFrames hpack connection reading frames).1.state
        (events ++ framesParts hpack connection reading frames) := by
  induction frames with
  | nil => exact fun old => by simpa [H2.sendFrames, H2.framesParts] using old
  | cons frame frames ih =>
    intro reading events old
    obtain ⟨raw, octets⟩ := frame
    unfold H2.sendFrames H2.framesParts
    split
    · simpa using old
    · next clean =>
      dsimp only
      rw [← List.append_assoc]
      exact ih (old.sendRaw (hpack := hpack) (Bool.not_eq_true _ ▸ clean) raw octets)

/-- Whatever the server sends, the state knows which parts have left. -/
theorem TracksParts.send {connection : Conn} {reading : Reading hpack.Table}
    {events : List StreamEvent} (old : TracksParts connection reading.state events)
    (octets : Bytes) :
    TracksParts connection (reading.send hpack connection octets).1.state
      (events ++ reading.sendParts hpack connection octets) := by
  unfold Reading.send Reading.sendParts
  split
  · simpa using old
  · exact TracksParts.framesParts _ old

/-- What the client sends changes nothing of it. -/
theorem TracksParts.receive {connection : Conn} {reading : Reading hpack.Table}
    {events : List StreamEvent} (old : TracksParts connection reading.state events)
    (octets : Bytes) (arrivals : List Event) :
    TracksParts connection (reading.receive limits hpack octets).1.state
      (events ++ arrivals.map .whole) :=
  old.elsewhere (reading.receive_server (limits := limits) octets) fun _ =>
    ⟨headOf_whole _ _, shownOf_whole _ _⟩

end Wandler.H2
