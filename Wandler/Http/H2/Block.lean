/-
Writing a field block that may be longer than the payload of one frame (RFC 9113, 4.3).

`blockFrames` cuts a block into a HEADERS frame and CONTINUATION frames. The Go function
`EncodeBlock` writes their octets (`Wandler/Proof/H2.lean`). `Reading.send_block` says what they are
to the client: the one piece that `Sends` speaks of.
-/
module

public import Wandler.Http.H2.Step

@[expose] public section

namespace Wandler.H2

/-- 6.10: CONTINUATION frames for the rest of a field block, each with at most `size` octets. -/
def continuations (stream size : Nat) (block : Bytes) : List Frame :=
  if block.length ≤ size ∨ size = 0 then [.continuation stream true block]
  else
    .continuation stream false (block.take size) :: continuations stream size (block.drop size)
termination_by block.length
decreasing_by rw [List.length_drop]; omega

/-- 4.3: the frames of a field block: "a single HEADERS … frame with the END_HEADERS flag set", or
"a HEADERS … frame with the END_HEADERS flag unset and one or more CONTINUATION frames, where the
last CONTINUATION frame has the END_HEADERS flag set". -/
def blockFrames (stream : Nat) (endStream : Bool) (block : Bytes) (size : Nat) : List Frame :=
  if block.length ≤ size then [.headers stream endStream true none block none]
  else
    .headers stream endStream false none (block.take size) none ::
      continuations stream size (block.drop size)

/-- The octets of a field block. -/
def encodeBlock (stream : Nat) (endStream : Bool) (block : Bytes) (size : Nat) : Bytes :=
  (blockFrames stream endStream block size).flatMap Frame.encode

variable {limits : Limits} {hpack : Compression}

/-! ## What the octets of a field block are to the client -/

/-- The octets after the last whole frame do not matter to what a frame does. -/
theorem sendRaw_sent (reading : Reading hpack.Table) (sent : Bytes) (raw : RawFrame)
    (octets : Bytes) :
    sendRaw hpack { reading with sent } raw octets =
      ({ (sendRaw hpack reading raw octets).1 with sent }, (sendRaw hpack reading raw octets).2) := by
  unfold sendRaw
  dsimp only
  repeat' split
  all_goals rfl

/-- What the octets of a frame do, and then others. -/
theorem Reading.send_append {connection : Conn} {reading : Reading hpack.Table}
    {octets : Bytes} {raw : RawFrame} (whole : reading.sent = []) (isRaw : IsRawFrame octets raw)
    (clean : (reading.send hpack connection octets).1.junk = false) (more : Bytes) :
    reading.send hpack connection (octets ++ more) =
      (((reading.send hpack connection octets).1.send hpack connection more).1,
        (reading.send hpack connection octets).2 ++
          ((reading.send hpack connection octets).1.send hpack connection more).2) := by
  obtain ⟨state, prefaced, received, receiving, failed, _, sending, junk⟩ := reading
  cases whole
  cases junk with
  | true => simp [Reading.send] at clean
  | false =>
  have same := fun left => sendRaw_sent (hpack := hpack)
    ⟨state, prefaced, received, receiving, failed, [], sending, false⟩ left raw octets
  dsimp only at same
  generalize sendRaw hpack ⟨state, prefaced, received, receiving, failed, [], sending, false⟩
    raw octets = one at same
  have first : Reading.send hpack connection
      ⟨state, prefaced, received, receiving, failed, [], sending, false⟩ octets =
      ({ one.1 with sent := [] }, sentEvent connection one.1.junk one.2) := by
    simp [Reading.send, rawFrames_of_isRawFrame isRaw, sendFrames, same]
  rw [first] at clean ⊢
  dsimp only at clean ⊢
  have both := rawFrames_some (readRaw_of_isRawFrame isRaw more)
  rw [show (octets ++ more).take ((octets ++ more).length - more.length) = octets by simp] at both
  simp [Reading.send, both, sendFrames, same, clean]

theorem payloadLength_continuation (stream : Nat) (endHeaders : Bool) (fragment : Bytes) :
    (Frame.continuation stream endHeaders fragment).payloadLength = fragment.length := by
  simp [Frame.payloadLength, Frame.encode, writeFrame_length]

theorem payloadLength_headers (stream : Nat) (endStream endHeaders : Bool) (fragment : Bytes) :
    (Frame.headers stream endStream endHeaders none fragment none).payloadLength =
      fragment.length := by
  simp [Frame.payloadLength, Frame.encode, writeFrame_length, withPadding]

section
variable {connection : Conn} {reading : Reading hpack.Table} {stream size : Nat}
  {endStream : Bool} {server : ServerSide hpack.Table} {parts : List (Nat × Part)}

/-- CONTINUATION frames that end a field block. -/
theorem Reading.send_continuations (unique : hpack.Unique)
    (isStream : stream ≠ 0 ∧ stream < 2 ^ 31)
    (fits : 0 < size ∧ size < 2 ^ 24) :
    ∀ {block fragments : Bytes} {reading : Reading hpack.Table},
      reading.sent = [] → reading.junk = false → size ≤ reading.state.peer.maxFrameSize →
      reading.sending = some ⟨stream, endStream, fragments⟩ →
      Sends hpack reading.state (.block stream endStream (fragments ++ block)) server parts →
      reading.send hpack connection ((continuations stream size block).flatMap Frame.encode) =
        ({ reading with sending := none, state := { reading.state with server } },
          sentEvent connection false parts) := by
  intro block
  induction n : block.length using Nat.strongRecOn generalizing block with
  | ind n ih =>
  intro fragments reading whole clean allowed sending sends
  unfold continuations
  split
  · next short =>
    have small : block.length ≤ size := by omega
    rw [List.flatMap_singleton]
    exact Reading.send_frame unique whole clean
      ⟨isStream, by rw [payloadLength_continuation]; omega⟩
      (by rw [payloadLength_continuation]; omega)
      (by rw [sending]; simp [assemble]) sends
  · next long =>
    have length : (block.take size).length = size := by rw [List.length_take]; omega
    have sendable : (Frame.continuation stream false (block.take size)).Sendable := isStream
    have small : (Frame.continuation stream false (block.take size)).payloadLength < 2 ^ 24 := by
      rw [payloadLength_continuation]; omega
    have one := Reading.send_part (hpack := hpack) (connection := connection) whole clean
      (frame := .continuation stream false (block.take size))
      (sending := some ⟨stream, endStream, fragments ++ block.take size⟩)
      ⟨sendable, by rw [payloadLength_continuation]; omega⟩ small
      (by rw [sending]; simp only [assemble, ↓reduceIte, Bool.false_eq_true])
    obtain ⟨raw, isRaw, -⟩ := isFrame_encode sendable small
    rw [List.flatMap_cons, Reading.send_append whole isRaw (by rw [one]; exact clean), one]
    dsimp only
    rw [ih (block.drop size).length (by rw [List.length_drop]; omega) rfl
      (reading := { reading with sending := some ⟨stream, endStream, fragments ++ block.take size⟩ })
      whole clean allowed rfl (by rwa [List.append_assoc, List.take_append_drop]), List.nil_append]

/-- The octets of a field block that the server may send do what `Sends` says of the block, however
many frames it takes. -/
theorem Reading.send_block (unique : hpack.Unique) {block : Bytes}
    (whole : reading.sent = []) (clean : reading.junk = false) (between : reading.sending = none)
    (isStream : stream ≠ 0 ∧ stream < 2 ^ 31) (fits : 0 < size ∧ size < 2 ^ 24)
    (allowed : size ≤ reading.state.peer.maxFrameSize)
    (sends : Sends hpack reading.state (.block stream endStream block) server parts) :
    reading.send hpack connection (encodeBlock stream endStream block size) =
      ({ reading with state := { reading.state with server } },
        sentEvent connection false parts) := by
  have same : ({ reading with state := { reading.state with server } } : Reading hpack.Table) =
      { reading with sending := none, state := { reading.state with server } } := by
    rw [← between]
  rw [same]
  unfold encodeBlock blockFrames
  split
  · next short =>
    rw [List.flatMap_singleton]
    exact Reading.send_frame unique whole clean
      ⟨⟨isStream.1, isStream.2, trivial, by simp⟩, by rw [payloadLength_headers]; omega⟩
      (by rw [payloadLength_headers]; omega) (by rw [between]; rfl) sends
  · next long =>
    have length : (block.take size).length = size := by rw [List.length_take]; omega
    have sendable :
        (Frame.headers stream endStream false none (block.take size) none).Sendable :=
      ⟨isStream.1, isStream.2, trivial, by simp⟩
    have small : (Frame.headers stream endStream false none (block.take size) none).payloadLength <
        2 ^ 24 := by rw [payloadLength_headers]; omega
    have one := Reading.send_part (hpack := hpack) (connection := connection) whole clean
      (frame := .headers stream endStream false none (block.take size) none)
      ⟨sendable, by rw [payloadLength_headers]; omega⟩ small (by rw [between]; rfl)
    obtain ⟨raw, isRaw, -⟩ := isFrame_encode sendable small
    rw [List.flatMap_cons, Reading.send_append whole isRaw (by rw [one]; exact clean), one]
    dsimp only
    rw [Reading.send_continuations unique isStream fits
      (reading := { reading with sending := some ⟨stream, endStream, block.take size⟩ })
      whole clean allowed rfl (by rwa [List.take_append_drop]), List.nil_append]

end

end Wandler.H2
