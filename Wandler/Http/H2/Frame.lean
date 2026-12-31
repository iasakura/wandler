/-
HTTP/2 frames: what the octets of a connection say, one frame at a time (RFC 9113, sections 4, 6
and 7).

* `IsRawFrame octets raw`: the nine octets that every frame begins with, and its payload.
* `IsFrame raw frame`: the payload has the layout of its type.
* `LayoutError raw error`: the frames that a receiver must refuse for their layout, each with the
  sentence of the RFC that says so and the error that it names.
* `Frame.encode`: the octets that a sender writes.

A receiver ignores some bits of a frame: the reserved ones, the flags that its type does not
define, and what the padding holds. So many strings of octets are the same frame. A sender must
leave those bits unset, so it writes a frame in one way.

This file is meant to be read next to the RFC. Each definition is one rule, and begins with the
number of its section. `Wandler/Http/H2/FrameFacts.lean` has what is proved: octets are at most one
frame, a raw frame has a layout or a layout error and not both, and what a sender writes is read
back.
-/
module

public import Wandler.Http.Bytes

@[expose] public section

namespace Wandler.H2

/-! ## Numbers -/

/-- 2.2: an unsigned integer, the most significant octet first. -/
def uint (octets : Bytes) : Nat := octets.foldl (fun n octet => n * 256 + octet.toNat) 0

/-- 2.2: `n` as an unsigned integer in `size` octets. -/
def toUint : (size : Nat) → (n : Nat) → Bytes
  | 0, _ => []
  | size + 1, n => BitVec.ofNat 8 (n / 256 ^ size) :: toUint size n

/-- One bit and an unsigned integer of 31 bits, in four octets. The bit is reserved in a frame
header (4.1), a promised stream (6.6), a last stream (6.8) and a window increment (6.9), and says
whether a dependency is exclusive (6.3). -/
def IsBit31 (octets : Bytes) (bit : Bool) (value : Nat) : Prop :=
  octets.length = 4 ∧ uint octets = bit.toNat * 2 ^ 31 + value ∧ value < 2 ^ 31

/-! ## The frame header -/

/-- 4.1: a frame, before its type gives the payload a meaning. -/
structure RawFrame where
  type : Nat
  flags : Byte
  /-- The bit before the stream identifier. A receiver ignores it. -/
  reserved : Bool
  stream : Nat
  payload : Bytes
deriving Repr, DecidableEq

/-- 4.1, figure 1:

    HTTP Frame {
      Length (24), Type (8), Flags (8), Reserved (1), Stream Identifier (31), Frame Payload (..),
    }
-/
inductive IsRawFrame : Bytes → RawFrame → Prop
  | frame {length identifier payload : Bytes} {type flags : Byte} {reserved : Bool} {stream : Nat} :
      length.length = 3 → uint length = payload.length →
      IsBit31 identifier reserved stream →
      IsRawFrame (length ++ type :: flags :: identifier ++ payload)
        ⟨type.toNat, flags, reserved, stream, payload⟩

/-- 3.4: what a client sends first, before its first frame. -/
def clientPreface : Bytes := ascii "PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n"

/-! ## Flags -/

namespace Flag

/-- 6.1, 6.2: END_STREAM. -/
def endStream : Byte := 0x01
/-- 6.5, 6.7: ACK. -/
def ack : Byte := 0x01
/-- 6.2, 6.6, 6.10: END_HEADERS. -/
def endHeaders : Byte := 0x04
/-- 6.1, 6.2, 6.6: PADDED. -/
def padded : Byte := 0x08
/-- 6.2: PRIORITY. -/
def priority : Byte := 0x20

end Flag

/-- A flag is set. -/
def RawFrame.has (raw : RawFrame) (flag : Byte) : Bool := decide (raw.flags &&& flag ≠ 0)

/-! ## Errors -/

/-- 7: the error codes. -/
inductive ErrorCode where
  | noError | protocolError | internalError | flowControlError | settingsTimeout | streamClosed
  | frameSizeError | refusedStream | cancel | compressionError | connectError | enhanceYourCalm
  | inadequateSecurity | http11Required
deriving Repr, DecidableEq

/-- 7: the number of an error code. -/
def ErrorCode.toNat : ErrorCode → Nat
  | .noError => 0x00 | .protocolError => 0x01 | .internalError => 0x02
  | .flowControlError => 0x03 | .settingsTimeout => 0x04 | .streamClosed => 0x05
  | .frameSizeError => 0x06 | .refusedStream => 0x07 | .cancel => 0x08
  | .compressionError => 0x09 | .connectError => 0x0a | .enhanceYourCalm => 0x0b
  | .inadequateSecurity => 0x0c | .http11Required => 0x0d

/-- 5.4: an error makes the whole connection unusable, or one stream. -/
inductive Error where
  | connection (code : ErrorCode)
  | stream (stream : Nat) (code : ErrorCode)
deriving Repr, DecidableEq

/-! ## The parts of a payload -/

/-- 6.1, 6.2, 6.6: `[Pad Length (8)], …, Padding (..2040)`. Without the PADDED flag, the payload is
its content. With it, the first octet is the length of the padding, which is at the end. -/
inductive IsPadded : (padded : Bool) → (payload content : Bytes) → (padding : Option Bytes) → Prop
  | plain {content : Bytes} :
      IsPadded false content content none
  | padded {length : Byte} {content padding : Bytes} :
      length.toNat = padding.length →
      IsPadded true (length :: content ++ padding) content (some padding)

/-- 6.3: the priority of a stream. It is deprecated (5.3.2), and a receiver may ignore it. -/
structure Priority where
  exclusive : Bool
  dependency : Nat
  weight : Byte
deriving Repr, DecidableEq

/-- 6.2, 6.3: `Exclusive (1), Stream Dependency (31), Weight (8)`. -/
inductive IsPriority : Bytes → Priority → Prop
  | priority {first : Bytes} {exclusive : Bool} {dependency : Nat} {weight : Byte} :
      IsBit31 first exclusive dependency →
      IsPriority (first ++ [weight]) ⟨exclusive, dependency, weight⟩

/-- 6.2: `[Exclusive (1)], [Stream Dependency (31)], [Weight (8)], Field Block Fragment (..)`. The
first three are there if the PRIORITY flag is set. -/
inductive IsHeadersContent :
    (hasPriority : Bool) → (content : Bytes) → Option Priority → (fragment : Bytes) → Prop
  | plain {fragment : Bytes} :
      IsHeadersContent false fragment none fragment
  | priority {first fragment : Bytes} {priority : Priority} :
      IsPriority first priority →
      IsHeadersContent true (first ++ fragment) (some priority) fragment

/-- 6.5.1: `Setting { Identifier (16), Value (32) }`, any number of them. -/
inductive AreSettings : Bytes → List (Nat × Nat) → Prop
  | nil : AreSettings [] []
  | cons {identifier value rest : Bytes} {settings : List (Nat × Nat)} :
      identifier.length = 2 → value.length = 4 →
      AreSettings rest settings →
      AreSettings (identifier ++ value ++ rest) ((uint identifier, uint value) :: settings)

/-! ## Frames -/

/-- 6: a frame. The padding is a part of it, because it counts for flow control (6.1). -/
inductive Frame where
  /-- 6.1: DATA. -/
  | data (stream : Nat) (endStream : Bool) (data : Bytes) (padding : Option Bytes)
  /-- 6.2: HEADERS. -/
  | headers (stream : Nat) (endStream endHeaders : Bool) (priority : Option Priority)
      (fragment : Bytes) (padding : Option Bytes)
  /-- 6.3: PRIORITY. -/
  | priority (stream : Nat) (priority : Priority)
  /-- 6.4: RST_STREAM. -/
  | rstStream (stream : Nat) (code : Nat)
  /-- 6.5: SETTINGS, without the ACK flag. -/
  | settings (settings : List (Nat × Nat))
  /-- 6.5: SETTINGS, with the ACK flag. -/
  | settingsAck
  /-- 6.6: PUSH_PROMISE. -/
  | pushPromise (stream : Nat) (endHeaders : Bool) (promised : Nat) (fragment : Bytes)
      (padding : Option Bytes)
  /-- 6.7: PING. -/
  | ping (ack : Bool) (data : Bytes)
  /-- 6.8: GOAWAY. -/
  | goaway (lastStream : Nat) (code : Nat) (debug : Bytes)
  /-- 6.9: WINDOW_UPDATE. -/
  | windowUpdate (stream : Nat) (increment : Nat)
  /-- 6.10: CONTINUATION. -/
  | continuation (stream : Nat) (endHeaders : Bool) (fragment : Bytes)
  /-- 4.1, 5.5: a frame of a type that the RFC does not define. A receiver ignores it. -/
  | unknown (type : Nat) (stream : Nat) (payload : Bytes)
deriving Repr, DecidableEq

/-- 6: the layout of each type of frame. A rule has the figure of its section, and the conditions
of that section that are about the frame alone. Those that are about the state of the connection
are in `Wandler/Http/H2/Connection.lean`. -/
inductive IsFrame : RawFrame → Frame → Prop
  /-- 6.1, figure 3: `[Pad Length (8)], Data (..), Padding (..2040)`. -/
  | data {raw : RawFrame} {data : Bytes} {padding : Option Bytes} :
      raw.type = 0x00 → raw.stream ≠ 0 →
      IsPadded (raw.has Flag.padded) raw.payload data padding →
      IsFrame raw (.data raw.stream (raw.has Flag.endStream) data padding)
  /-- 6.2, figure 4: `[Pad Length (8)], [Exclusive (1)], [Stream Dependency (31)], [Weight (8)],
  Field Block Fragment (..), Padding (..2040)`. -/
  | headers {raw : RawFrame} {content fragment : Bytes} {priority : Option Priority}
      {padding : Option Bytes} :
      raw.type = 0x01 → raw.stream ≠ 0 →
      IsPadded (raw.has Flag.padded) raw.payload content padding →
      IsHeadersContent (raw.has Flag.priority) content priority fragment →
      IsFrame raw (.headers raw.stream (raw.has Flag.endStream) (raw.has Flag.endHeaders)
        priority fragment padding)
  /-- 6.3, figure 5: `Exclusive (1), Stream Dependency (31), Weight (8)`. -/
  | priority {raw : RawFrame} {priority : Priority} :
      raw.type = 0x02 → raw.stream ≠ 0 →
      IsPriority raw.payload priority →
      IsFrame raw (.priority raw.stream priority)
  /-- 6.4, figure 6: `Error Code (32)`. -/
  | rstStream {raw : RawFrame} :
      raw.type = 0x03 → raw.stream ≠ 0 →
      raw.payload.length = 4 →
      IsFrame raw (.rstStream raw.stream (uint raw.payload))
  /-- 6.5.1, figure 7: `Setting (48) ...`. -/
  | settings {raw : RawFrame} {settings : List (Nat × Nat)} :
      raw.type = 0x04 → raw.stream = 0 → raw.has Flag.ack = false →
      AreSettings raw.payload settings →
      IsFrame raw (.settings settings)
  /-- 6.5: "When this bit is set, the frame payload of the SETTINGS frame MUST be empty." -/
  | settingsAck {raw : RawFrame} :
      raw.type = 0x04 → raw.stream = 0 → raw.has Flag.ack = true →
      raw.payload = [] →
      IsFrame raw .settingsAck
  /-- 6.6, figure 8: `[Pad Length (8)], Reserved (1), Promised Stream ID (31),
  Field Block Fragment (..), Padding (..2040)`. -/
  | pushPromise {raw : RawFrame} {first fragment : Bytes} {reserved : Bool} {promised : Nat}
      {padding : Option Bytes} :
      raw.type = 0x05 → raw.stream ≠ 0 →
      IsPadded (raw.has Flag.padded) raw.payload (first ++ fragment) padding →
      IsBit31 first reserved promised →
      IsFrame raw (.pushPromise raw.stream (raw.has Flag.endHeaders) promised fragment padding)
  /-- 6.7, figure 9: `Opaque Data (64)`. -/
  | ping {raw : RawFrame} :
      raw.type = 0x06 → raw.stream = 0 →
      raw.payload.length = 8 →
      IsFrame raw (.ping (raw.has Flag.ack) raw.payload)
  /-- 6.8, figure 10: `Reserved (1), Last-Stream-ID (31), Error Code (32),
  Additional Debug Data (..)`. -/
  | goaway {raw : RawFrame} {first code debug : Bytes} {reserved : Bool} {lastStream : Nat} :
      raw.type = 0x07 → raw.stream = 0 →
      raw.payload = first ++ code ++ debug →
      IsBit31 first reserved lastStream → code.length = 4 →
      IsFrame raw (.goaway lastStream (uint code) debug)
  /-- 6.9, figure 11: `Reserved (1), Window Size Increment (31)`. "The legal range for the
  increment to the flow-control window is 1 to 2^31-1". The stream may be 0, for the window of the
  connection. -/
  | windowUpdate {raw : RawFrame} {reserved : Bool} {increment : Nat} :
      raw.type = 0x08 →
      IsBit31 raw.payload reserved increment → increment ≠ 0 →
      IsFrame raw (.windowUpdate raw.stream increment)
  /-- 6.10, figure 12: `Field Block Fragment (..)`. -/
  | continuation {raw : RawFrame} :
      raw.type = 0x09 → raw.stream ≠ 0 →
      IsFrame raw (.continuation raw.stream (raw.has Flag.endHeaders) raw.payload)
  /-- 4.1: "Implementations MUST ignore and discard frames of unknown types." -/
  | unknown {raw : RawFrame} :
      0x09 < raw.type →
      IsFrame raw (.unknown raw.type raw.stream raw.payload)

/-! ## Frames that a receiver refuses -/

/-- 6.1: the padding is as long as the payload, or longer. The payload has the octet with the
length of the padding, so this is when the rest is shorter than the padding. -/
def PaddingTooLong (payload : Bytes) : Prop :=
  ∃ (length : Byte) (rest : Bytes), payload = length :: rest ∧ rest.length < length.toNat

/-- What `IsPadded` gives for a payload, if anything. -/
def contentOf (padded : Bool) (payload : Bytes) : Option Bytes :=
  if padded then
    match payload with
    | [] => none
    | length :: rest =>
      if length.toNat ≤ rest.length then some (rest.take (rest.length - length.toNat)) else none
  else some payload

/-- The errors of layout: each rule is one sentence of the RFC. Where a frame has several, a
receiver reports any of them, but a connection error before a stream error (5.4). -/
inductive LayoutError : RawFrame → Error → Prop
  /-- 6.1: "If a DATA frame is received whose Stream Identifier field is 0x00, the recipient MUST
  respond with a connection error (Section 5.4.1) of type PROTOCOL_ERROR." -/
  | dataStream {raw : RawFrame} :
      raw.type = 0x00 → raw.stream = 0 →
      LayoutError raw (.connection .protocolError)
  /-- 6.1: "If the length of the padding is the length of the frame payload or greater, the
  recipient MUST treat this as a connection error (Section 5.4.1) of type PROTOCOL_ERROR." -/
  | dataPadding {raw : RawFrame} :
      raw.type = 0x00 → raw.has Flag.padded = true → PaddingTooLong raw.payload →
      LayoutError raw (.connection .protocolError)
  /-- 4.2: "An endpoint MUST send an error code of FRAME_SIZE_ERROR if a frame … is too small to
  contain mandatory frame data." Here the octet with the length of the padding is missing. The
  frame is on a stream and has no field block, so the error need not end the connection. -/
  | dataEmpty {raw : RawFrame} :
      raw.type = 0x00 → raw.has Flag.padded = true → raw.payload = [] →
      LayoutError raw (.stream raw.stream .frameSizeError)
  /-- 6.2: "If a HEADERS frame is received whose Stream Identifier field is 0x00, the recipient
  MUST respond with a connection error (Section 5.4.1) of type PROTOCOL_ERROR." -/
  | headersStream {raw : RawFrame} :
      raw.type = 0x01 → raw.stream = 0 →
      LayoutError raw (.connection .protocolError)
  /-- 6.2: "If the length of the padding is the length of the frame payload or greater, the
  recipient MUST treat this as a connection error (Section 5.4.1) of type PROTOCOL_ERROR." -/
  | headersPadding {raw : RawFrame} :
      raw.type = 0x01 → raw.has Flag.padded = true → PaddingTooLong raw.payload →
      LayoutError raw (.connection .protocolError)
  /-- 4.2: too small for the octet with the length of the padding, or for the five octets of the
  priority. "A frame size error in a frame that could alter the state of the entire connection
  MUST be treated as a connection error (Section 5.4.1); this includes any frame carrying a field
  block". -/
  | headersSmall {raw : RawFrame} :
      raw.type = 0x01 →
      (raw.has Flag.padded = true ∧ raw.payload = []) ∨
        (raw.has Flag.priority = true ∧
          ∃ content, contentOf (raw.has Flag.padded) raw.payload = some content ∧
            content.length < 5) →
      LayoutError raw (.connection .frameSizeError)
  /-- 6.3: "If a PRIORITY frame is received with a stream identifier of 0x00, the recipient MUST
  respond with a connection error (Section 5.4.1) of type PROTOCOL_ERROR." -/
  | priorityStream {raw : RawFrame} :
      raw.type = 0x02 → raw.stream = 0 →
      LayoutError raw (.connection .protocolError)
  /-- 6.3: "A PRIORITY frame with a length other than 5 octets MUST be treated as a stream error
  (Section 5.4.2) of type FRAME_SIZE_ERROR." -/
  | prioritySize {raw : RawFrame} :
      raw.type = 0x02 → raw.payload.length ≠ 5 →
      LayoutError raw (.stream raw.stream .frameSizeError)
  /-- 6.4: "If a RST_STREAM frame is received with a stream identifier of 0x00, the recipient MUST
  treat this as a connection error (Section 5.4.1) of type PROTOCOL_ERROR." -/
  | rstStreamStream {raw : RawFrame} :
      raw.type = 0x03 → raw.stream = 0 →
      LayoutError raw (.connection .protocolError)
  /-- 6.4: "A RST_STREAM frame with a length other than 4 octets MUST be treated as a connection
  error (Section 5.4.1) of type FRAME_SIZE_ERROR." -/
  | rstStreamSize {raw : RawFrame} :
      raw.type = 0x03 → raw.payload.length ≠ 4 →
      LayoutError raw (.connection .frameSizeError)
  /-- 6.5: "If an endpoint receives a SETTINGS frame whose Stream Identifier field is anything
  other than 0x00, the endpoint MUST respond with a connection error (Section 5.4.1) of type
  PROTOCOL_ERROR." -/
  | settingsStream {raw : RawFrame} :
      raw.type = 0x04 → raw.stream ≠ 0 →
      LayoutError raw (.connection .protocolError)
  /-- 6.5: "Receipt of a SETTINGS frame with the ACK flag set and a length field value other than
  0 MUST be treated as a connection error (Section 5.4.1) of type FRAME_SIZE_ERROR." -/
  | settingsAckSize {raw : RawFrame} :
      raw.type = 0x04 → raw.has Flag.ack = true → raw.payload ≠ [] →
      LayoutError raw (.connection .frameSizeError)
  /-- 6.5: "A SETTINGS frame with a length other than a multiple of 6 octets MUST be treated as a
  connection error (Section 5.4.1) of type FRAME_SIZE_ERROR." -/
  | settingsSize {raw : RawFrame} :
      raw.type = 0x04 → raw.payload.length % 6 ≠ 0 →
      LayoutError raw (.connection .frameSizeError)
  /-- 6.6: "If the Stream Identifier field specifies the value 0x00, a recipient MUST respond with
  a connection error (Section 5.4.1) of type PROTOCOL_ERROR." -/
  | pushPromiseStream {raw : RawFrame} :
      raw.type = 0x05 → raw.stream = 0 →
      LayoutError raw (.connection .protocolError)
  /-- 6.6: "If the length of the padding is the length of the frame payload or greater, the
  recipient MUST treat this as a connection error (Section 5.4.1) of type PROTOCOL_ERROR." -/
  | pushPromisePadding {raw : RawFrame} :
      raw.type = 0x05 → raw.has Flag.padded = true → PaddingTooLong raw.payload →
      LayoutError raw (.connection .protocolError)
  /-- 4.2: too small for the octet with the length of the padding, or for the promised stream. The
  frame carries a field block, so this is a connection error. -/
  | pushPromiseSmall {raw : RawFrame} :
      raw.type = 0x05 →
      (raw.has Flag.padded = true ∧ raw.payload = []) ∨
        (∃ content, contentOf (raw.has Flag.padded) raw.payload = some content ∧
          content.length < 4) →
      LayoutError raw (.connection .frameSizeError)
  /-- 6.7: "If a PING frame is received with a Stream Identifier field value other than 0x00, the
  recipient MUST respond with a connection error (Section 5.4.1) of type PROTOCOL_ERROR." -/
  | pingStream {raw : RawFrame} :
      raw.type = 0x06 → raw.stream ≠ 0 →
      LayoutError raw (.connection .protocolError)
  /-- 6.7: "Receipt of a PING frame with a length field value other than 8 MUST be treated as a
  connection error (Section 5.4.1) of type FRAME_SIZE_ERROR." -/
  | pingSize {raw : RawFrame} :
      raw.type = 0x06 → raw.payload.length ≠ 8 →
      LayoutError raw (.connection .frameSizeError)
  /-- 6.8: "An endpoint MUST treat a GOAWAY frame with a stream identifier other than 0x00 as a
  connection error (Section 5.4.1) of type PROTOCOL_ERROR." -/
  | goawayStream {raw : RawFrame} :
      raw.type = 0x07 → raw.stream ≠ 0 →
      LayoutError raw (.connection .protocolError)
  /-- 4.2: too small for the last stream and the error code. A frame "with a stream identifier of
  0" is among those whose size error is a connection error. -/
  | goawaySmall {raw : RawFrame} :
      raw.type = 0x07 → raw.payload.length < 8 →
      LayoutError raw (.connection .frameSizeError)
  /-- 6.9: "A WINDOW_UPDATE frame with a length other than 4 octets MUST be treated as a
  connection error (Section 5.4.1) of type FRAME_SIZE_ERROR." -/
  | windowUpdateSize {raw : RawFrame} :
      raw.type = 0x08 → raw.payload.length ≠ 4 →
      LayoutError raw (.connection .frameSizeError)
  /-- 6.9: "A receiver MUST treat the receipt of a WINDOW_UPDATE frame with a flow-control window
  increment of 0 as a stream error (Section 5.4.2) of type PROTOCOL_ERROR; errors on the
  connection flow-control window MUST be treated as a connection error (Section 5.4.1)." -/
  | windowUpdateZero {raw : RawFrame} {reserved : Bool} :
      raw.type = 0x08 → IsBit31 raw.payload reserved 0 →
      LayoutError raw
        (if raw.stream = 0 then .connection .protocolError
          else .stream raw.stream .protocolError)
  /-- 6.10: "If a CONTINUATION frame is received with a Stream Identifier field of 0x00, the
  recipient MUST respond with a connection error (Section 5.4.1) of type PROTOCOL_ERROR." -/
  | continuationStream {raw : RawFrame} :
      raw.type = 0x09 → raw.stream = 0 →
      LayoutError raw (.connection .protocolError)

/-! ## What a sender writes -/

/-- The flags octet with these flags set. -/
def flagsOctet (flags : List (Byte × Bool)) : Byte :=
  flags.foldl (fun octet (flag, set) => if set then octet ||| flag else octet) 0

/-- 6.1: the padded payload. -/
def withPadding (content : Bytes) : Option Bytes → Bytes
  | none => content
  | some padding => BitVec.ofNat 8 padding.length :: content ++ padding

/-- 6.3: the priority fields. -/
def Priority.encode (priority : Priority) : Bytes :=
  toUint 4 (priority.exclusive.toNat * 2 ^ 31 + priority.dependency) ++ [priority.weight]

/-- 4.1: a frame header and its payload. "Unused flags … MUST be left unset (0x00) when sending",
and the reserved bit "MUST remain unset (0x00) when sending". -/
def writeFrame (type : Nat) (flags : List (Byte × Bool)) (stream : Nat) (payload : Bytes) : Bytes :=
  toUint 3 payload.length ++ BitVec.ofNat 8 type :: flagsOctet flags :: toUint 4 stream ++ payload

/-- 6: the octets of a frame. -/
def Frame.encode : Frame → Bytes
  | .data stream endStream content padding =>
    writeFrame 0x00 [(Flag.endStream, endStream), (Flag.padded, padding.isSome)] stream
      (withPadding content padding)
  | .headers stream endStream endHeaders prio fragment padding =>
    writeFrame 0x01
      [(Flag.endStream, endStream), (Flag.endHeaders, endHeaders), (Flag.padded, padding.isSome),
        (Flag.priority, prio.isSome)]
      stream (withPadding ((prio.map Priority.encode).getD [] ++ fragment) padding)
  | .priority stream prio => writeFrame 0x02 [] stream prio.encode
  | .rstStream stream code => writeFrame 0x03 [] stream (toUint 4 code)
  | .settings list =>
    writeFrame 0x04 [] 0 (list.flatMap fun (identifier, value) =>
      toUint 2 identifier ++ toUint 4 value)
  | .settingsAck => writeFrame 0x04 [(Flag.ack, true)] 0 []
  | .pushPromise stream endHeaders promised fragment padding =>
    writeFrame 0x05 [(Flag.endHeaders, endHeaders), (Flag.padded, padding.isSome)] stream
      (withPadding (toUint 4 promised ++ fragment) padding)
  | .ping ack octets => writeFrame 0x06 [(Flag.ack, ack)] 0 octets
  | .goaway lastStream code debug =>
    writeFrame 0x07 [] 0 (toUint 4 lastStream ++ toUint 4 code ++ debug)
  | .windowUpdate stream increment => writeFrame 0x08 [] stream (toUint 4 increment)
  | .continuation stream endHeaders fragment =>
    writeFrame 0x09 [(Flag.endHeaders, endHeaders)] stream fragment
  | .unknown type stream payload => writeFrame type [] stream payload

/-- 6.1: "Padding octets MUST be set to zero when sending." There are at most 255 of them. -/
def ZeroPadding : Option Bytes → Prop
  | none => True
  | some padding => padding.length < 256 ∧ ∀ octet ∈ padding, octet = 0

/-- The frames that have octets: their numbers fit their fields, and the padding is zero. A sender
writes no frame of an unknown type. -/
def Frame.Sendable : Frame → Prop
  | .data stream _ _ padding => stream ≠ 0 ∧ stream < 2 ^ 31 ∧ ZeroPadding padding
  | .headers stream _ _ prio _ padding =>
    stream ≠ 0 ∧ stream < 2 ^ 31 ∧ ZeroPadding padding ∧
      ∀ p ∈ prio, p.dependency < 2 ^ 31
  | .priority stream prio => stream ≠ 0 ∧ stream < 2 ^ 31 ∧ prio.dependency < 2 ^ 31
  | .rstStream stream code => stream ≠ 0 ∧ stream < 2 ^ 31 ∧ code < 2 ^ 32
  | .settings list => ∀ setting ∈ list, setting.1 < 2 ^ 16 ∧ setting.2 < 2 ^ 32
  | .settingsAck => True
  | .pushPromise stream _ promised _ padding =>
    stream ≠ 0 ∧ stream < 2 ^ 31 ∧ promised < 2 ^ 31 ∧ ZeroPadding padding
  | .ping _ octets => octets.length = 8
  | .goaway lastStream code _ => lastStream < 2 ^ 31 ∧ code < 2 ^ 32
  | .windowUpdate stream increment => stream < 2 ^ 31 ∧ increment ≠ 0 ∧ increment < 2 ^ 31
  | .continuation stream _ _ => stream ≠ 0 ∧ stream < 2 ^ 31
  | .unknown _ _ _ => False

/-- 4.1: the length of the payload, which the limits of 4.2 and the windows of 6.9 are about. -/
def Frame.payloadLength (frame : Frame) : Nat := frame.encode.length - 9

end Wandler.H2
