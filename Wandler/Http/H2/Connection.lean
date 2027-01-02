/-
An HTTP/2 connection, as a server sees it: its state, and what each frame does to it (RFC 9113,
sections 3.4, 4.3, 5, 6 and 8.1).

In HTTP/1.1 a request is a stretch of octets. Here it is spread over frames, between frames of
other requests, and what a frame means depends on the frames before it, in both directions. So the
relation is about the whole connection:

* `State` is what a server has to remember. It has two sides. `ClientSide` is what the frames of
  the client make it: the requests, the settings of the client, the windows that it has opened.
  `ServerSide` is what the frames of the server make it: the responses, what the server has
  acknowledged, reset and sent.
* `Receives limits state piece outcome` says what a frame of the client does: the next client's
  side, with the request that it completes, if any, or a connection error. `limits` are those that
  the server keeps on requests, as in HTTP/1.1.
* `Sends state piece server parts` says which frames a server may send: the next server's side,
  and the parts of responses that the frame shows to the client.

A server reads the octets of the client some time after they have arrived. Until then it knows
its own side, and the client's side as it was. So the rules are made for a server that is behind:

* what the server may send does not become less when a frame of the client arrives,
* whether a frame of the client is a connection error does not depend on what the server has
  sent, and
* a request that arrives does so whatever the server sends later.

`Wandler/Http/H2/Stable.lean` proves these three. They are why some rules are more lenient than
the RFC: see "Where the rules are lenient" at the end of this file.

Header compression (RFC 7541) is an argument, `Compression`.

This file is meant to be read next to the RFC. Each rule begins with the number of its section, and
where it is one sentence of the RFC, it quotes it. What is left out is listed at the end.
`Wandler/Http/H2/ConnectionFacts.lean` proves that the rules of `Receives` have no gap and do not
contradict each other.
-/
module

public import Wandler.Http.H2.Frame
public import Wandler.Http.H2.Message

@[expose] public section

namespace Wandler.H2

/-- Header compression. `IsFieldBlock limit before block fields after`: `block` is an encoding of
`fields` for a receiver whose table is `before`, which may be as large as `limit`, and the table is
`after` once the block is read (RFC 7541).

`Signals lowest before block`: if the table `before` may be larger than `lowest`, the block begins by
making it at most as large. -/
structure Compression where
  Table : Type
  /-- 4.3.1: the table when a connection is established. -/
  initial : Table
  IsFieldBlock : (limit : Nat) → Table → Bytes → List Field → Table → Prop
  Signals : (lowest : Nat) → Table → Bytes → Prop

/-! ## Settings -/

/-- 6.5.2: the settings of one endpoint, with their initial values. -/
structure Settings where
  /-- SETTINGS_HEADER_TABLE_SIZE (0x01). -/
  headerTableSize : Nat := 4096
  /-- SETTINGS_ENABLE_PUSH (0x02). -/
  enablePush : Bool := true
  /-- SETTINGS_MAX_CONCURRENT_STREAMS (0x03): "Initially, there is no limit to this value." -/
  maxConcurrentStreams : Option Nat := none
  /-- SETTINGS_INITIAL_WINDOW_SIZE (0x04). -/
  initialWindowSize : Nat := 65535
  /-- SETTINGS_MAX_FRAME_SIZE (0x05). -/
  maxFrameSize : Nat := 16384
  /-- SETTINGS_MAX_HEADER_LIST_SIZE (0x06): "The initial value of this setting is unlimited." -/
  maxHeaderListSize : Option Nat := none
deriving Repr, DecidableEq

/-- 6.9.1: "A sender MUST NOT allow a flow-control window to exceed 2^31-1 octets." -/
def maxWindow : Int := 2 ^ 31 - 1

/-- 6.5.2: one setting of a SETTINGS frame, or the connection error that its value is. "An endpoint
that receives a SETTINGS frame with any unknown or unsupported identifier MUST ignore that
setting." -/
def Settings.set (settings : Settings) (identifier value : Nat) : Except ErrorCode Settings :=
  match identifier with
  | 0x01 => .ok { settings with headerTableSize := value }
  -- "Any value other than 0 or 1 MUST be treated as a connection error (Section 5.4.1) of type
  -- PROTOCOL_ERROR."
  | 0x02 =>
    if value ≤ 1 then .ok { settings with enablePush := value = 1 } else .error .protocolError
  | 0x03 => .ok { settings with maxConcurrentStreams := some value }
  -- "Values above the maximum flow-control window size of 2^31-1 MUST be treated as a connection
  -- error (Section 5.4.1) of type FLOW_CONTROL_ERROR."
  | 0x04 =>
    if value ≤ 2 ^ 31 - 1 then .ok { settings with initialWindowSize := value }
    else .error .flowControlError
  -- "The value advertised by an endpoint MUST be between this initial value and the maximum
  -- allowed frame size (2^24-1 or 16,777,215 octets), inclusive. Values outside this range MUST
  -- be treated as a connection error (Section 5.4.1) of type PROTOCOL_ERROR."
  | 0x05 =>
    if 2 ^ 14 ≤ value ∧ value ≤ 2 ^ 24 - 1 then .ok { settings with maxFrameSize := value }
    else .error .protocolError
  | 0x06 => .ok { settings with maxHeaderListSize := some value }
  | _ => .ok settings

/-- 6.5: "Each parameter in a SETTINGS frame replaces any existing value for that parameter.
Settings are processed in the order in which they appear". -/
def Settings.setAll (settings : Settings) : List (Nat × Nat) → Except ErrorCode Settings
  | [] => .ok settings
  | (identifier, value) :: rest =>
    match settings.set identifier value with
    | .ok next => next.setAll rest
    | .error code => .error code

/-- The settings of Wandler's server are the initial ones: it announces none. So a client may send
frames of 16384 octets, open any number of streams, and use a header table of 4096 octets. -/
def serverSettings : Settings := {}

/-! ## Field blocks -/

/-- 4.3: "Field blocks MUST be transmitted as a contiguous sequence of frames … This allows a field
block to be logically equivalent to a single frame." What is received or sent, with a HEADERS frame
and the CONTINUATION frames after it as one piece. -/
inductive Piece where
  | block (stream : Nat) (endStream : Bool) (block : Bytes)
  | frame (frame : Frame)
deriving Repr, DecidableEq

/-- 4.3: a field block that END_HEADERS has not ended yet. -/
structure Unfinished where
  stream : Nat
  endStream : Bool
  fragments : Bytes
deriving Repr, DecidableEq

/-- 4.3, 6.2, 6.10: what a frame adds to the frames before it: a piece, or more of an unfinished
field block, or a connection error. -/
def assemble (unfinished : Option Unfinished) (frame : Frame) :
    Except ErrorCode (Option Unfinished × Option Piece) :=
  match unfinished, frame with
  -- 6.2: "When set, the END_HEADERS flag indicates that this frame contains an entire field
  -- block".
  | none, .headers stream endStream true _ fragment _ =>
    .ok (none, some (.block stream endStream fragment))
  | none, .headers stream endStream false _ fragment _ =>
    .ok (some ⟨stream, endStream, fragment⟩, none)
  -- 6.10: "A CONTINUATION frame MUST be preceded by a HEADERS, PUSH_PROMISE or CONTINUATION frame
  -- without the END_HEADERS flag set. A recipient that observes violation of this rule MUST
  -- respond with a connection error (Section 5.4.1) of type PROTOCOL_ERROR."
  | none, .continuation .. => .error .protocolError
  | none, other => .ok (none, some (.frame other))
  | some block, .continuation stream endHeaders fragment =>
    if stream = block.stream then
      if endHeaders then
        .ok (none, some (.block block.stream block.endStream (block.fragments ++ fragment)))
      else .ok (some { block with fragments := block.fragments ++ fragment }, none)
    else .error .protocolError
  -- 6.2: "A HEADERS frame without the END_HEADERS flag set MUST be followed by a CONTINUATION
  -- frame for the same stream. A receiver MUST treat the receipt of any other type of frame or a
  -- frame on a different stream as a connection error (Section 5.4.1) of type PROTOCOL_ERROR."
  -- 5.5: "extension frames that appear in the middle of a field block (Section 4.3) are not
  -- permitted".
  | some _, _ => .error .protocolError

/-! ## Streams -/

/-- 8.1: how far the request of a stream is. -/
inductive RequestState where
  /-- The header section has arrived, and the client has not sent END_STREAM. -/
  | started (fields : List Field) (content : Bytes)
  /-- END_STREAM has arrived, and with it the request. `method` is its method: the response to a
  request with the method HEAD has no content (8.1.1). -/
  | ended (method : Bytes)
  /-- What has arrived is no request that Wandler serves, whatever follows. The server may answer it
  (8.1.1). -/
  | refused
  /-- 5.4.2, 6.4: a stream error, or RST_STREAM of the client, before the request had arrived. It
  does not arrive. -/
  | failed
deriving Repr, DecidableEq

/-- The request of the stream has arrived, as a request or as a message that Wandler refuses. -/
def RequestState.Arrived : RequestState → Prop
  | .ended _ | .refused => True
  | .started .. | .failed => False

instance : (request : RequestState) → Decidable request.Arrived
  | .ended _ | .refused => .isTrue trivial
  | .started .. | .failed => .isFalse id

/-- The state of a stream whose message has ended: with a request, or with a message that is no
request that Wandler serves. -/
def RequestState.arrived : Except Refusal Request → RequestState
  | .ok request => .ended request.method
  | .error _ => .refused

/-- The method of the request that has arrived. A message that Wandler refuses has none. -/
def RequestState.method : RequestState → Bytes
  | .ended method => method
  | _ => []

/-- The message is a request that has arrived. -/
def RequestState.Served : RequestState → Prop
  | .ended _ => True
  | .started .. | .refused | .failed => False

instance : (request : RequestState) → Decidable request.Served
  | .ended _ => .isTrue trivial
  | .started .. | .refused | .failed => .isFalse id

/-- 8.1: how far the response of a stream is. -/
inductive ResponseState where
  /-- The header section of the response has not left. -/
  | none
  /-- The header section has left, and the server has not sent END_STREAM. -/
  | started (fields : List Field) (content : Bytes)
  /-- END_STREAM has left, and with it the response. -/
  | ended
deriving Repr, DecidableEq

/-! ## The connection -/

/-- What the frames of the client have made of a connection. No frame of the server changes it. -/
structure ClientSide (Table : Type) where
  /-- 3.4: the client's first frame, a SETTINGS frame, has arrived. -/
  started : Bool := false
  /-- 4.3.1: the table for the field blocks of the client. -/
  decoder : Table
  /-- 5.1.1: the greatest identifier of a stream that the client has opened. The streams of the
  client above it are idle. -/
  lastStream : Nat := 0
  /-- 8.1: the request of every stream that the client has opened. A stream stays here when it is
  closed: what a frame of the client on it means does not depend on what the server has sent. -/
  requests : Nat → Option RequestState := fun _ => none
  /-- RFC 9110, 10.1.1: the streams that the client has opened with `expect: 100-continue` and
  without END_STREAM, so that it may wait for 100 Continue. A stream stays here whatever follows on
  it: a server that is behind does not know yet what has followed. -/
  expecting : List Nat := []
  /-- 6.5: the settings of the client after each of its SETTINGS frames, the oldest first. -/
  settings : List Settings := []
  /-- 6.9.1: the sum of the increments of the client's WINDOW_UPDATE frames for the connection. -/
  credit : Nat := 0
  /-- 6.9.1: the same for each stream. -/
  streamCredit : Nat → Nat := fun _ => 0
  /-- 6.9.1: how many octets of DATA frames the client has sent on each stream, and on the
  connection, which is the stream 0. A frame that is too large (4.2) is not counted, so the server may
  let the client send a little less than the RFC allows (`Sends.windowUpdate`). -/
  received : Nat → Nat := fun _ => 0
  /-- 6.7: the opaque data of the PING frames of the client, the oldest first. -/
  pings : List Bytes := []
  /-- 8.1: the streams whose message the server refuses before it has ended, because it is too long
  (`Receives.opensTooLong`, `Receives.contentTooLong`). The client has made no error and may still be
  sending, so the server may ask it to stop without an error (`Sends.reset`). A stream stays here
  whatever follows on it. -/
  early : List Nat := []

/-- What the frames of the server have made of a connection. No frame of the client changes it. -/
structure ServerSide (Table : Type) where
  /-- 3.4: the server's first frame, a SETTINGS frame, has left. -/
  started : Bool := false
  /-- 4.3.1: the table for the field blocks of the server. -/
  encoder : Table
  /-- 6.5.3: how many SETTINGS frames of the client the server has acknowledged. -/
  acknowledged : Nat := 0
  /-- 4.3.1: the smallest SETTINGS_HEADER_TABLE_SIZE of the client that has bound the server since its
  last field block. Of several values in one SETTINGS frame, only the last binds the server. -/
  lowestTable : Nat := 4096
  /-- 8.1: the response of every stream. -/
  responses : Nat → ResponseState := fun _ => .none
  /-- 8.7: the greatest stream whose response has begun to leave. -/
  lastResponse : Nat := 0
  /-- 8.1: the streams on which the server has sent 100 Continue. -/
  continued : List Nat := []
  /-- 6.9.1: how many octets of DATA frames the server has sent on the connection. -/
  sent : Nat := 0
  /-- 6.9.1: the same for each stream. -/
  streamSent : Nat → Nat := fun _ => 0
  /-- 6.9.1: the sums of the increments of the server's WINDOW_UPDATE frames, for each stream, and for
  the connection, which is the stream 0. -/
  granted : Nat → Nat := fun _ => 0
  /-- 6.7: the opaque data of the PING frames that the server has answered. -/
  answered : List Bytes := []
  /-- 5.1: the streams that the server has reset. -/
  reset : List Nat := []
  /-- 6.8: the last stream of the latest GOAWAY frame of the server. -/
  goaway : Option Nat := none

/-- What a server remembers of a connection. -/
structure State (Table : Type) where
  client : ClientSide Table
  server : ServerSide Table

variable {Table : Type}

/-- 3.4, 4.3.1, 6.9.2: a connection that is established. -/
def State.initial (hpack : Compression) : State hpack.Table :=
  ⟨{ decoder := hpack.initial }, { encoder := hpack.initial }⟩

def ClientSide.setRequest (client : ClientSide Table) (stream : Nat) (request : RequestState) :
    ClientSide Table :=
  { client with
    requests := fun other => if other = stream then some request else client.requests other }

def ServerSide.setResponse (server : ServerSide Table) (stream : Nat)
    (response : ResponseState) : ServerSide Table :=
  { server with
    responses := fun other => if other = stream then response else server.responses other
    lastResponse := max server.lastResponse stream }

/-- 6.1, 6.9.1: "The entire DATA frame payload is included in flow control, including the Pad
Length and Padding fields if present." -/
def dataLength (data : Bytes) (padding : Option Bytes) : Nat :=
  data.length + match padding with
    | none => 0
    | some padding => 1 + padding.length

/-- 6.9.1: a DATA frame on the stream whose payload has `length` octets has arrived. It counts for the
window of the stream and for that of the connection, also if its content is discarded. 6.9: "A
receiver that receives a flow-controlled frame MUST always account for its contribution against the
connection flow-control window". -/
def ClientSide.takes (client : ClientSide Table) (stream length : Nat) : ClientSide Table :=
  { client with
    received := fun other =>
      if other = 0 ∨ other = stream then client.received other + length
      else client.received other }

/-- 5.1.1: "Streams initiated by a client MUST use odd-numbered stream identifiers; those initiated
by the server MUST use even-numbered stream identifiers." -/
def byClient (stream : Nat) : Prop := stream % 2 = 1

instance (stream : Nat) : Decidable (byClient stream) := by unfold byClient; infer_instance

/-- 5.1: "All streams start in the "idle" state." A stream is idle if it is one of the server,
which does not push, or one of the client that the client has not opened, nor one above it
(5.1.1). Every other stream is open or closed. -/
def ClientSide.Idle (client : ClientSide Table) (stream : Nat) : Prop :=
  ¬ byClient stream ∨ client.lastStream < stream

instance (client : ClientSide Table) (stream : Nat) : Decidable (client.Idle stream) := by
  unfold ClientSide.Idle; infer_instance

/-- 6.5.3: the settings of the client that bind the server: those of the last SETTINGS frame that
the server has acknowledged. "Upon receiving a SETTINGS frame with the ACK flag set, the sender of
the altered settings can rely on the values from the oldest unacknowledged SETTINGS frame having
been applied." Before the first acknowledgement they are the initial ones. -/
def State.peer (state : State Table) : Settings :=
  match state.server.acknowledged with
  | 0 => {}
  | count + 1 => state.client.settings.getD count {}

/-- 6.9.1: how many octets of DATA the server may still send on the connection. "The connection
flow-control window is also 65,535 octets." -/
def State.window (state : State Table) : Int :=
  65535 + state.client.credit - state.server.sent

/-- 6.9.1, 6.9.2: how many octets of DATA the server may still send on a stream. The initial size
is the client's SETTINGS_INITIAL_WINDOW_SIZE, so a change of that setting changes the windows of
all streams by the difference: "A change to SETTINGS_INITIAL_WINDOW_SIZE can cause the available
space in a flow-control window to become negative." -/
def State.streamWindow (state : State Table) (stream : Nat) : Int :=
  state.peer.initialWindowSize + state.client.streamCredit stream - state.server.streamSent stream

/-- The streams that the server no longer answers: those that it has reset (5.1), and those above
the last stream of a GOAWAY frame that it has sent. 6.8: "Once the GOAWAY is sent, the sender will
ignore frames sent on streams initiated by the receiver if the stream has an identifier higher than
the included last stream identifier." -/
def ServerSide.Ignores (server : ServerSide Table) (stream : Nat) : Prop :=
  stream ∈ server.reset ∨ ∃ last, server.goaway = some last ∧ last < stream

instance (goaway : Option Nat) (stream : Nat) :
    Decidable (∃ last, goaway = some last ∧ last < stream) :=
  match goaway with
  | none => .isFalse (by rintro ⟨_, h, _⟩; cases h)
  | some last =>
    if below : last < stream then .isTrue ⟨last, rfl, below⟩
    else .isFalse (by rintro ⟨_, same, isBelow⟩; cases same; exact below isBelow)

instance (server : ServerSide Table) (stream : Nat) : Decidable (server.Ignores stream) := by
  unfold ServerSide.Ignores; infer_instance

/-- The request that a piece completes on a stream arrives, or the reason to refuse what has
arrived there, unless the server has said that it does not answer the stream. -/
def ServerSide.hears (server : ServerSide Table) (stream : Nat)
    (request : Except Refusal Request) : Option (Nat × Except Refusal Request) :=
  if server.Ignores stream then none else some (stream, request)

/-! ## What the client's frames do -/

/-- What a piece from the client does. -/
inductive Outcome (Table : Type) where
  /-- The connection goes on, with this client's side. `arrived` is the stream whose request this
  piece completes, with the request, or with the reason if what has arrived on the stream is no
  request that Wandler serves. -/
  | next (client : ClientSide Table) (arrived : Option (Nat × Except Refusal Request))
  /-- 5.4.1: a connection error. Nothing after it is read. -/
  | error (code : ErrorCode)

variable (limits : Limits) (hpack : Compression)

/-- What a header section and content are for a server with the limits `limits`, once the message
has ended: a request that Wandler serves, or the reason to refuse it. A message that is too long
gets that reason also if it is malformed (8.1.1), because the server need not keep it to find out.
What is not too long and no request that Wandler serves (`Supported`) is `.malformed`. -/
def Arrives (fields : List Field) (content : Bytes) : Except Refusal Request → Prop
  | .ok request => IsRequest fields content request ∧ Supported limits fields request
  | .error .headTooLong => limits.head < Hpack.listSize fields
  | .error .bodyTooLong => Hpack.listSize fields ≤ limits.head ∧ limits.body < content.length
  | .error .malformed =>
    Hpack.listSize fields ≤ limits.head ∧ content.length ≤ limits.body ∧
      ∀ request, ¬ (IsRequest fields content request ∧ Supported limits fields request)

/-- What a message is that ends with the trailer section `trailer`, where `arrived` is what it is
without one.

The trailer section has the limit of the header section, by itself: SETTINGS_MAX_HEADER_LIST_SIZE is
"the maximum field section size that the sender is prepared to accept" (6.5.2), of each section. If
it is too long, the reason is that of a header section that is: "A server that receives a larger
field block than it is willing to handle can send an HTTP 431 (Request Header Fields Too Large)
status code" (10.5.1). If the fields are no trailer section, the message is malformed (8.1). Else
they are dropped. -/
def withTrailer (trailer : List Field) (arrived : Except Refusal Request) :
    Except Refusal Request :=
  if limits.head < Hpack.listSize trailer then .error .headTooLong
  else if IsTrailerSection trailer then arrived
  else .error .malformed

/-- What a piece from the client does to a connection. It changes the client's side only. The
server's side is read in one place: a request that is complete arrives unless the server has
reset its stream, or has sent a GOAWAY frame with a last stream below it (`ServerSide.hears`).

A field block is decoded first, whatever its stream: "An endpoint receiving HEADERS, PUSH_PROMISE,
or CONTINUATION frames needs to reassemble field blocks and perform decompression even if the
frames are to be discarded" (4.3). -/
inductive Receives : State hpack.Table → Piece → Outcome hpack.Table → Prop
  -- The preface
  /-- 3.4: the client's preface "MUST be followed by a SETTINGS frame", and "Clients and servers
  MUST treat an invalid connection preface as a connection error (Section 5.4.1) of type
  PROTOCOL_ERROR." -/
  | noSettingsFirst {state : State hpack.Table} {piece : Piece} :
      state.client.started = false → (∀ settings, piece ≠ .frame (.settings settings)) →
      Receives state piece (.error .protocolError)
  -- Field blocks
  /-- 4.3: "A decoding error in a field block MUST be treated as a connection error
  (Section 5.4.1) of type COMPRESSION_ERROR." -/
  | notDecoded {state : State hpack.Table} {stream : Nat} {endStream : Bool} {block : Bytes} :
      state.client.started = true →
      (∀ fields table,
        ¬ hpack.IsFieldBlock serverSettings.headerTableSize state.client.decoder block fields
          table) →
      Receives state (.block stream endStream block) (.error .compressionError)
  /-- 5.1: "If this stream is initiated by the server, as described in Section 5.1.1, then
  receiving a HEADERS frame MUST also be treated as a connection error (Section 5.4.1) of type
  PROTOCOL_ERROR." -/
  | headersOnServerStream {state : State hpack.Table} {stream : Nat} {endStream : Bool}
      {block : Bytes} {fields : List Field} {decoder : hpack.Table} :
      state.client.started = true →
      hpack.IsFieldBlock serverSettings.headerTableSize state.client.decoder block fields decoder →
      ¬ byClient stream →
      Receives state (.block stream endStream block) (.error .protocolError)
  /-- 5.1.1: "The identifier of a newly established stream MUST be numerically greater than all
  streams that the initiating endpoint has opened or reserved. … An endpoint that receives an
  unexpected stream identifier MUST respond with a connection error (Section 5.4.1) of type
  PROTOCOL_ERROR." This is a HEADERS frame on a stream that the client has skipped. -/
  | headersOnSkipped {state : State hpack.Table} {stream : Nat} {endStream : Bool}
      {block : Bytes} {fields : List Field} {decoder : hpack.Table} :
      state.client.started = true →
      hpack.IsFieldBlock serverSettings.headerTableSize state.client.decoder block fields decoder →
      ¬ state.client.Idle stream → state.client.requests stream = none →
      Receives state (.block stream endStream block) (.error .protocolError)
  /-- 5.1, 5.1.1, 8.1: a HEADERS frame opens a stream: "A request starts with the HEADERS frame
  that puts the stream into the "open" state." Content may follow, and the client may wait for
  100 Continue before it sends it (`Sends.interim`). The header section is within the limits. -/
  | opens {state : State hpack.Table} {stream : Nat} {block : Bytes} {fields : List Field}
      {decoder : hpack.Table} :
      state.client.started = true →
      hpack.IsFieldBlock serverSettings.headerTableSize state.client.decoder block fields decoder →
      byClient stream → state.client.lastStream < stream →
      Hpack.listSize fields ≤ limits.head →
      Receives state (.block stream false block)
        (.next
          ({ state.client with
              decoder
              lastStream := stream
              expecting :=
                if ExpectsContinue fields then stream :: state.client.expecting
                else state.client.expecting }.setRequest stream
            (.started fields []))
          none)
  /-- 10.5.1: "A server that receives a larger field block than it is willing to handle can send an
  HTTP 431 (Request Header Fields Too Large) status code … The field block MUST be processed to
  ensure a consistent connection state". The message is refused before it ends, so the server may
  answer now. 8.1: "A server can send a complete response prior to the client sending an entire
  request if the response does not depend on any portion of the request that has not been sent and
  received." What the client still sends on the stream is discarded. -/
  | opensTooLong {state : State hpack.Table} {stream : Nat} {block : Bytes} {fields : List Field}
      {decoder : hpack.Table} :
      state.client.started = true →
      hpack.IsFieldBlock serverSettings.headerTableSize state.client.decoder block fields decoder →
      byClient stream → state.client.lastStream < stream →
      limits.head < Hpack.listSize fields →
      Receives state (.block stream false block)
        (.next
          ({ state.client with
              decoder, lastStream := stream, early := stream :: state.client.early }.setRequest
            stream .refused)
          (state.server.hears stream (.error .headTooLong)))
  /-- 5.1, 8.1: the same with END_STREAM: "The same HEADERS frame can also cause a stream to
  immediately become "half-closed"." The request has no content. If the fields are no request
  that Wandler serves, the message is refused. -/
  | opensAndEnds {state : State hpack.Table} {stream : Nat} {block : Bytes}
      {fields : List Field} {decoder : hpack.Table} {request : Except Refusal Request} :
      state.client.started = true →
      hpack.IsFieldBlock serverSettings.headerTableSize state.client.decoder block fields decoder →
      byClient stream → state.client.lastStream < stream →
      Arrives limits fields [] request →
      Receives state (.block stream true block)
        (.next
          ({ state.client with decoder, lastStream := stream }.setRequest stream
            (.arrived request))
          (state.server.hears stream request))
  /-- 8.1: a trailer section ends the request: "optionally, one HEADERS frame (followed by zero or
  more CONTINUATION frames) containing the trailer section". Its fields are dropped. The message
  is refused if they are no trailer section, or if the fields and the content are no request that
  Wandler serves. -/
  | trailers {state : State hpack.Table} {stream : Nat} {block : Bytes}
      {fields trailer : List Field} {content : Bytes} {decoder : hpack.Table}
      {request : Except Refusal Request} :
      state.client.started = true →
      hpack.IsFieldBlock serverSettings.headerTableSize state.client.decoder block trailer
        decoder →
      ¬ state.client.Idle stream →
      state.client.requests stream = some (.started fields content) →
      Arrives limits fields content request →
      Receives state (.block stream true block)
        (.next
          ({ state.client with decoder }.setRequest stream
            (.arrived (withTrailer limits trailer request)))
          (state.server.hears stream (withTrailer limits trailer request)))
  /-- 8.1: "An endpoint that receives a HEADERS frame without the END_STREAM flag set after
  receiving the HEADERS frame that opens a request … MUST treat the corresponding request or
  response as malformed (Section 8.1.1)." -/
  | secondHeaders {state : State hpack.Table} {stream : Nat} {block : Bytes}
      {fields trailer : List Field} {content : Bytes} {decoder : hpack.Table} :
      state.client.started = true →
      hpack.IsFieldBlock serverSettings.headerTableSize state.client.decoder block trailer
        decoder →
      ¬ state.client.Idle stream →
      state.client.requests stream = some (.started fields content) →
      Receives state (.block stream false block)
        (.next ({ state.client with decoder }.setRequest stream .refused)
          (state.server.hears stream (.error .malformed)))
  /-- 5.1: "If an endpoint receives additional frames, other than WINDOW_UPDATE, PRIORITY, or
  RST_STREAM, for a stream that is in this state, it MUST respond with a stream error
  (Section 5.4.2) of type STREAM_CLOSED." The message of the stream has ended, or the stream has
  failed, so this changes nothing but the table. It is so also when the response has ended: see
  "Where the rules are lenient". -/
  | headersAfterEnd {state : State hpack.Table} {stream : Nat} {endStream : Bool}
      {block : Bytes} {fields : List Field} {decoder : hpack.Table} {request : RequestState} :
      state.client.started = true →
      hpack.IsFieldBlock serverSettings.headerTableSize state.client.decoder block fields decoder →
      ¬ state.client.Idle stream →
      state.client.requests stream = some request →
      (∀ fields content, request ≠ .started fields content) →
      Receives state (.block stream endStream block) (.next { state.client with decoder } none)
  -- DATA
  /-- 5.1: "Receiving any frame other than HEADERS or PRIORITY on a stream in this state MUST be
  treated as a connection error (Section 5.4.1) of type PROTOCOL_ERROR." -/
  | dataOnIdle {state : State hpack.Table} {stream : Nat} {endStream : Bool} {data : Bytes}
      {padding : Option Bytes} :
      state.client.started = true → state.client.Idle stream →
      Receives state (.frame (.data stream endStream data padding)) (.error .protocolError)
  /-- 6.1: "If a DATA frame is received whose stream is not in the "open" or "half-closed (local)"
  state, the recipient MUST respond with a stream error (Section 5.4.2) of type STREAM_CLOSED."
  The message of the stream has ended, or the stream has failed or was skipped: the frame is
  discarded. -/
  | dataDiscarded {state : State hpack.Table} {stream : Nat} {endStream : Bool} {data : Bytes}
      {padding : Option Bytes} :
      state.client.started = true → ¬ state.client.Idle stream →
      (∀ fields content, state.client.requests stream ≠ some (.started fields content)) →
      Receives state (.frame (.data stream endStream data padding))
        (.next (state.client.takes stream (dataLength data padding)) none)
  /-- 6.1, 8.1: "zero or more DATA frames containing the message content". It is within the limits
  so far. -/
  | content {state : State hpack.Table} {stream : Nat} {data : Bytes}
      {padding : Option Bytes} {fields : List Field} {content : Bytes} :
      state.client.started = true → ¬ state.client.Idle stream →
      state.client.requests stream = some (.started fields content) →
      (content ++ data).length ≤ limits.body →
      Receives state (.frame (.data stream false data padding))
        (.next
          ((state.client.takes stream (dataLength data padding)).setRequest stream
            (.started fields (content ++ data)))
          none)
  /-- RFC 9110, 15.5.14: "The 413 (Content Too Large) status code indicates that the server is
  refusing to process a request because the request content is larger than the server is willing or
  able to process." The message is refused before it ends, as in `opensTooLong`. -/
  | contentTooLong {state : State hpack.Table} {stream : Nat} {data : Bytes}
      {padding : Option Bytes} {fields : List Field} {content : Bytes} :
      state.client.started = true → ¬ state.client.Idle stream →
      state.client.requests stream = some (.started fields content) →
      limits.body < (content ++ data).length →
      Receives state (.frame (.data stream false data padding))
        (.next
          ({ state.client.takes stream (dataLength data padding) with
              early := stream :: state.client.early }.setRequest stream .refused)
          (state.server.hears stream (.error .bodyTooLong)))
  /-- 8.1: "The request ends with a frame with the END_STREAM flag set". If the fields and the
  content are no request that Wandler serves, the message is refused. -/
  | lastContent {state : State hpack.Table} {stream : Nat} {data : Bytes}
      {padding : Option Bytes} {fields : List Field} {content : Bytes}
      {request : Except Refusal Request} :
      state.client.started = true → ¬ state.client.Idle stream →
      state.client.requests stream = some (.started fields content) →
      Arrives limits fields (content ++ data) request →
      Receives state (.frame (.data stream true data padding))
        (.next
          ((state.client.takes stream (dataLength data padding)).setRequest stream
            (.arrived request))
          (state.server.hears stream request))
  -- RST_STREAM
  /-- 6.4: "If a RST_STREAM frame identifying an idle stream is received, the recipient MUST treat
  this as a connection error (Section 5.4.1) of type PROTOCOL_ERROR." -/
  | resetIdle {state : State hpack.Table} {stream code : Nat} :
      state.client.started = true → state.client.Idle stream →
      Receives state (.frame (.rstStream stream code)) (.error .protocolError)
  /-- 6.4: "The RST_STREAM frame fully terminates the referenced stream". A request that has not
  arrived does not arrive. -/
  | resetBeforeEnd {state : State hpack.Table} {stream code : Nat} {fields : List Field}
      {content : Bytes} :
      state.client.started = true → ¬ state.client.Idle stream →
      state.client.requests stream = some (.started fields content) →
      Receives state (.frame (.rstStream stream code))
        (.next (state.client.setRequest stream .failed) none)
  /-- 6.4: a request that has arrived has arrived. The server may still answer it: see "Where the
  rules are lenient". -/
  | resetAfterEnd {state : State hpack.Table} {stream code : Nat} :
      state.client.started = true → ¬ state.client.Idle stream →
      (∀ fields content, state.client.requests stream ≠ some (.started fields content)) →
      Receives state (.frame (.rstStream stream code)) (.next state.client none)
  -- SETTINGS
  /-- 6.5.2: a value that is not allowed. -/
  | badSettings {state : State hpack.Table} {settings : List (Nat × Nat)} {code : ErrorCode} :
      (state.client.settings.getLastD {}).setAll settings = .error code →
      Receives state (.frame (.settings settings)) (.error code)
  /-- 6.5: the settings of the client change. They bind the server when it acknowledges them
  (6.5.3, `State.peer`). -/
  | settings {state : State hpack.Table} {settings : List (Nat × Nat)} {next : Settings} :
      (state.client.settings.getLastD {}).setAll settings = .ok next →
      Receives state (.frame (.settings settings))
        (.next { state.client with started := true, settings := state.client.settings ++ [next] }
          none)
  /-- 6.5.3: the client acknowledges settings of the server. They change nothing of these
  rules. -/
  | settingsAck {state : State hpack.Table} :
      state.client.started = true →
      Receives state (.frame .settingsAck) (.next state.client none)
  -- PUSH_PROMISE, PING, GOAWAY
  /-- 8.4: "A client cannot push. Thus, servers MUST treat the receipt of a PUSH_PROMISE frame as a
  connection error (Section 5.4.1) of type PROTOCOL_ERROR." -/
  | pushPromise {state : State hpack.Table} {stream promised : Nat} {endHeaders : Bool}
      {fragment : Bytes} {padding : Option Bytes} :
      state.client.started = true →
      Receives state (.frame (.pushPromise stream endHeaders promised fragment padding))
        (.error .protocolError)
  /-- 6.7: "Receivers of a PING frame that does not include an ACK flag MUST send a PING frame with
  the ACK flag set in response, with an identical frame payload." -/
  | ping {state : State hpack.Table} {data : Bytes} :
      state.client.started = true →
      Receives state (.frame (.ping false data))
        (.next { state.client with pings := state.client.pings ++ [data] } none)
  /-- 6.7: an answer to a PING frame of the server. -/
  | pingAck {state : State hpack.Table} {data : Bytes} :
      state.client.started = true →
      Receives state (.frame (.ping true data)) (.next state.client none)
  /-- 6.8: the client will open no more streams. Those that are open go on. -/
  | goaway {state : State hpack.Table} {lastStream code : Nat} {debug : Bytes} :
      state.client.started = true →
      Receives state (.frame (.goaway lastStream code debug)) (.next state.client none)
  -- WINDOW_UPDATE
  /-- 6.9.1: "A sender that receives a WINDOW_UPDATE frame updates the corresponding window by the
  amount specified in the frame." Stream 0 is the connection. -/
  | connectionWindow {state : State hpack.Table} {increment : Nat} :
      state.client.started = true →
      Receives state (.frame (.windowUpdate 0 increment))
        (.next { state.client with credit := state.client.credit + increment } none)
  /-- 5.1: "Receiving any frame other than HEADERS or PRIORITY on a stream in this state MUST be
  treated as a connection error (Section 5.4.1) of type PROTOCOL_ERROR." -/
  | windowOnIdle {state : State hpack.Table} {stream increment : Nat} :
      state.client.started = true → stream ≠ 0 → state.client.Idle stream →
      Receives state (.frame (.windowUpdate stream increment)) (.error .protocolError)
  /-- 6.9.1: the window of a stream. 6.9: "a receiver could receive a WINDOW_UPDATE frame on a
  stream in a "half-closed (remote)" or "closed" state. A receiver MUST NOT treat this as an
  error". -/
  | streamWindow {state : State hpack.Table} {stream increment : Nat} :
      state.client.started = true → stream ≠ 0 → ¬ state.client.Idle stream →
      Receives state (.frame (.windowUpdate stream increment))
        (.next
          { state.client with
            streamCredit := fun other =>
              if other = stream then state.client.streamCredit other + increment
              else state.client.streamCredit other }
          none)
  -- Frames without an effect
  /-- 5.3.2, 6.3: "Sending or receiving a PRIORITY frame does not affect the state of any stream".
  The priority is deprecated, and Wandler ignores it. -/
  | priority {state : State hpack.Table} {stream : Nat} {priority : Priority} :
      state.client.started = true →
      Receives state (.frame (.priority stream priority)) (.next state.client none)
  /-- 4.1: "Implementations MUST ignore and discard frames of unknown types." -/
  | unknown {state : State hpack.Table} {type stream : Nat} {payload : Bytes} :
      state.client.started = true →
      Receives state (.frame (.unknown type stream payload)) (.next state.client none)

/-! ## What the server may send -/

/-- What a piece of the server shows to the client of a response. -/
inductive Part where
  /-- The header section has left: the status and the fields of the response. -/
  | head (status : Nat) (fields : List Field)
  /-- Content has left. -/
  | data (content : Bytes)
  /-- END_STREAM has left: the response is complete. -/
  | ended (response : Response)
deriving Repr, DecidableEq

/-- The content of a DATA frame, as a part of the response of the stream. An empty frame shows
nothing. -/
def dataPart (stream : Nat) (data : Bytes) : List (Nat × Part) :=
  if data = [] then [] else [(stream, .data data)]

/-- The server may answer the stream: its request, with the method `method`, has arrived, and the
server has not said that it does not answer the stream.

The RFC lets a server answer before the request has ended (8.1). Wandler's server does so only where
it refuses a message that is too long: a handler is called with the whole request. -/
structure State.Answers (state : State Table) (stream : Nat) (method : Bytes) : Prop where
  opened : ¬ state.client.Idle stream
  arrived : ∃ request, state.client.requests stream = some request ∧ request.Arrived ∧
    request.method = method
  heard : ¬ state.server.Ignores stream

/-- 8.1: the client has made no error with its message on the stream: the server has refused the message
before it ended, or the message is a request that has arrived. -/
def State.Blameless (state : State Table) (stream : Nat) : Prop :=
  stream ∈ state.client.early ∨
    ∃ request, state.client.requests stream = some request ∧ request.Served

instance (state : State Table) (stream : Nat) : Decidable (state.Blameless stream) := by
  unfold State.Blameless
  cases state.client.requests stream with
  | none => exact decidable_of_iff (stream ∈ state.client.early) (by simp)
  | some request => exact decidable_of_iff (stream ∈ state.client.early ∨ request.Served) (by simp)

/-- The server may send 100 Continue on the stream. RFC 9110, 10.1.1: "Upon receiving an HTTP/1.1
(or later) request that has a method, target URI, and complete header section that contains a
100-continue expectation and an indication that request content will follow, an origin server MUST
send either: an immediate response with a final status code … or an immediate 100 (Continue)
response to encourage the client to send the request content."

Content may have arrived already, also with END_STREAM, or the client may have reset the stream: the
server may send 100 Continue all the same. It "MAY omit sending a 100 (Continue) response if it has
already received some or all of the content", so it need not, and if it is behind it cannot tell. -/
structure State.MayContinue (state : State Table) (stream : Nat) : Prop where
  expected : stream ∈ state.client.expecting
  /-- Once is enough. The RFC lets a server send "any number of interim responses" (8.1). -/
  first : stream ∉ state.server.continued
  /-- 8.1: "A response stream starts with zero or more interim responses in HEADERS frames, followed
  by a HEADERS frame containing a final status code." -/
  before : state.server.responses stream = .none
  heard : ¬ state.server.Ignores stream

/-- Which pieces a server may send, and what they do: the next server's side, and the parts of
responses that the piece shows to the client, each with its stream. It changes the server's side
only. Of the client's side it reads what can only grow: that a request has arrived, or the start of
one whose client may wait, a setting, a PING frame or content that has arrived, the windows that the
client has opened.

Wandler's server sends less than the RFC allows: see the end of this file. -/
inductive Sends : State hpack.Table → Piece → ServerSide hpack.Table → List (Nat × Part) → Prop
  /-- 3.4: "The server connection preface consists of a potentially empty SETTINGS frame
  (Section 6.5) that MUST be the first frame the server sends in the HTTP/2 connection." The
  server may announce SETTINGS_MAX_CONCURRENT_STREAMS (0x03) and SETTINGS_MAX_HEADER_LIST_SIZE
  (0x06), here or later. They let it refuse streams and field sections, which it may do anyway,
  and change nothing of what a frame of the client means. -/
  | settings {state : State hpack.Table} {settings : List (Nat × Nat)} :
      (∀ setting ∈ settings, setting.1 = 0x03 ∨ setting.1 = 0x06) →
      Sends state (.frame (.settings settings)) { state.server with started := true } []
  /-- 6.5.3: "Once all values have been processed, the recipient MUST immediately emit a SETTINGS
  frame with the ACK flag set." The oldest SETTINGS frame of the client that the server has not
  acknowledged is acknowledged, and its values bind the server from now on (`State.peer`). 4.3.1:
  its next field block has to respect the smallest table that the client has asked for
  (`ServerSide.lowestTable`), even if the client has made it larger again. -/
  | settingsAck {state : State hpack.Table} :
      state.server.started = true →
      state.server.acknowledged < state.client.settings.length →
      Sends state (.frame .settingsAck)
        { state.server with
          acknowledged := state.server.acknowledged + 1
          lowestTable := min state.server.lowestTable
            (state.client.settings.getD state.server.acknowledged {}).headerTableSize } []
  /-- 8.1: "An interim response consists of a HEADERS frame (which might be followed by zero or more
  CONTINUATION frames) containing the control data and header section of an interim (1xx) HTTP
  response … A HEADERS frame with the END_STREAM flag set that carries an informational status code
  is malformed". It is not the answer to the request, so it shows no part of one, as in HTTP/1.1. -/
  | interim {state : State hpack.Table} {stream : Nat} {block : Bytes} {encoder : hpack.Table} :
      state.server.started = true → state.MayContinue stream →
      hpack.IsFieldBlock state.peer.headerTableSize state.server.encoder block continueSection
        encoder →
      hpack.Signals state.server.lowestTable state.server.encoder block →
      Sends state (.block stream false block)
        { state.server with
          encoder
          lowestTable := state.peer.headerTableSize
          continued := stream :: state.server.continued } []
  /-- 8.1: "one HEADERS frame (followed by zero or more CONTINUATION frames) containing the header
  section". Content follows, and with some content the fields are a response. 4.3.1: the table of
  the encoder is at most as large as the client's SETTINGS_HEADER_TABLE_SIZE. "Once an endpoint
  acknowledges a change to SETTINGS_HEADER_TABLE_SIZE that reduces the maximum below the current size
  of the dynamic table, its HPACK encoder MUST start the next field block with a Dynamic Table Size
  Update instruction that sets the dynamic table to a size that is less than or equal to the reduced
  maximum". -/
  | responseHead {state : State hpack.Table} {stream : Nat} {method block : Bytes}
      {fields : List Field} {encoder : hpack.Table} {content : Bytes} {response : Response} :
      state.server.started = true →
      state.Answers stream method → state.server.responses stream = .none →
      hpack.IsFieldBlock state.peer.headerTableSize state.server.encoder block fields encoder →
      hpack.Signals state.server.lowestTable state.server.encoder block →
      IsResponse method fields content response →
      Sends state (.block stream false block)
        ({ state.server with encoder, lowestTable := state.peer.headerTableSize }.setResponse stream
          (.started fields []))
        [(stream, .head response.status response.fields)]
  /-- 8.1: the same with END_STREAM: a response without content. -/
  | responseWithoutContent {state : State hpack.Table} {stream : Nat} {method block : Bytes}
      {fields : List Field} {encoder : hpack.Table} {response : Response} :
      state.server.started = true →
      state.Answers stream method → state.server.responses stream = .none →
      hpack.IsFieldBlock state.peer.headerTableSize state.server.encoder block fields encoder →
      hpack.Signals state.server.lowestTable state.server.encoder block →
      IsResponse method fields [] response →
      Sends state (.block stream true block)
        ({ state.server with encoder, lowestTable := state.peer.headerTableSize }.setResponse stream
          .ended)
        [(stream, .head response.status response.fields), (stream, .ended response)]
  /-- 6.1, 6.9.1: "The sender MUST NOT send a flow-controlled frame with a length that exceeds the
  space available in either of the flow-control windows advertised by the receiver." "After
  sending a flow-controlled frame, the sender reduces the space available in both windows by the
  length of the transmitted frame." 8.1.1: with the content that has left and some more, the fields
  are still a response. So there is no content in the response to HEAD, and none beyond
  `content-length`. -/
  | content {state : State hpack.Table} {stream : Nat} {method data : Bytes}
      {padding : Option Bytes} {fields : List Field} {content more : Bytes} {response : Response} :
      state.server.started = true →
      state.Answers stream method → state.server.responses stream = .started fields content →
      (dataLength data padding : Int) ≤ state.streamWindow stream →
      (dataLength data padding : Int) ≤ state.window →
      IsResponse method fields (content ++ data ++ more) response →
      Sends state (.frame (.data stream false data padding))
        ({ state.server with
            sent := state.server.sent + dataLength data padding
            streamSent := fun other =>
              if other = stream then state.server.streamSent other + dataLength data padding
              else state.server.streamSent other }.setResponse stream
          (.started fields (content ++ data)))
        (dataPart stream data)
  /-- 8.1: "An HTTP response is complete after the server sends … a frame with the END_STREAM flag
  set". 6.9.1: "Frames with zero length with the END_STREAM flag set (that is, an empty DATA
  frame) MAY be sent if there is no available space in either flow-control window." -/
  | lastContent {state : State hpack.Table} {stream : Nat} {method data : Bytes}
      {padding : Option Bytes} {fields : List Field} {content : Bytes} {response : Response} :
      state.server.started = true →
      state.Answers stream method → state.server.responses stream = .started fields content →
      ((dataLength data padding : Int) ≤ state.streamWindow stream ∧
          (dataLength data padding : Int) ≤ state.window) ∨ dataLength data padding = 0 →
      IsResponse method fields (content ++ data) response →
      Sends state (.frame (.data stream true data padding))
        ({ state.server with
            sent := state.server.sent + dataLength data padding
            streamSent := fun other =>
              if other = stream then state.server.streamSent other + dataLength data padding
              else state.server.streamSent other }.setResponse stream .ended)
        (dataPart stream data ++ [(stream, .ended response)])
  /-- 6.4: "RST_STREAM frames MUST NOT be sent for a stream in the "idle" state." The server does
  not answer the stream any more, and a request that arrives on it later does not arrive
  (`ServerSide.hears`).

  The error code says why, and two codes say that the client has made no error:
  * 8.7: REFUSED_STREAM means "that the stream is being closed prior to any processing having
    occurred", so the server does not say it of a stream whose response has begun.
  * 8.1: "A server can send a complete response prior to the client sending an entire request if the
    response does not depend on any portion of the request that has not been sent and received. When
    this is true, a server MAY request that the client abort transmission of a request without error
    by sending a RST_STREAM with an error code of NO_ERROR after sending a complete response". So the
    server says NO_ERROR only after a complete response, and only if the client has made no error with
    its message (`State.Blameless`): the server has refused it before it ended (`ClientSide.early`),
    or it is a request. A message that is malformed is an error of its stream, also if it got a
    response (8.1.1): after that response NO_ERROR is not allowed. If the request has arrived whole,
    the client has nothing to stop any more. But a server that answers before it has read the end
    cannot know that, and a server that answers a request that is arriving does (`Uploading`).

  Which of the other codes the server sends is not checked: see "Error codes" at the end of this
  file. -/
  | reset {state : State hpack.Table} {stream code : Nat} :
      state.server.started = true → ¬ state.client.Idle stream →
      (code = ErrorCode.refusedStream.toNat → state.server.responses stream = .none) →
      (code = ErrorCode.noError.toNat →
        state.Blameless stream ∧ state.server.responses stream = .ended) →
      Sends state (.frame (.rstStream stream code))
        { state.server with reset := stream :: state.server.reset } []
  /-- 6.7: "An endpoint MUST set this flag in PING responses", which have "an identical frame
  payload". The server has answered fewer PING frames with this data than have arrived. -/
  | pingAck {state : State hpack.Table} {data : Bytes} :
      state.server.started = true →
      state.server.answered.count data < state.client.pings.count data →
      Sends state (.frame (.ping true data))
        { state.server with answered := data :: state.server.answered } []
  /-- 6.8: "Endpoints MUST NOT increase the value they send in the last stream identifier". The
  server does not answer the streams above the last stream any more: it has said that it does not
  process them (8.7: "Requests on streams with higher numbers are therefore guaranteed to be safe to
  retry"). So no response has begun on any of them. -/
  | goaway {state : State hpack.Table} {lastStream code : Nat} {debug : Bytes} :
      state.server.started = true → (∀ before ∈ state.server.goaway, lastStream ≤ before) →
      state.server.lastResponse ≤ lastStream →
      Sends state (.frame (.goaway lastStream code debug))
        { state.server with goaway := some lastStream } []
  /-- 6.9: the server lets the client send more content. 5.1: not on an idle stream. 6.9.1: "A sender
  MUST NOT allow a flow-control window to exceed 2^31-1 octets." So the window is at most as large
  when the client has the frame: it starts with 65535 octets, and the client has sent at least what
  has arrived. -/
  | windowUpdate {state : State hpack.Table} {stream increment : Nat} :
      state.server.started = true → stream = 0 ∨ ¬ state.client.Idle stream →
      (serverSettings.initialWindowSize + state.server.granted stream + increment : Int) ≤
        maxWindow + state.client.received stream →
      Sends state (.frame (.windowUpdate stream increment))
        { state.server with
          granted := fun other =>
            if other = stream then state.server.granted other + increment
            else state.server.granted other } []

/-- 4.2: "The size of a frame payload is limited by the maximum size that a receiver advertises in
the SETTINGS_MAX_FRAME_SIZE setting." 6: the frame has octets (`Frame.Sendable`). -/
def MaySend (state : State Table) (frame : Frame) : Prop :=
  frame.Sendable ∧ frame.payloadLength ≤ state.peer.maxFrameSize

/-! ## Where the rules are lenient

A server learns of a frame of the client some time after its octets have arrived. These rules
are about the octets, so they cannot ask of the server what it can only do once it has read the
frame. In five places they allow more than the RFC:

* 6.4: "After receiving a RST_STREAM on a stream, the receiver MUST NOT send additional frames for
  that stream". Here a request that has arrived may be answered, whatever arrives after it
  (`Receives.resetAfterEnd`), and so may a client that waits for 100 Continue
  (`State.MayContinue`).
* 6.9.1: "If a sender receives a WINDOW_UPDATE that causes a flow-control window to exceed this
  maximum, it MUST terminate either the stream or the connection". Here the window grows
  (`Receives.connectionWindow`, `Receives.streamWindow`). Whether it exceeds the maximum depends on
  how much the server has sent.
* 5.1: "an endpoint that receives any frames after receiving a frame with the END_STREAM flag set
  MUST treat that as a connection error". Here such a frame is discarded
  (`Receives.headersAfterEnd`, `Receives.dataDiscarded`). Whether the stream is closed or
  half-closed depends on whether the response has ended.
* 8.7: "If frames that are on a stream are passed to the application layer for any stream, then
  REFUSED_STREAM MUST NOT be used for that stream, and a GOAWAY frame MUST include a stream identifier
  that is greater than or equal to the given stream identifier." Here this is so once a response has
  begun (`Sends.reset`, `Sends.goaway`). Before that, a request that has arrived may be refused: it may
  have arrived while the server refused the stream. So these rules also let a server give a request to
  a handler and then say that it has not processed it. A client sends such a request again, whatever
  its method is, and it may be processed twice. The octets do not show whether a handler was called.
* 8.1: "A server can send a complete response prior to the client sending an entire request", and may
  then send RST_STREAM with NO_ERROR. Here it may do so also if the entire request has arrived
  (`Sends.reset`, `State.Blameless`): the server may not have read the end when it answers. The client
  then has the whole response, and has nothing left to send.

A server can still do what the RFC says, once it has read the frame: it may always stop sending on
a stream, reset it, or send GOAWAY and close the connection.

## Error codes

An error code is checked where a client acts on it:

* REFUSED_STREAM in RST_STREAM, and the last stream of GOAWAY: the client may send the request
  again (8.7), so the server has not begun to answer it (`Sends.reset`, `Sends.goaway`).
* NO_ERROR in RST_STREAM: the client stops sending a request, and takes the response for the answer
  (8.1). So the client has made no error with the message, and the server has sent the whole
  response (`Sends.reset`).

The other codes name an error of the client, and a client does not act on which one it is. The
rules do not check them: neither that the client has made the error that a RST_STREAM or GOAWAY
frame names, nor that the code is the one that the section of the RFC names (5.4.1, 5.4.2). So they
also allow a server that answers an error with another code than the RFC's, as long as that code is
not NO_ERROR or REFUSED_STREAM in RST_STREAM. Two things are in the way of checking them:

* The rules do not record the errors of a stream, and after an error of the connection there is no
  state (`Outcome.error`). The two places above where they do not see an error at all (5.1, 6.9.1)
  are errors by which Wandler's server ends a stream or the connection.
* A rule of the form "after this error of the client, the server sends this code" is none that a
  server can keep: it may send a frame before it has read the frame with the error
  (`Wandler/Http/H2/Stable.lean`). What can be asked is that a code that names an error names one
  that the client has made.

5.4.1 does not ask for a GOAWAY frame either: an endpoint "SHOULD first send a GOAWAY frame".

The codes that Wandler's server sends in RST_STREAM are PROTOCOL_ERROR after the response to a
message that it refuses as malformed (8.1.1), STREAM_CLOSED for a frame on a stream that the client
has ended (5.1), FLOW_CONTROL_ERROR for a window that is too large or that the client has not kept
(6.9.1), INTERNAL_ERROR for a response that it cannot send, and for an error of the layout of a
frame the code that `LayoutError` names. `TestHTTP2Frames` in `h2conn_test.go` and h2spec
(`scripts/h2spec.sh`) check them on the wire.

## What is not here yet

* Frames that are too large (4.2), and stream errors of layout (`LayoutError`): they belong to the
  step from octets to pieces, with `IsFrame` and `assemble`. It is in
  `Wandler/Http/H2/History.lean`.
* What the server's own settings would allow it to refuse, if it announced more of them (6.5.3):
  larger frames, a larger header table.
* The windows for what the client sends: a receiver may check them, and need not (6.9).
* What the RFC allows a server and Wandler does not do: server push (8.4), interim responses other
  than 100 Continue and trailers of a response (8.1), a response of a handler that is complete
  before its request is (8.1), PRIORITY frames (6.3), PING frames of its own (6.7).
* Promises that are about time: the acknowledgement of SETTINGS, the answer to PING and 100 Continue
  leave "immediately", and a connection error is followed by GOAWAY and the end of the connection
  (5.4.1).
-/

end Wandler.H2
