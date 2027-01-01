/-
An HTTP/2 connection, as a server sees it: its state, and what each frame does to it (RFC 9113,
sections 3.4, 4.3, 5, 6 and 8.1).

In HTTP/1.1 a request is a stretch of octets. Here it is spread over frames, between frames of
other requests, and what a frame means depends on the frames before it, in both directions. So the
relation is about the whole connection:

* `State` is what a server has to remember: the settings of the client, the tables of the header
  compression, the streams, the windows.
* `Receives state piece outcome` says what a frame of the client does: the next state, with the
  request that it completes, if any, or a connection error.
* `Sends state piece next response` says which frames a server may send, and the response that one
  completes.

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
`after` once the block is read (RFC 7541). -/
structure Compression where
  Table : Type
  /-- 4.3.1: the table when a connection is established. -/
  initial : Table
  IsFieldBlock : (limit : Nat) → Table → Bytes → List Field → Table → Prop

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
  /-- END_STREAM has arrived, and with it a message that is no request that Wandler serves. The
  server may answer it (8.1.1). What the client sends on the stream after it is discarded. -/
  | refused
  /-- 5.4.2: a stream error. No request has arrived, or the stream can no longer be answered: the
  server can only reset it. What the client sends on the stream after it is discarded. -/
  | failed
deriving Repr, DecidableEq

/-- The request of the stream has arrived, as a request or as a message that Wandler refuses, and
nothing has gone wrong with the stream since. -/
def RequestState.Arrived : RequestState → Prop
  | .ended _ | .refused => True
  | .started .. | .failed => False

instance : (request : RequestState) → Decidable request.Arrived
  | .ended _ | .refused => .isTrue trivial
  | .started .. | .failed => .isFalse id

/-- The state of a stream whose message has ended: with a request, or with a message that is no
request that Wandler serves. -/
def RequestState.arrived : Option Request → RequestState
  | some request => .ended request.method
  | none => .refused

/-- The method of the request that has arrived. A message that Wandler refuses has none. -/
def RequestState.method : RequestState → Bytes
  | .ended method => method
  | _ => []

/-- 8.1: how far the response of a stream is. -/
inductive ResponseState where
  /-- The header section of the response has not left. -/
  | none
  /-- The header section has left, and the server has not sent END_STREAM. -/
  | started (fields : List Field) (content : Bytes)
  /-- END_STREAM has left, and with it the response. -/
  | ended
deriving Repr, DecidableEq

/-- 5.1: a stream that is neither idle nor closed. In the words of figure 2: "open" if neither side
has ended, "half-closed (remote)" if the request has ended, and "half-closed (local)" if the
response has. There are no reserved streams, because the server does not push. -/
structure Stream where
  request : RequestState
  response : ResponseState
  /-- 6.9.1: how many octets of DATA the server may still send on the stream. 6.9.2: "A change to
  SETTINGS_INITIAL_WINDOW_SIZE can cause the available space in a flow-control window to become
  negative." -/
  window : Int
deriving Repr, DecidableEq

/-! ## The connection -/

/-- What a server remembers of a connection. -/
structure State (Table : Type) where
  /-- 3.4: the client's first frame, a SETTINGS frame, has arrived. -/
  clientStarted : Bool := false
  /-- 3.4: the server's first frame, a SETTINGS frame, has left. -/
  serverStarted : Bool := false
  /-- 6.5: the settings of the client, as its SETTINGS frames have left them. They bind what the
  server sends. -/
  client : Settings := {}
  /-- 6.5.3: the header table sizes of the SETTINGS frames of the client that the server has not
  acknowledged, the oldest first. -/
  unacknowledged : List Nat := []
  /-- 4.3.1: the largest table that the server's encoder may use: "Any change to the maximum value
  set using SETTINGS_HEADER_TABLE_SIZE takes effect when the endpoint acknowledges settings". -/
  encoderLimit : Nat := 4096
  /-- 4.3.1: the table for the field blocks of the client. -/
  decoder : Table
  /-- 4.3.1: the table for the field blocks of the server. -/
  encoder : Table
  /-- 5.1: the streams that are neither idle nor closed. -/
  streams : Nat → Option Stream := fun _ => none
  /-- 5.1.1: the greatest identifier of a stream that the client has opened. The streams of the
  client above it are idle, and those up to it that `streams` does not have are closed. -/
  lastStream : Nat := 0
  /-- 5.1: the streams that the server has reset: "An endpoint MUST minimally process and then
  discard any frames it receives in this state." -/
  reset : List Nat := []
  /-- 6.9.1: how many octets of DATA the server may still send on the connection. -/
  window : Int := 65535
  /-- 6.7: the opaque data of the PING frames that the server has not answered. -/
  pings : List Bytes := []
  /-- 6.8: the last stream of the latest GOAWAY frame of the server. -/
  goaway : Option Nat := none

variable {Table : Type}

/-- 3.4, 4.3.1, 6.9.2: a connection that is established. -/
def State.initial (hpack : Compression) : State hpack.Table :=
  { decoder := hpack.initial, encoder := hpack.initial }

def State.setStream (state : State Table) (identifier : Nat) (stream : Option Stream) :
    State Table :=
  { state with streams := fun other => if other = identifier then stream else state.streams other }

/-- 5.1.1: "Streams initiated by a client MUST use odd-numbered stream identifiers; those initiated
by the server MUST use even-numbered stream identifiers." -/
def byClient (stream : Nat) : Prop := stream % 2 = 1

instance (stream : Nat) : Decidable (byClient stream) := by unfold byClient; infer_instance

/-- 5.1: "All streams start in the "idle" state." A stream that `streams` does not have is idle if
it is one of the server, which does not push, or one of the client that the client has not opened,
nor one above it (5.1.1). So a stream is in `streams`, or idle, or closed, and only one of these,
whatever the state. -/
def State.Idle (state : State Table) (stream : Nat) : Prop :=
  state.streams stream = none ∧ (¬ byClient stream ∨ state.lastStream < stream)

instance (state : State Table) (stream : Nat) : Decidable (state.Idle stream) := by
  unfold State.Idle; infer_instance

/-- 5.1: the terminal state: a stream that was open and is not any more, or one that the client
has skipped (5.1.1). -/
def State.Closed (state : State Table) (stream : Nat) : Prop :=
  ¬ state.Idle stream ∧ state.streams stream = none

/-- The closed streams on which the server discards what the client sends: those that it has reset
(5.1), and those above the last stream of a GOAWAY frame that it has sent. 6.8: "Once the GOAWAY is
sent, the sender will ignore frames sent on streams initiated by the receiver if the stream has an
identifier higher than the included last stream identifier." -/
def State.Discards (state : State Table) (stream : Nat) : Prop :=
  stream ∈ state.reset ∨ ∃ last, state.goaway = some last ∧ last < stream

/-- 5.1: a stream is closed when both sides have ended. The client's side has also ended when the
stream has failed. -/
def Stream.closedIfEnded (stream : Stream) : Option Stream :=
  if (stream.request.Arrived ∨ stream.request = .failed) ∧ stream.response = .ended then none
  else some stream

/-- 6.9.2: "When the value of SETTINGS_INITIAL_WINDOW_SIZE changes, a receiver MUST adjust the size
of all stream flow-control windows that it maintains by the difference between the new value and
the old value." -/
def State.adjustWindows (state : State Table) (difference : Int) : State Table :=
  { state with streams := fun identifier =>
      (state.streams identifier).map fun stream =>
        { stream with window := stream.window + difference } }

/-! ## What the client's frames do -/

/-- What a piece from the client does. -/
inductive Outcome (Table : Type) where
  /-- The connection goes on. `arrived` is the stream whose request this piece completes, with the
  request, or with nothing if what arrived on the stream is no request that Wandler serves. -/
  | next (state : State Table) (arrived : Option (Nat × Option Request))
  /-- 5.4.1: a connection error. Nothing after it is read. -/
  | error (code : ErrorCode)

variable (hpack : Compression)

/-- The request that a header section and content are, if Wandler serves it. Nothing for a
malformed message (8.1.1), and for a request that Wandler refuses (`Supported`). -/
def Arrives (fields : List Field) (content : Bytes) : Option Request → Prop
  | some request => IsRequest fields content request ∧ Supported request
  | none => ∀ request, ¬ (IsRequest fields content request ∧ Supported request)

/-- What a piece from the client does to a connection. A field block is decoded first, whatever its
stream: "An endpoint receiving HEADERS, PUSH_PROMISE, or CONTINUATION frames needs to reassemble
field blocks and perform decompression even if the frames are to be discarded" (4.3). -/
inductive Receives : State hpack.Table → Piece → Outcome hpack.Table → Prop
  -- The preface
  /-- 3.4: the client's preface "MUST be followed by a SETTINGS frame", and "Clients and servers
  MUST treat an invalid connection preface as a connection error (Section 5.4.1) of type
  PROTOCOL_ERROR." -/
  | noSettingsFirst {state : State hpack.Table} {piece : Piece} :
      state.clientStarted = false → (∀ settings, piece ≠ .frame (.settings settings)) →
      Receives state piece (.error .protocolError)
  -- Field blocks
  /-- 4.3: "A decoding error in a field block MUST be treated as a connection error
  (Section 5.4.1) of type COMPRESSION_ERROR." -/
  | notDecoded {state : State hpack.Table} {stream : Nat} {endStream : Bool} {block : Bytes} :
      state.clientStarted = true →
      (∀ fields table,
        ¬ hpack.IsFieldBlock serverSettings.headerTableSize state.decoder block fields table) →
      Receives state (.block stream endStream block) (.error .compressionError)
  /-- 5.1: "Receiving any frame other than HEADERS or PRIORITY on a stream in this state MUST be
  treated as a connection error … If this stream is initiated by the server, as described in
  Section 5.1.1, then receiving a HEADERS frame MUST also be treated as a connection error
  (Section 5.4.1) of type PROTOCOL_ERROR." -/
  | headersOnServerStream {state : State hpack.Table} {stream : Nat} {endStream : Bool}
      {block : Bytes} {fields : List Field} {decoder : hpack.Table} :
      state.clientStarted = true →
      hpack.IsFieldBlock serverSettings.headerTableSize state.decoder block fields decoder →
      state.Idle stream → ¬ byClient stream →
      Receives state (.block stream endStream block) (.error .protocolError)
  /-- 5.1.1: "The identifier of a newly established stream MUST be numerically greater than all
  streams that the initiating endpoint has opened or reserved. … An endpoint that receives an
  unexpected stream identifier MUST respond with a connection error (Section 5.4.1) of type
  PROTOCOL_ERROR." This is a HEADERS frame on a closed stream, unless the server discards what
  arrives on it. -/
  | headersOnClosed {state : State hpack.Table} {stream : Nat} {endStream : Bool}
      {block : Bytes} {fields : List Field} {decoder : hpack.Table} :
      state.clientStarted = true →
      hpack.IsFieldBlock serverSettings.headerTableSize state.decoder block fields decoder →
      state.Closed stream → ¬ state.Discards stream →
      Receives state (.block stream endStream block) (.error .protocolError)
  /-- 5.1, 6.8: on a closed stream that the server has reset, or that is above the last stream of
  its GOAWAY frame, the frame is discarded. "This means updating header compression state for
  HEADERS". -/
  | headersDiscarded {state : State hpack.Table} {stream : Nat} {endStream : Bool}
      {block : Bytes} {fields : List Field} {decoder : hpack.Table} :
      state.clientStarted = true →
      hpack.IsFieldBlock serverSettings.headerTableSize state.decoder block fields decoder →
      state.Closed stream → state.Discards stream →
      Receives state (.block stream endStream block) (.next { state with decoder } none)
  /-- 6.8: a stream that the client opens above the last stream of the server's GOAWAY frame is
  ignored. The field block is still decoded: "HEADERS, PUSH_PROMISE, and CONTINUATION frames MUST
  be minimally processed to ensure that the state maintained for field section compression is
  consistent". -/
  | opensAfterGoaway {state : State hpack.Table} {stream last : Nat} {endStream : Bool}
      {block : Bytes} {fields : List Field} {decoder : hpack.Table} :
      state.clientStarted = true →
      hpack.IsFieldBlock serverSettings.headerTableSize state.decoder block fields decoder →
      state.Idle stream → byClient stream →
      state.goaway = some last → last < stream →
      Receives state (.block stream endStream block)
        (.next { state with decoder, lastStream := stream } none)
  /-- 5.1, 5.1.1, 8.1: a HEADERS frame opens a stream: "A request starts with the HEADERS frame
  that puts the stream into the "open" state." Content may follow. The window of the stream is the
  client's SETTINGS_INITIAL_WINDOW_SIZE (6.9.2). -/
  | opens {state : State hpack.Table} {stream : Nat} {block : Bytes} {fields : List Field}
      {decoder : hpack.Table} :
      state.clientStarted = true →
      hpack.IsFieldBlock serverSettings.headerTableSize state.decoder block fields decoder →
      state.Idle stream → byClient stream →
      (∀ last ∈ state.goaway, stream ≤ last) →
      Receives state (.block stream false block)
        (.next
          ({ state with decoder, lastStream := stream }.setStream stream
            (some ⟨.started fields [], .none, state.client.initialWindowSize⟩))
          none)
  /-- 5.1, 8.1: the same with END_STREAM: "The same HEADERS frame can also cause a stream to
  immediately become "half-closed"." The request has no content. If the fields are no request
  that Wandler serves, the message is refused. -/
  | opensAndEnds {state : State hpack.Table} {stream : Nat} {block : Bytes}
      {fields : List Field} {decoder : hpack.Table} {request : Option Request} :
      state.clientStarted = true →
      hpack.IsFieldBlock serverSettings.headerTableSize state.decoder block fields decoder →
      state.Idle stream → byClient stream →
      (∀ last ∈ state.goaway, stream ≤ last) →
      Arrives fields [] request →
      Receives state (.block stream true block)
        (.next
          ({ state with decoder, lastStream := stream }.setStream stream
            (some ⟨.arrived request, .none, state.client.initialWindowSize⟩))
          (some (stream, request)))
  /-- 8.1: a trailer section ends the request: "optionally, one HEADERS frame (followed by zero or
  more CONTINUATION frames) containing the trailer section". Its fields are dropped. The message
  is refused if they are no trailer section, or if the fields and the content are no request that
  Wandler serves. -/
  | trailers {state : State hpack.Table} {identifier : Nat} {stream : Stream} {block : Bytes}
      {fields trailer : List Field} {content : Bytes} {decoder : hpack.Table}
      {request : Option Request} :
      state.clientStarted = true →
      hpack.IsFieldBlock serverSettings.headerTableSize state.decoder block trailer decoder →
      state.streams identifier = some stream → stream.request = .started fields content →
      (if IsTrailerSection trailer then Arrives fields content request else request = none) →
      Receives state (.block identifier true block)
        (.next
          ({ state with decoder }.setStream identifier
            { stream with request := .arrived request }.closedIfEnded)
          (some (identifier, request)))
  /-- 8.1: "An endpoint that receives a HEADERS frame without the END_STREAM flag set after
  receiving the HEADERS frame that opens a request … MUST treat the corresponding request or
  response as malformed (Section 8.1.1)." -/
  | secondHeaders {state : State hpack.Table} {identifier : Nat} {stream : Stream}
      {block : Bytes} {fields trailer : List Field} {content : Bytes} {decoder : hpack.Table} :
      state.clientStarted = true →
      hpack.IsFieldBlock serverSettings.headerTableSize state.decoder block trailer decoder →
      state.streams identifier = some stream → stream.request = .started fields content →
      Receives state (.block identifier false block)
        (.next
          ({ state with decoder }.setStream identifier (some { stream with request := .refused }))
          (some (identifier, none)))
  /-- 5.1: "If an endpoint receives additional frames, other than WINDOW_UPDATE, PRIORITY, or
  RST_STREAM, for a stream that is in this state, it MUST respond with a stream error
  (Section 5.4.2) of type STREAM_CLOSED." The request has arrived before, so this changes nothing
  but the table. The same holds after a stream error (5.4.2). -/
  | headersAfterEnd {state : State hpack.Table} {identifier : Nat} {stream : Stream}
      {endStream : Bool} {block : Bytes} {fields : List Field} {decoder : hpack.Table} :
      state.clientStarted = true →
      hpack.IsFieldBlock serverSettings.headerTableSize state.decoder block fields decoder →
      state.streams identifier = some stream →
      stream.request.Arrived ∨ stream.request = .failed →
      Receives state (.block identifier endStream block) (.next { state with decoder } none)
  -- DATA
  /-- 5.1: "Receiving any frame other than HEADERS or PRIORITY on a stream in this state MUST be
  treated as a connection error (Section 5.4.1) of type PROTOCOL_ERROR." -/
  | dataOnIdle {state : State hpack.Table} {stream : Nat} {endStream : Bool} {data : Bytes}
      {padding : Option Bytes} :
      state.clientStarted = true → state.Idle stream →
      Receives state (.frame (.data stream endStream data padding)) (.error .protocolError)
  /-- 6.1: "If a DATA frame is received whose stream is not in the "open" or "half-closed (local)"
  state, the recipient MUST respond with a stream error (Section 5.4.2) of type STREAM_CLOSED."
  The request has arrived or failed before, or the stream is closed: the frame is discarded. -/
  | dataDiscarded {state : State hpack.Table} {stream : Nat} {endStream : Bool} {data : Bytes}
      {padding : Option Bytes} :
      state.clientStarted = true → ¬ state.Idle stream →
      (∀ found fields content, state.streams stream = some found →
        found.request ≠ .started fields content) →
      Receives state (.frame (.data stream endStream data padding)) (.next state none)
  /-- 6.1, 8.1: "zero or more DATA frames containing the message content". -/
  | content {state : State hpack.Table} {identifier : Nat} {stream : Stream} {data : Bytes}
      {padding : Option Bytes} {fields : List Field} {content : Bytes} :
      state.clientStarted = true →
      state.streams identifier = some stream → stream.request = .started fields content →
      Receives state (.frame (.data identifier false data padding))
        (.next
          (state.setStream identifier
            (some { stream with request := .started fields (content ++ data) }))
          none)
  /-- 8.1: "The request ends with a frame with the END_STREAM flag set". If the fields and the
  content are no request that Wandler serves, the message is refused. -/
  | lastContent {state : State hpack.Table} {identifier : Nat} {stream : Stream} {data : Bytes}
      {padding : Option Bytes} {fields : List Field} {content : Bytes}
      {request : Option Request} :
      state.clientStarted = true →
      state.streams identifier = some stream → stream.request = .started fields content →
      Arrives fields (content ++ data) request →
      Receives state (.frame (.data identifier true data padding))
        (.next
          (state.setStream identifier
            { stream with request := .arrived request }.closedIfEnded)
          (some (identifier, request)))
  -- RST_STREAM
  /-- 6.4: "If a RST_STREAM frame identifying an idle stream is received, the recipient MUST treat
  this as a connection error (Section 5.4.1) of type PROTOCOL_ERROR." -/
  | resetIdle {state : State hpack.Table} {stream code : Nat} :
      state.clientStarted = true → state.Idle stream →
      Receives state (.frame (.rstStream stream code)) (.error .protocolError)
  /-- 6.4: "The RST_STREAM frame fully terminates the referenced stream and causes it to enter the
  "closed" state." A request that has not arrived does not arrive. -/
  | resetByClient {state : State hpack.Table} {stream code : Nat} :
      state.clientStarted = true → ¬ state.Idle stream →
      Receives state (.frame (.rstStream stream code)) (.next (state.setStream stream none) none)
  -- SETTINGS
  /-- 6.5.2: a value that is not allowed. 6.9.2: "An endpoint MUST treat a change to
  SETTINGS_INITIAL_WINDOW_SIZE that causes any flow-control window to exceed the maximum size as a
  connection error (Section 5.4.1) of type FLOW_CONTROL_ERROR." -/
  | badSettings {state : State hpack.Table} {settings : List (Nat × Nat)} {code : ErrorCode} :
      state.client.setAll settings = .error code ∨
        (code = .flowControlError ∧ ∃ client identifier stream,
          state.client.setAll settings = .ok client ∧ state.streams identifier = some stream ∧
          maxWindow <
            stream.window + ((client.initialWindowSize : Int) - state.client.initialWindowSize)) →
      Receives state (.frame (.settings settings)) (.error code)
  /-- 6.5: the settings of the client change, and the windows of the streams with them (6.9.2). The
  server owes an acknowledgement (6.5.3). -/
  | settings {state : State hpack.Table} {settings : List (Nat × Nat)} {client : Settings} :
      state.client.setAll settings = .ok client →
      (∀ identifier stream, state.streams identifier = some stream →
        stream.window + ((client.initialWindowSize : Int) - state.client.initialWindowSize) ≤
          maxWindow) →
      Receives state (.frame (.settings settings))
        (.next
          ({ state with
              clientStarted := true, client,
              unacknowledged := state.unacknowledged ++ [client.headerTableSize] }.adjustWindows
            ((client.initialWindowSize : Int) - state.client.initialWindowSize))
          none)
  /-- 6.5.3: the client acknowledges settings of the server. Wandler's server announces none, so
  this changes nothing. -/
  | settingsAck {state : State hpack.Table} :
      state.clientStarted = true →
      Receives state (.frame .settingsAck) (.next state none)
  -- PUSH_PROMISE, PING, GOAWAY
  /-- 8.4: "A client cannot push. Thus, servers MUST treat the receipt of a PUSH_PROMISE frame as a
  connection error (Section 5.4.1) of type PROTOCOL_ERROR." -/
  | pushPromise {state : State hpack.Table} {stream promised : Nat} {endHeaders : Bool}
      {fragment : Bytes} {padding : Option Bytes} :
      state.clientStarted = true →
      Receives state (.frame (.pushPromise stream endHeaders promised fragment padding))
        (.error .protocolError)
  /-- 6.7: "Receivers of a PING frame that does not include an ACK flag MUST send a PING frame with
  the ACK flag set in response, with an identical frame payload." -/
  | ping {state : State hpack.Table} {data : Bytes} :
      state.clientStarted = true →
      Receives state (.frame (.ping false data))
        (.next { state with pings := state.pings ++ [data] } none)
  /-- 6.7: an answer to a PING frame of the server. -/
  | pingAck {state : State hpack.Table} {data : Bytes} :
      state.clientStarted = true →
      Receives state (.frame (.ping true data)) (.next state none)
  /-- 6.8: the client will open no more streams. Those that are open go on. -/
  | goaway {state : State hpack.Table} {lastStream code : Nat} {debug : Bytes} :
      state.clientStarted = true →
      Receives state (.frame (.goaway lastStream code debug)) (.next state none)
  -- WINDOW_UPDATE
  /-- 6.9.1: "A sender that receives a WINDOW_UPDATE frame updates the corresponding window by the
  amount specified in the frame." Stream 0 is the connection. -/
  | connectionWindow {state : State hpack.Table} {increment : Nat} :
      state.clientStarted = true → state.window + increment ≤ maxWindow →
      Receives state (.frame (.windowUpdate 0 increment))
        (.next { state with window := state.window + increment } none)
  /-- 6.9.1: "If a sender receives a WINDOW_UPDATE that causes a flow-control window to exceed this
  maximum, it MUST terminate either the stream or the connection, as appropriate. … for the
  connection, a GOAWAY frame with an error code of FLOW_CONTROL_ERROR is sent." -/
  | connectionWindowTooLarge {state : State hpack.Table} {increment : Nat} :
      state.clientStarted = true → maxWindow < state.window + increment →
      Receives state (.frame (.windowUpdate 0 increment)) (.error .flowControlError)
  /-- 5.1: "Receiving any frame other than HEADERS or PRIORITY on a stream in this state MUST be
  treated as a connection error (Section 5.4.1) of type PROTOCOL_ERROR." -/
  | windowOnIdle {state : State hpack.Table} {stream increment : Nat} :
      state.clientStarted = true → stream ≠ 0 → state.Idle stream →
      Receives state (.frame (.windowUpdate stream increment)) (.error .protocolError)
  /-- 6.9: "a receiver could receive a WINDOW_UPDATE frame on a stream in a "half-closed (remote)"
  or "closed" state. A receiver MUST NOT treat this as an error". -/
  | windowOnClosed {state : State hpack.Table} {stream increment : Nat} :
      state.clientStarted = true → stream ≠ 0 → state.Closed stream →
      Receives state (.frame (.windowUpdate stream increment)) (.next state none)
  /-- 6.9.1: the window of a stream. -/
  | streamWindow {state : State hpack.Table} {identifier increment : Nat} {stream : Stream} :
      state.clientStarted = true → identifier ≠ 0 →
      state.streams identifier = some stream → stream.window + increment ≤ maxWindow →
      Receives state (.frame (.windowUpdate identifier increment))
        (.next
          (state.setStream identifier (some { stream with window := stream.window + increment }))
          none)
  /-- 6.9.1: "For streams, the sender sends a RST_STREAM with an error code of
  FLOW_CONTROL_ERROR". It is a stream error: a request that has not arrived does not arrive. -/
  | streamWindowTooLarge {state : State hpack.Table} {identifier increment : Nat}
      {stream : Stream} :
      state.clientStarted = true → identifier ≠ 0 →
      state.streams identifier = some stream → maxWindow < stream.window + increment →
      Receives state (.frame (.windowUpdate identifier increment))
        (.next (state.setStream identifier (some { stream with request := .failed })) none)
  -- Frames without an effect
  /-- 5.3.2, 6.3: "Sending or receiving a PRIORITY frame does not affect the state of any stream".
  The priority is deprecated, and Wandler ignores it. -/
  | priority {state : State hpack.Table} {stream : Nat} {priority : Priority} :
      state.clientStarted = true →
      Receives state (.frame (.priority stream priority)) (.next state none)
  /-- 4.1: "Implementations MUST ignore and discard frames of unknown types." -/
  | unknown {state : State hpack.Table} {type stream : Nat} {payload : Bytes} :
      state.clientStarted = true →
      Receives state (.frame (.unknown type stream payload)) (.next state none)

/-! ## What the server may send -/

/-- 6.1, 6.9.1: "The entire DATA frame payload is included in flow control, including the Pad
Length and Padding fields if present." -/
def dataLength (data : Bytes) (padding : Option Bytes) : Nat :=
  data.length + match padding with
    | none => 0
    | some padding => 1 + padding.length

/-- Which pieces a server may send, and what they do: the next state, and the stream whose response
the piece completes, with the response. Wandler's server sends less than the RFC allows: see the
end of this file.

A response is sent on a stream whose request has arrived (`RequestState.Arrived`). The RFC lets a
server answer before the request has ended (8.1). Wandler's server does not: a handler is called
with the whole request. After a stream error, a server sends RST_STREAM and nothing else on the
stream (5.4.2). -/
inductive Sends : State hpack.Table → Piece → State hpack.Table → Option (Nat × Response) → Prop
  /-- 3.4: "The server connection preface consists of a potentially empty SETTINGS frame
  (Section 6.5) that MUST be the first frame the server sends in the HTTP/2 connection." Wandler's
  server announces no settings, here or later. -/
  | settings {state : State hpack.Table} :
      Sends state (.frame (.settings [])) { state with serverStarted := true } none
  /-- 6.5.3: "Once all values have been processed, the recipient MUST immediately emit a SETTINGS
  frame with the ACK flag set." The oldest SETTINGS frame of the client is acknowledged, and its
  header table size binds the encoder from now on (4.3.1). -/
  | settingsAck {state : State hpack.Table} {size : Nat} {rest : List Nat} :
      state.serverStarted = true → state.unacknowledged = size :: rest →
      Sends state (.frame .settingsAck) { state with unacknowledged := rest, encoderLimit := size }
        none
  /-- 8.1: "one HEADERS frame (followed by zero or more CONTINUATION frames) containing the header
  section". 6.2: "HEADERS frames can be sent on a stream in the "idle", "reserved (local)",
  "open", or "half-closed (remote)" state": for a server that does not push, where the response
  has not begun. Content follows, and with some content the fields are a response. -/
  | responseHead {state : State hpack.Table} {identifier : Nat} {stream : Stream} {block : Bytes}
      {fields : List Field} {encoder : hpack.Table} :
      state.serverStarted = true →
      state.streams identifier = some stream → stream.response = .none →
      stream.request.Arrived →
      hpack.IsFieldBlock state.encoderLimit state.encoder block fields encoder →
      (∃ content response, IsResponse stream.request.method fields content response) →
      Sends state (.block identifier false block)
        ({ state with encoder }.setStream identifier
          (some { stream with response := .started fields [] }))
        none
  /-- 8.1: the same with END_STREAM: a response without content. -/
  | responseWithoutContent {state : State hpack.Table} {identifier : Nat} {stream : Stream}
      {block : Bytes} {fields : List Field} {encoder : hpack.Table} {response : Response} :
      state.serverStarted = true →
      state.streams identifier = some stream → stream.response = .none →
      stream.request.Arrived →
      hpack.IsFieldBlock state.encoderLimit state.encoder block fields encoder →
      IsResponse stream.request.method fields [] response →
      Sends state (.block identifier true block)
        ({ state with encoder }.setStream identifier
          { stream with response := .ended }.closedIfEnded)
        (some (identifier, response))
  /-- 6.1, 6.9.1: "The sender MUST NOT send a flow-controlled frame with a length that exceeds the
  space available in either of the flow-control windows advertised by the receiver." "After
  sending a flow-controlled frame, the sender reduces the space available in both windows by the
  length of the transmitted frame." -/
  | content {state : State hpack.Table} {identifier : Nat} {stream : Stream} {data : Bytes}
      {padding : Option Bytes} {fields : List Field} {content : Bytes} :
      state.serverStarted = true →
      state.streams identifier = some stream → stream.response = .started fields content →
      stream.request.Arrived →
      (dataLength data padding : Int) ≤ stream.window →
      (dataLength data padding : Int) ≤ state.window →
      Sends state (.frame (.data identifier false data padding))
        ({ state with window := state.window - dataLength data padding }.setStream identifier
          (some { stream with
            response := .started fields (content ++ data),
            window := stream.window - dataLength data padding }))
        none
  /-- 8.1: "An HTTP response is complete after the server sends … a frame with the END_STREAM flag
  set". 6.9.1: "Frames with zero length with the END_STREAM flag set (that is, an empty DATA
  frame) MAY be sent if there is no available space in either flow-control window." -/
  | lastContent {state : State hpack.Table} {identifier : Nat} {stream : Stream} {data : Bytes}
      {padding : Option Bytes} {fields : List Field} {content : Bytes} {response : Response} :
      state.serverStarted = true →
      state.streams identifier = some stream → stream.response = .started fields content →
      stream.request.Arrived →
      ((dataLength data padding : Int) ≤ stream.window ∧
          (dataLength data padding : Int) ≤ state.window) ∨ dataLength data padding = 0 →
      IsResponse stream.request.method fields (content ++ data) response →
      Sends state (.frame (.data identifier true data padding))
        ({ state with window := state.window - dataLength data padding }.setStream identifier
          { stream with
            response := .ended, window := stream.window - dataLength data padding }.closedIfEnded)
        (some (identifier, response))
  /-- 6.4: "RST_STREAM frames MUST NOT be sent for a stream in the "idle" state." The stream is
  closed, and what the client still sends on it is discarded (5.1). A response that has not left
  does not leave. -/
  | reset {state : State hpack.Table} {stream code : Nat} :
      state.serverStarted = true → ¬ state.Idle stream →
      Sends state (.frame (.rstStream stream code))
        ({ state with reset := stream :: state.reset }.setStream stream none) none
  /-- 6.7: "An endpoint MUST set this flag in PING responses", which have "an identical frame
  payload". The oldest PING frame with this data is answered. -/
  | pingAck {state : State hpack.Table} {data : Bytes} :
      state.serverStarted = true → data ∈ state.pings →
      Sends state (.frame (.ping true data)) { state with pings := state.pings.erase data } none
  /-- 6.8: "Endpoints MUST NOT increase the value they send in the last stream identifier". The
  streams above the last stream are closed: the server ignores what the client sends on them, and
  it has said that it does not process them (8.7), so it sends no response on them. -/
  | goaway {state : State hpack.Table} {lastStream code : Nat} {debug : Bytes} :
      state.serverStarted = true → (∀ before ∈ state.goaway, lastStream ≤ before) →
      Sends state (.frame (.goaway lastStream code debug))
        { state with
          goaway := some lastStream
          streams := fun stream => if lastStream < stream then none else state.streams stream }
        none
  /-- 6.9: the server lets the client send more content. 5.1: not on an idle stream. -/
  | windowUpdate {state : State hpack.Table} {stream increment : Nat} :
      state.serverStarted = true → stream = 0 ∨ ¬ state.Idle stream →
      Sends state (.frame (.windowUpdate stream increment)) state none

/-- 4.2: "The size of a frame payload is limited by the maximum size that a receiver advertises in
the SETTINGS_MAX_FRAME_SIZE setting." 6: the frame has octets (`Frame.Sendable`). -/
def MaySend (state : State Table) (frame : Frame) : Prop :=
  frame.Sendable ∧ frame.payloadLength ≤ state.client.maxFrameSize

/-! ## What is not here yet

* Frames that are too large (4.2), and stream errors of layout (`LayoutError`): they belong to the
  step from octets to pieces, with `IsFrame` and `assemble`. It is in
  `Wandler/Http/H2/History.lean`.
* What the server's own settings would allow it to refuse, if it announced any (6.5.3): larger
  frames, and streams above SETTINGS_MAX_CONCURRENT_STREAMS (5.1.2).
* The windows for what the client sends: a receiver may check them, and need not (6.9).
* What the RFC allows a server and Wandler does not do: server push (8.4), interim responses and
  trailers of a response (8.1), a response that is complete before its request is (8.1), PRIORITY
  frames (6.3), settings of its own (6.5).
* Promises that are about time: the acknowledgement of SETTINGS and the answer to PING leave
  "immediately", and a connection error is followed by GOAWAY and the end of the connection
  (5.4.1).
-/

end Wandler.H2
