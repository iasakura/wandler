/-
The HTTP history of connections that speak HTTP/2, as a program.

`h2Of limits hpack` (`Wandler/Http/H2/History.lean`) is defined from the rules of a connection, and
three of its parts are no programs: the header compression is an argument, and the request of a
header section and what a piece of the server does are taken from relations with the axiom of
choice.

`h2Run limits` is the same function with a program for each part: the decoder of HPACK
(`Hpack.decode`), `readRequest` and `sendPiece`. `h2Run_eq` says that it is `h2Of limits hpack`. So
`h2Of limits hpack` can be run on octets, as `httpOf` can for HTTP/1.1.

The functions here are those of `ConnectionFacts.lean` and `History.lean` again, with these parts
in place of the others. They need no review.
-/
module

public import Wandler.Http.H2.Send

@[expose] public section

namespace Wandler.H2.Run

variable {Table : Type}

/-! ## Decisions -/

instance : (padding : Option Bytes) → Decidable (ZeroPadding padding)
  | none => .isTrue trivial
  | some padding =>
    inferInstanceAs (Decidable (padding.length < 256 ∧ ∀ octet ∈ padding, octet = 0))

instance (frame : Frame) : Decidable frame.Sendable := by
  cases frame <;> dsimp only [Frame.Sendable] <;> infer_instance

instance (state : State Table) (frame : Frame) : Decidable (MaySend state frame) := by
  unfold MaySend; infer_instance

/-! ## What the client sends -/

/-- What a field block does. -/
def receiveBlock (limits : Limits) (state : State hpack.Table) (stream : Nat) (endStream : Bool)
    (block : Bytes) : Outcome hpack.Table :=
  match Hpack.decode serverSettings.headerTableSize state.client.decoder block with
  | none => .error .compressionError
  | some (fields, decoder) =>
    if ¬ byClient stream then .error .protocolError
    else if state.client.lastStream < stream then
      if endStream = true then
        .next
          ({ state.client with decoder, lastStream := stream }.setRequest stream
            (.arrived (readRequest limits fields [])))
          (state.server.hears stream (readRequest limits fields []))
      else if limits.head < Hpack.listSize fields then
        .next
          ({ state.client with
              decoder, lastStream := stream, early := stream :: state.client.early }.setRequest
            stream .refused)
          (state.server.hears stream (.error .headTooLong))
      else
        .next
          ({ state.client with
              decoder
              lastStream := stream
              expecting :=
                if ExpectsContinue fields then stream :: state.client.expecting
                else state.client.expecting }.setRequest stream
            (.started fields []))
          none
    else
      match state.client.requests stream with
      | none => .error .protocolError
      | some (.started requestFields content) =>
        if endStream = true then
          .next
            ({ state.client with decoder }.setRequest stream
              (.arrived (withTrailer limits fields (readRequest limits requestFields content))))
            (state.server.hears stream
              (withTrailer limits fields (readRequest limits requestFields content)))
        else
          .next ({ state.client with decoder }.setRequest stream .refused)
            (state.server.hears stream (.error .malformed))
      | some _ => .next { state.client with decoder } none

/-- What a DATA frame does. -/
def receiveData (limits : Limits) (state : State Table) (stream : Nat) (endStream : Bool)
    (data : Bytes) (length : Nat) : Outcome Table :=
  if state.client.Idle stream then .error .protocolError
  else
    match state.client.requests stream with
    | some (.started fields content) =>
      if endStream = true then
        .next
          ((state.client.takes stream length).setRequest stream
            (.arrived (readRequest limits fields (content ++ data))))
          (state.server.hears stream (readRequest limits fields (content ++ data)))
      else if limits.body < (content ++ data).length then
        .next
          ({ state.client.takes stream length with
              early := stream :: state.client.early }.setRequest stream .refused)
          (state.server.hears stream (.error .bodyTooLong))
      else
        .next
          ((state.client.takes stream length).setRequest stream (.started fields (content ++ data)))
          none
    | _ => .next (state.client.takes stream length) none

/-- What a frame that is a piece does. -/
def receiveFrame (limits : Limits) (state : State Table) : Frame → Outcome Table
  | .data stream endStream data padding =>
    receiveData limits state stream endStream data (dataLength data padding)
  | .rstStream stream _ => receiveReset state stream
  | .settings settings => receiveSettings state settings
  | .settingsAck => .next state.client none
  | .pushPromise .. => .error .protocolError
  | .ping ack data =>
    if ack = true then .next state.client none
    else .next { state.client with pings := state.client.pings ++ [data] } none
  | .goaway .. => .next state.client none
  | .windowUpdate stream increment => receiveWindowUpdate state stream increment
  | .priority .. => .next state.client none
  | .unknown .. => .next state.client none
  | .headers .. => .error .protocolError
  | .continuation .. => .error .protocolError

/-- What a piece of the client does. -/
def receive (limits : Limits) (state : State hpack.Table) (piece : Piece) : Outcome hpack.Table :=
  if state.client.started = false ∧ ∀ settings, piece ≠ .frame (.settings settings) then
    .error .protocolError
  else
    match piece with
    | .block stream endStream block => receiveBlock limits state stream endStream block
    | .frame frame => receiveFrame limits state frame

/-- What a frame of the client does, and the requests that it completes. -/
def receiveRaw (limits : Limits) (reading : Reading hpack.Table) (raw : RawFrame) :
    Reading hpack.Table × Option (Nat × Except Refusal Request) :=
  if serverSettings.maxFrameSize < raw.payload.length then
    if sizeErrorEndsConnection raw then ({ reading with failed := true }, none)
    else (reading.streamError raw.stream, none)
  else
    match readFrame raw with
    | .error (.connection _) => ({ reading with failed := true }, none)
    | .error (.stream stream _) => (reading.streamError stream, none)
    | .ok frame =>
      match assemble reading.receiving frame with
      | .error _ => ({ reading with failed := true }, none)
      | .ok (receiving, none) => ({ reading with receiving }, none)
      | .ok (receiving, some piece) =>
        match receive limits reading.state piece with
        | .error _ => ({ reading with receiving, failed := true }, none)
        | .next client arrived =>
          ({ reading with receiving, state := { reading.state with client } }, arrived)

/-- What frames of the client do, one after the other, until a connection error. -/
def receiveFrames (limits : Limits) (reading : Reading hpack.Table) :
    List (RawFrame × Bytes) → Reading hpack.Table × List (Nat × Except Refusal Request)
  | [] => (reading, [])
  | (raw, _) :: frames =>
    if reading.failed then (reading, [])
    else
      let (next, arrived) := receiveRaw limits reading raw
      let (last, more) := receiveFrames limits next frames
      (last, arrived.toList ++ more)

/-- What octets of the client do, and the requests that they complete. -/
def receiveOctets (limits : Limits) (reading : Reading hpack.Table) (octets : Bytes) :
    Reading hpack.Table × List (Nat × Except Refusal Request) :=
  if reading.failed then (reading, [])
  else
    let arrived : Reading hpack.Table :=
      { reading with received := reading.received ++ octets }.afterPreface
    if arrived.failed || !arrived.prefaced then (arrived, [])
    else
      let (frames, left) := rawFrames arrived.received
      receiveFrames limits { arrived with received := left } frames

/-! ## What the server sends -/

/-- What a frame of the server does, and the parts of responses that it shows to the client. -/
def sendRaw (reading : Reading hpack.Table) (raw : RawFrame) (octets : Bytes) :
    Reading hpack.Table × List (Nat × Part) :=
  match readFrame raw with
  | .error _ => ({ reading with junk := true }, [])
  | .ok frame =>
    if frame.encode = octets ∧ MaySend reading.state frame then
      match assemble reading.sending frame with
      | .error _ => ({ reading with junk := true }, [])
      | .ok (sending, none) => ({ reading with sending }, [])
      | .ok (sending, some piece) =>
        match sendPiece reading.state piece with
        | none => ({ reading with junk := true }, [])
        | some (server, parts) =>
          ({ reading with sending, state := { reading.state with server } }, parts)
    else ({ reading with junk := true }, [])

/-- What frames of the server do, one after the other, until one that it may not send. -/
def sendFrames (connection : Conn) (reading : Reading hpack.Table) :
    List (RawFrame × Bytes) → Reading hpack.Table × List Event
  | [] => (reading, [])
  | (raw, octets) :: frames =>
    if reading.junk then (reading, [])
    else
      let (next, parts) := sendRaw reading raw octets
      let (last, more) := sendFrames connection next frames
      (last, sentEvent connection next.junk parts ++ more)

/-- What octets of the server do, and what they add to the history. -/
def sendOctets (connection : Conn) (reading : Reading hpack.Table) (octets : Bytes) :
    Reading hpack.Table × List Event :=
  if reading.junk then (reading, [])
  else
    let (frames, left) := rawFrames (reading.sent ++ octets)
    sendFrames connection { reading with sent := left } frames

/-! ## The history -/

/-- The HTTP events of the network events `history`, after `readings`. -/
def h2From (limits : Limits) (readings : Conn → Reading hpack.Table) : List NetEvent → List Event
  | [] => []
  | .recv connection octets :: history =>
    let (reading, arrived) := receiveOctets limits (readings connection) octets
    arrived.map (arrivedEvent connection) ++
      h2From limits (fun other => if other = connection then reading else readings other) history
  | .send connection octets :: history =>
    let (reading, events) := sendOctets connection (readings connection) octets
    events ++
      h2From limits (fun other => if other = connection then reading else readings other) history
  | .accept _ :: history => h2From limits readings history
  | .close _ :: history => h2From limits readings history

end Wandler.H2.Run

namespace Wandler.H2

/-- The HTTP history of a history of octets, for a server with the limits `limits` whose connections
all speak HTTP/2 with HPACK: `h2Of limits hpack`, as a program. -/
def h2Run (limits : Limits) (history : List NetEvent) : List Event :=
  Run.h2From limits (fun _ => Reading.initial hpack) history

end Wandler.H2

namespace Wandler.H2.Run

variable {limits : Limits} {Table : Type}

/-! ## The program is the specification -/

theorem receiveBlock_eq (state : State hpack.Table) (stream : Nat) (endStream : Bool)
    (block : Bytes) :
    receiveBlock limits state stream endStream block =
      H2.receiveBlock limits hpack state stream endStream block := by
  unfold receiveBlock H2.receiveBlock
  simp only [decode_hpack, arrival_eq_readRequest]
  cases Hpack.decode serverSettings.headerTableSize state.client.decoder block with
  | none => rfl
  | some result => rfl

theorem receiveData_eq (state : State Table) (stream : Nat) (endStream : Bool) (data : Bytes)
    (length : Nat) :
    receiveData limits state stream endStream data length =
      H2.receiveData limits state stream endStream data length := by
  unfold receiveData H2.receiveData
  simp only [arrival_eq_readRequest]
  rfl

theorem receiveFrame_eq (state : State Table) (frame : Frame) :
    receiveFrame limits state frame = H2.receiveFrame limits state frame := by
  cases frame <;> simp only [receiveFrame, H2.receiveFrame, receiveData_eq]

/-- The program does what `receive` does. -/
theorem receive_eq (state : State hpack.Table) (piece : Piece) :
    receive limits state piece = H2.receive limits hpack state piece := by
  unfold receive H2.receive
  by_cases first : state.client.started = false ∧ ∀ settings, piece ≠ .frame (.settings settings)
  · rw [ite_eq_left first, ite_eq_left first]
  · rw [ite_eq_right first, ite_eq_right first]
    cases piece with
    | block stream endStream block => exact receiveBlock_eq state stream endStream block
    | frame frame => exact receiveFrame_eq state frame

theorem receiveRaw_eq (reading : Reading hpack.Table) (raw : RawFrame) :
    receiveRaw limits reading raw = H2.receiveRaw limits hpack reading raw := by
  unfold receiveRaw H2.receiveRaw
  by_cases large : serverSettings.maxFrameSize < raw.payload.length
  · rw [ite_eq_left large, ite_eq_left large]
  · rw [ite_eq_right large, ite_eq_right large]
    cases readFrame raw with
    | error code => cases code <;> rfl
    | ok frame =>
      dsimp only
      cases assemble reading.receiving frame with
      | error code => rfl
      | ok result =>
        obtain ⟨receiving, piece⟩ := result
        cases piece with
        | none => rfl
        | some piece =>
          dsimp only
          rw [receive_eq]
          cases H2.receive limits hpack reading.state piece <;> rfl

theorem receiveFrames_eq (frames : List (RawFrame × Bytes)) :
    ∀ reading : Reading hpack.Table,
      receiveFrames limits reading frames = H2.receiveFrames limits hpack reading frames := by
  induction frames with
  | nil => exact fun _ => rfl
  | cons frame frames ih =>
    intro reading
    obtain ⟨raw, octets⟩ := frame
    unfold receiveFrames H2.receiveFrames
    by_cases failed : reading.failed = true
    · rw [ite_eq_left failed, ite_eq_left failed]
    · rw [ite_eq_right failed, ite_eq_right failed]
      dsimp only
      rw [receiveRaw_eq, ih]

theorem receiveOctets_eq (reading : Reading hpack.Table) (octets : Bytes) :
    receiveOctets limits reading octets = reading.receive limits hpack octets := by
  unfold receiveOctets Reading.receive
  by_cases failed : reading.failed = true
  · rw [ite_eq_left failed, ite_eq_left failed]
  · rw [ite_eq_right failed, ite_eq_right failed]
    dsimp only
    rw [receiveFrames_eq]

theorem sendRaw_eq (reading : Reading hpack.Table) (raw : RawFrame) (octets : Bytes) :
    sendRaw reading raw octets = H2.sendRaw hpack reading raw octets := by
  unfold sendRaw H2.sendRaw
  simp only [send_eq_sendPiece]
  cases readFrame raw with
  | error code => rfl
  | ok frame =>
    dsimp only
    by_cases may : frame.encode = octets ∧ MaySend reading.state frame
    · rw [ite_eq_left may, ite_eq_left may]
      cases assemble reading.sending frame with
      | error code => rfl
      | ok result =>
        obtain ⟨sending, piece⟩ := result
        cases piece with
        | none => rfl
        | some piece =>
          dsimp only
          cases sendPiece reading.state piece with
          | none => rfl
          | some result => rfl
    · rw [ite_eq_right may, ite_eq_right may]

theorem sendFrames_eq (connection : Conn) (frames : List (RawFrame × Bytes)) :
    ∀ reading : Reading hpack.Table,
      sendFrames connection reading frames = H2.sendFrames hpack connection reading frames := by
  induction frames with
  | nil => exact fun _ => rfl
  | cons frame frames ih =>
    intro reading
    obtain ⟨raw, octets⟩ := frame
    unfold sendFrames H2.sendFrames
    by_cases junk : reading.junk = true
    · rw [ite_eq_left junk, ite_eq_left junk]
    · rw [ite_eq_right junk, ite_eq_right junk]
      dsimp only
      rw [sendRaw_eq, ih]

theorem sendOctets_eq (connection : Conn) (reading : Reading hpack.Table) (octets : Bytes) :
    sendOctets connection reading octets = reading.send hpack connection octets := by
  unfold sendOctets Reading.send
  by_cases junk : reading.junk = true
  · rw [ite_eq_left junk, ite_eq_left junk]
  · rw [ite_eq_right junk, ite_eq_right junk]
    dsimp only
    rw [sendFrames_eq]

theorem h2From_eq (history : List NetEvent) :
    ∀ readings : Conn → Reading hpack.Table,
      h2From limits readings history = H2.h2From limits hpack readings history := by
  induction history with
  | nil => exact fun _ => rfl
  | cons event history ih =>
    intro readings
    cases event with
    | accept connection => exact ih readings
    | close connection => exact ih readings
    | recv connection octets => simp only [h2From, H2.h2From, receiveOctets_eq, ih]
    | send connection octets => simp only [h2From, H2.h2From, sendOctets_eq, ih]

end Wandler.H2.Run

namespace Wandler.H2

/-- The program computes the HTTP history of connections that speak HTTP/2 with HPACK. -/
theorem h2Run_eq (limits : Limits) (history : List NetEvent) :
    h2Run limits history = h2Of limits hpack history :=
  Run.h2From_eq history _

end Wandler.H2
