/-
The HTTP history of connections that speak HTTP/2: the requests that arrive and the responses that
leave, read off the octets that the server receives and sends (RFC 9113).

`h2Of limits hpack history` is for HTTP/2 what `httpOf limits history` is for HTTP/1.1. A request
arrives when the last octet of the frame that ends it is received, and it has the name
`⟨connection, stream⟩`. A message that is refused arrives when the last octet of the frame that
decides this is received.
A response leaves when the last octet of the frame that ends it is sent.

What a frame means depends on the frames before it in both directions, so a connection is read
with a state, `Reading`, one frame at a time:

* `receiveRaw` is what a frame of the client does. The rules that are about the whole connection
  are in `Wandler/Http/H2/Connection.lean` (`Receives`, through the function `receive`). Here are
  those that come before them: the size of a frame (4.2), its layout (`readFrame`), and how frames
  make a field block (`assemble`).
* `sendRaw` is what a frame of the server does. The server may send the octets of a frame that
  `Sends` allows, and nothing else.

The header compression is an argument, and the functions use the axiom of choice, so `h2Of` is no
program. With HPACK as the header compression, `h2Run` in `Wandler/Http/H2/Run.lean` is the same
function as a program.
-/
module

public import Wandler.Http.History
public import Wandler.Http.H2.FrameFacts
public import Wandler.Http.H2.ConnectionFacts

@[expose] public section

namespace Wandler.H2

variable {Table : Type}

/-! ## Octets as frames -/

/-- The whole frames at the start of `octets`, each with its octets, and the octets after them.
A frame has at least nine octets, so `fuel` frames are all of them if `fuel` is the number of the
octets. -/
def rawFramesWith : (fuel : Nat) → Bytes → List (RawFrame × Bytes) × Bytes
  | 0, octets => ([], octets)
  | fuel + 1, octets =>
    match readRaw octets with
    | none => ([], octets)
    | some (raw, rest) =>
      ((raw, octets.take (octets.length - rest.length)) :: (rawFramesWith fuel rest).1,
        (rawFramesWith fuel rest).2)

/-- The whole frames at the start of a stream of octets, each with its octets, and the octets after
them, which are not a whole frame yet. -/
def rawFrames (octets : Bytes) : List (RawFrame × Bytes) × Bytes :=
  rawFramesWith octets.length octets

/-! ## The state of the reading -/

/-- 5.4.2: a stream error. If the stream has a request that has not arrived, it does not arrive, and
what the client sends on the stream after it is discarded. A request that has arrived has
arrived. -/
def ClientSide.failStream (client : ClientSide Table) (stream : Nat) : ClientSide Table :=
  match client.requests stream with
  | some (.started _ _) => client.setRequest stream .failed
  | _ => client

/-- What the octets of a connection have been read as, so far. -/
structure Reading (Table : Type) where
  /-- The state of the connection. -/
  state : State Table
  /-- 3.4: the client's preface has arrived. -/
  prefaced : Bool := false
  /-- The octets of the client after its last whole frame. -/
  received : Bytes := []
  /-- 4.3: a field block of the client that END_HEADERS has not ended. -/
  receiving : Option Unfinished := none
  /-- 5.4.1: the client has made a connection error. Nothing that it sends after it is read. -/
  failed : Bool := false
  /-- The octets of the server after its last whole frame. -/
  sent : Bytes := []
  /-- 4.3: a field block of the server that END_HEADERS has not ended. -/
  sending : Option Unfinished := none
  /-- The server has sent what it may not send. Nothing that it sends after it is read. -/
  junk : Bool := false

/-- A connection that is accepted. -/
def Reading.initial (hpack : Compression) : Reading hpack.Table := { state := .initial hpack }

/-! ## What the client sends -/

/-- 4.2: "A frame size error in a frame that could alter the state of the entire connection MUST be
treated as a connection error (Section 5.4.1); this includes any frame carrying a field block
(Section 4.3) (that is, HEADERS, PUSH_PROMISE, and CONTINUATION), a SETTINGS frame, and any frame
with a stream identifier of 0." -/
def sizeErrorEndsConnection (raw : RawFrame) : Bool :=
  raw.type = 0x01 || raw.type = 0x05 || raw.type = 0x09 || raw.type = 0x04 || raw.stream = 0

/-- 5.4.2: a stream error of a frame. 6.2: in the middle of a field block it is a connection
error, as every frame is that does not continue the block, and "If a frame causes a connection
error, that error MUST be reported" (5.4). -/
def Reading.streamError (reading : Reading Table) (stream : Nat) : Reading Table :=
  if reading.receiving.isSome then { reading with failed := true }
  else
    { reading with
      state := { reading.state with client := reading.state.client.failStream stream } }

/-- What a frame of the client does, and the requests that it completes: the stream, with the
request, or with the reason if what has arrived is no request that Wandler serves. -/
noncomputable def receiveRaw (limits : Limits) (hpack : Compression)
    (reading : Reading hpack.Table) (raw : RawFrame) :
    Reading hpack.Table × Option (Nat × Except Refusal Request) :=
  -- 4.2: "An endpoint MUST send an error code of FRAME_SIZE_ERROR if a frame exceeds the size
  -- defined in SETTINGS_MAX_FRAME_SIZE".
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
        match receive limits hpack reading.state piece with
        | .error _ => ({ reading with receiving, failed := true }, none)
        | .next client arrived =>
          ({ reading with receiving, state := { reading.state with client } }, arrived)

/-- What frames of the client do, one after the other, until a connection error. -/
noncomputable def receiveFrames (limits : Limits) (hpack : Compression)
    (reading : Reading hpack.Table) :
    List (RawFrame × Bytes) → Reading hpack.Table × List (Nat × Except Refusal Request)
  | [] => (reading, [])
  | (raw, _) :: frames =>
    if reading.failed then (reading, [])
    else
      let (next, arrived) := receiveRaw limits hpack reading raw
      let (last, more) := receiveFrames limits hpack next frames
      (last, arrived.toList ++ more)

/-- 3.4: "The client connection preface starts with a sequence of 24 octets … Clients and servers
MUST treat an invalid connection preface as a connection error". The octets of the client, once
the preface is read off them, or a connection error if they do not begin with it. While they may
still become the preface, nothing is read. -/
def Reading.afterPreface (reading : Reading Table) : Reading Table :=
  if reading.prefaced then reading
  else if clientPreface <+: reading.received then
    { reading with prefaced := true, received := reading.received.drop clientPreface.length }
  else if reading.received <+: clientPreface then reading
  else { reading with failed := true }

/-- What octets of the client do, and the requests that they complete. -/
noncomputable def Reading.receive (limits : Limits) (hpack : Compression)
    (reading : Reading hpack.Table) (octets : Bytes) :
    Reading hpack.Table × List (Nat × Except Refusal Request) :=
  if reading.failed then (reading, [])
  else
    let arrived : Reading hpack.Table :=
      { reading with received := reading.received ++ octets }.afterPreface
    if arrived.failed || !arrived.prefaced then (arrived, [])
    else
      let (frames, left) := rawFrames arrived.received
      receiveFrames limits hpack { arrived with received := left } frames

/-! ## What the server sends -/

open Classical in
/-- What a piece of the server does, if the server may send it: the one thing that `Sends`
allows. -/
noncomputable def send (hpack : Compression) (state : State hpack.Table) (piece : Piece) :
    Option (ServerSide hpack.Table × List (Nat × Part)) :=
  if h : ∃ result : ServerSide hpack.Table × List (Nat × Part),
      Sends hpack state piece result.1 result.2 then some h.choose
  else none

open Classical in
/-- What a frame of the server does, and the parts of responses that it shows to the client. The
octets must be those of a frame that the server may send (`Frame.encode`, `MaySend`), and its
piece must be one that `Sends` allows. If not, the server has sent what it may not send. -/
noncomputable def sendRaw (hpack : Compression) (reading : Reading hpack.Table) (raw : RawFrame)
    (octets : Bytes) : Reading hpack.Table × List (Nat × Part) :=
  match readFrame raw with
  | .error _ => ({ reading with junk := true }, [])
  | .ok frame =>
    if frame.encode = octets ∧ MaySend reading.state frame then
      match assemble reading.sending frame with
      | .error _ => ({ reading with junk := true }, [])
      | .ok (sending, none) => ({ reading with sending }, [])
      | .ok (sending, some piece) =>
        match send hpack reading.state piece with
        | none => ({ reading with junk := true }, [])
        | some (server, parts) =>
          ({ reading with sending, state := { reading.state with server } }, parts)
    else ({ reading with junk := true }, [])

/-- The responses that are complete with these parts, as events of the connection `connection`. A
header section and content that have left are no events of this history. -/
def responsesOf (connection : Conn) : List (Nat × Part) → List Event
  | [] => []
  | (stream, .ended response) :: parts =>
    .resp ⟨connection, stream⟩ response :: responsesOf connection parts
  | _ :: parts => responsesOf connection parts

/-- What a frame of the server adds to the history of the connection `connection`. -/
def sentEvent (connection : Conn) (junk : Bool) (parts : List (Nat × Part)) : List Event :=
  responsesOf connection parts ++ if junk then [.junk ⟨connection, 0⟩] else []

/-- What frames of the server do, one after the other, until one that it may not send. -/
noncomputable def sendFrames (hpack : Compression) (connection : Conn)
    (reading : Reading hpack.Table) :
    List (RawFrame × Bytes) → Reading hpack.Table × List Event
  | [] => (reading, [])
  | (raw, octets) :: frames =>
    if reading.junk then (reading, [])
    else
      let (next, parts) := sendRaw hpack reading raw octets
      let (last, more) := sendFrames hpack connection next frames
      (last, sentEvent connection next.junk parts ++ more)

/-- What octets of the server do, and what they add to the history. -/
noncomputable def Reading.send (hpack : Compression) (connection : Conn)
    (reading : Reading hpack.Table) (octets : Bytes) : Reading hpack.Table × List Event :=
  if reading.junk then (reading, [])
  else
    let (frames, left) := rawFrames (reading.sent ++ octets)
    sendFrames hpack connection { reading with sent := left } frames

/-! ## The history -/

/-- The event of a request that arrives on the connection `connection`, or of a message that is no
request that Wandler serves, with the reason. -/
def arrivedEvent (connection : Conn) : Nat × Except Refusal Request → Event
  | (stream, .ok request) => .req ⟨connection, stream⟩ request
  | (stream, .error why) => .bad ⟨connection, stream⟩ why

/-- The HTTP events of the network events `history`, after `readings`. -/
noncomputable def h2From (limits : Limits) (hpack : Compression)
    (readings : Conn → Reading hpack.Table) :
    List NetEvent → List Event
  | [] => []
  | .recv connection octets :: history =>
    let (reading, arrived) := (readings connection).receive limits hpack octets
    arrived.map (arrivedEvent connection) ++
      h2From limits hpack (fun other => if other = connection then reading else readings other)
        history
  | .send connection octets :: history =>
    let (reading, events) := (readings connection).send hpack connection octets
    events ++
      h2From limits hpack (fun other => if other = connection then reading else readings other)
        history
  | .accept _ :: history => h2From limits hpack readings history
  | .close _ :: history => h2From limits hpack readings history

/-- The HTTP history of a history of octets, for a server with the limits `limits` whose connections
all speak HTTP/2. -/
noncomputable def h2Of (limits : Limits) (hpack : Compression) (history : List NetEvent) :
    List Event :=
  h2From limits hpack (fun _ => Reading.initial hpack) history

/-! ## The functions and the rules

The functions above are defined from the rules of `Receives` and `Sends`. These are the rules
again, for the functions: what a proof about a server uses. -/

variable {limits : Limits} {hpack : Compression}

theorem send_of_sends (unique : hpack.Unique) {state : State hpack.Table}
    {server : ServerSide hpack.Table} {piece : Piece} {parts : List (Nat × Part)}
    (h : Sends hpack state piece server parts) : send hpack state piece = some (server, parts) := by
  have found : ∃ result : ServerSide hpack.Table × List (Nat × Part),
      Sends hpack state piece result.1 result.2 := ⟨(server, parts), h⟩
  unfold send
  rw [dite_eq_left found]
  obtain ⟨sameServer, sameParts⟩ := Sends.unique unique found.choose_spec h
  exact congrArg some (Prod.ext sameServer sameParts)

theorem sends_of_send {state : State hpack.Table} {server : ServerSide hpack.Table}
    {piece : Piece} {parts : List (Nat × Part)}
    (h : send hpack state piece = some (server, parts)) : Sends hpack state piece server parts := by
  unfold send at h
  split at h
  · next found =>
    have spec := found.choose_spec
    rw [Option.some.inj h] at spec
    exact spec
  · cases h

/-- A frame of the client that is a piece does what `Receives` says. -/
theorem receiveRaw_of_receives (unique : hpack.Unique) {reading : Reading hpack.Table}
    {raw : RawFrame} {frame : Frame} {receiving : Option Unfinished} {piece : Piece}
    {client : ClientSide hpack.Table} {arrived : Option (Nat × Except Refusal Request)}
    (small : raw.payload.length ≤ serverSettings.maxFrameSize) (isFrame : IsFrame raw frame)
    (assembled : assemble reading.receiving frame = .ok (receiving, some piece))
    (receives : Receives limits hpack reading.state piece (.next client arrived)) :
    receiveRaw limits hpack reading raw =
      ({ reading with receiving, state := { reading.state with client } }, arrived) := by
  unfold receiveRaw
  rw [ite_eq_right (Nat.not_lt.2 small)]
  simp only [readFrame_of_isFrame isFrame, assembled, ← receives.eq_receive unique]

/-- A frame of the server that is a piece does what `Sends` says. -/
theorem sendRaw_of_sends (unique : hpack.Unique) {reading : Reading hpack.Table}
    {raw : RawFrame} {frame : Frame} {sending : Option Unfinished} {piece : Piece}
    {server : ServerSide hpack.Table} {parts : List (Nat × Part)}
    (isFrame : IsFrame raw frame) (maySend : MaySend reading.state frame)
    (assembled : assemble reading.sending frame = .ok (sending, some piece))
    (sends : Sends hpack reading.state piece server parts) :
    sendRaw hpack reading raw frame.encode =
      ({ reading with sending, state := { reading.state with server } }, parts) := by
  unfold sendRaw
  simp only [readFrame_of_isFrame isFrame, assembled, send_of_sends unique sends]
  rw [ite_eq_left ⟨rfl, maySend⟩]

end Wandler.H2
