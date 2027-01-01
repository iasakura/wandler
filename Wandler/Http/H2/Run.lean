/-
The HTTP history of connections that speak HTTP/2, as a program.

`h2Of hpack` (`Wandler/Http/H2/History.lean`) is defined from the rules of a connection, and three
of its parts are no programs: the header compression is an argument, the request of a header
section and what a piece of the server does are taken from relations with the axiom of choice, and
one rule asks a question of every stream.

`h2Run` is the same function with a program for each part: the decoder of HPACK
(`Hpack.decode`), `readRequest`, `sendPiece`, and a search of the streams that the client has
opened. `h2Run_eq` says that it is `h2Of hpack`. So `h2Of hpack` can be run on octets, as `httpOf`
can for HTTP/1.1.

The functions here are those of `ConnectionFacts.lean` and `History.lean` again, with these parts
in place of the others. They need no review.
-/
module

public import Wandler.Http.H2.Send

@[expose] public section

namespace Wandler.H2.Run

variable {Table : Type}

/-! ## Decisions -/

instance (goaway : Option Nat) (stream : Nat) :
    Decidable (∃ last, goaway = some last ∧ last < stream) :=
  match goaway with
  | none => .isFalse (by rintro ⟨_, h, _⟩; cases h)
  | some last =>
    if below : last < stream then .isTrue ⟨last, rfl, below⟩
    else .isFalse (by rintro ⟨_, same, isBelow⟩; cases same; exact below isBelow)

instance (state : State Table) (stream : Nat) : Decidable (state.Discards stream) := by
  unfold State.Discards; infer_instance

/-- The piece is a SETTINGS frame. -/
def isSettings : Piece → Bool
  | .frame (.settings _) => true
  | _ => false

instance (piece : Piece) : Decidable (∀ settings, piece ≠ .frame (.settings settings)) :=
  decidable_of_iff (isSettings piece = false) (by
    cases piece with
    | block => simp [isSettings]
    | frame frame => cases frame <;> simp [isSettings])

instance : (padding : Option Bytes) → Decidable (ZeroPadding padding)
  | none => .isTrue trivial
  | some padding =>
    inferInstanceAs (Decidable (padding.length < 256 ∧ ∀ octet ∈ padding, octet = 0))

instance (frame : Frame) : Decidable frame.Sendable := by
  cases frame <;> dsimp only [Frame.Sendable] <;> infer_instance

instance (state : State Table) (frame : Frame) : Decidable (MaySend state frame) := by
  unfold MaySend; infer_instance

/-- `Receives.badSettings`: a stream whose window the new settings of the client make too large.
The streams up to the last one that the client has opened are all that a connection has. -/
def windowTooLarge (state : State Table) (client : Settings) : Bool :=
  (List.range (state.lastStream + 1)).any fun identifier =>
    match state.streams identifier with
    | some stream =>
      decide (maxWindow <
        stream.window + ((client.initialWindowSize : Int) - state.client.initialWindowSize))
    | none => false

theorem windowTooLarge_iff {state : State Table} {client : Settings}
    (known : ∀ identifier stream, state.streams identifier = some stream →
      identifier ≤ state.lastStream) :
    windowTooLarge state client = true ↔
      ∃ identifier stream, state.streams identifier = some stream ∧
        maxWindow <
          stream.window + ((client.initialWindowSize : Int) - state.client.initialWindowSize) := by
  unfold windowTooLarge
  rw [List.any_eq_true]
  constructor
  · rintro ⟨identifier, -, tooLarge⟩
    split at tooLarge
    · next stream isStream => exact ⟨identifier, stream, isStream, of_decide_eq_true tooLarge⟩
    · cases tooLarge
  · rintro ⟨identifier, stream, isStream, tooLarge⟩
    refine ⟨identifier, List.mem_range.2 (Nat.lt_succ_of_le (known identifier stream isStream)),
      ?_⟩
    rw [isStream]
    exact decide_eq_true tooLarge

/-! ## What the client sends -/

/-- What a field block does. -/
def receiveBlock (state : State hpack.Table) (stream : Nat) (endStream : Bool) (block : Bytes) :
    Outcome hpack.Table :=
  match Hpack.decode serverSettings.headerTableSize state.decoder block with
  | none => .error .compressionError
  | some (fields, decoder) =>
    match state.streams stream with
    | none =>
      if state.Idle stream then
        if byClient stream then
          if ∃ last, state.goaway = some last ∧ last < stream then
            .next { state with decoder, lastStream := stream } none
          else if endStream = true then
            .next
              ({ state with decoder, lastStream := stream }.setStream stream
                (some ⟨if (readRequest fields []).isSome then .ended else .refused, .none,
                  state.client.initialWindowSize⟩))
              (some (stream, readRequest fields []))
          else
            .next
              ({ state with decoder, lastStream := stream }.setStream stream
                (some ⟨.started fields [], .none, state.client.initialWindowSize⟩))
              none
        else .error .protocolError
      else if state.Discards stream then .next { state with decoder } none
      else .error .protocolError
    | some found =>
      match found.request with
      | .started requestFields content =>
        if endStream = true then
          .next
            ({ state with decoder }.setStream stream
              { found with
                request :=
                  if (if IsTrailerSection fields then readRequest requestFields content
                    else none).isSome then .ended else .refused }.closedIfEnded)
            (some (stream,
              if IsTrailerSection fields then readRequest requestFields content else none))
        else
          .next
            ({ state with decoder }.setStream stream (some { found with request := .refused }))
            (some (stream, none))
      | _ => .next { state with decoder } none

/-- What a DATA frame does. -/
def receiveData (state : State Table) (stream : Nat) (endStream : Bool) (data : Bytes) :
    Outcome Table :=
  if state.Idle stream then .error .protocolError
  else
    match state.streams stream with
    | none => .next state none
    | some found =>
      match found.request with
      | .started fields content =>
        if endStream = true then
          .next
            (state.setStream stream
              { found with
                request :=
                  if (readRequest fields (content ++ data)).isSome then .ended
                  else .refused }.closedIfEnded)
            (some (stream, readRequest fields (content ++ data)))
        else
          .next
            (state.setStream stream
              (some { found with request := .started fields (content ++ data) }))
            none
      | _ => .next state none

/-- What a SETTINGS frame does. -/
def receiveSettings (state : State Table) (settings : List (Nat × Nat)) : Outcome Table :=
  match state.client.setAll settings with
  | .error code => .error code
  | .ok client =>
    if windowTooLarge state client = true then .error .flowControlError
    else
      .next
        ({ state with
            clientStarted := true, client,
            unacknowledged := state.unacknowledged ++ [client.headerTableSize] }.adjustWindows
          ((client.initialWindowSize : Int) - state.client.initialWindowSize))
        none

/-- What a WINDOW_UPDATE frame does. -/
def receiveWindowUpdate (state : State Table) (stream increment : Nat) : Outcome Table :=
  if stream = 0 then
    if state.window + increment ≤ maxWindow then
      .next { state with window := state.window + increment } none
    else .error .flowControlError
  else if state.Idle stream then .error .protocolError
  else
    match state.streams stream with
    | none => .next state none
    | some found =>
      if found.window + increment ≤ maxWindow then
        .next (state.setStream stream (some { found with window := found.window + increment }))
          none
      else .next (state.setStream stream (some { found with request := .failed })) none

/-- What a frame that is a piece does. -/
def receiveFrame (state : State Table) : Frame → Outcome Table
  | .data stream endStream data _ => receiveData state stream endStream data
  | .rstStream stream _ =>
    if state.Idle stream then .error .protocolError else .next (state.setStream stream none) none
  | .settings settings => receiveSettings state settings
  | .settingsAck => .next state none
  | .pushPromise .. => .error .protocolError
  | .ping ack data =>
    if ack = true then .next state none
    else .next { state with pings := state.pings ++ [data] } none
  | .goaway .. => .next state none
  | .windowUpdate stream increment => receiveWindowUpdate state stream increment
  | .priority .. => .next state none
  | .unknown .. => .next state none
  | .headers .. => .error .protocolError
  | .continuation .. => .error .protocolError

/-- What a piece of the client does. -/
def receive (state : State hpack.Table) (piece : Piece) : Outcome hpack.Table :=
  if state.clientStarted = false ∧ ∀ settings, piece ≠ .frame (.settings settings) then
    .error .protocolError
  else
    match piece with
    | .block stream endStream block => receiveBlock state stream endStream block
    | .frame frame => receiveFrame state frame

/-- What a frame of the client does, and the requests that it completes. -/
def receiveRaw (reading : Reading hpack.Table) (raw : RawFrame) :
    Reading hpack.Table × Option (Nat × Option Request) :=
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
        match receive reading.state piece with
        | .error _ => ({ reading with receiving, failed := true }, none)
        | .next state arrived => ({ reading with receiving, state }, arrived)

/-- What frames of the client do, one after the other, until a connection error. -/
def receiveFrames (reading : Reading hpack.Table) :
    List (RawFrame × Bytes) → Reading hpack.Table × List (Nat × Option Request)
  | [] => (reading, [])
  | (raw, _) :: frames =>
    if reading.failed then (reading, [])
    else
      let (next, arrived) := receiveRaw reading raw
      let (last, more) := receiveFrames next frames
      (last, arrived.toList ++ more)

/-- What octets of the client do, and the requests that they complete. -/
def receiveOctets (reading : Reading hpack.Table) (octets : Bytes) :
    Reading hpack.Table × List (Nat × Option Request) :=
  if reading.failed then (reading, [])
  else
    let arrived : Reading hpack.Table :=
      { reading with received := reading.received ++ octets }.afterPreface
    if arrived.failed || !arrived.prefaced then (arrived, [])
    else
      let (frames, left) := rawFrames arrived.received
      receiveFrames { arrived with received := left } frames

/-! ## What the server sends -/

/-- What a frame of the server does, and the response that it completes. -/
def sendRaw (reading : Reading hpack.Table) (raw : RawFrame) (octets : Bytes) :
    Reading hpack.Table × Option (Nat × Response) :=
  match readFrame raw with
  | .error _ => ({ reading with junk := true }, none)
  | .ok frame =>
    if frame.encode = octets ∧ MaySend reading.state frame then
      match assemble reading.sending frame with
      | .error _ => ({ reading with junk := true }, none)
      | .ok (sending, none) => ({ reading with sending }, none)
      | .ok (sending, some piece) =>
        match sendPiece reading.state piece with
        | none => ({ reading with junk := true }, none)
        | some (state, response) => ({ reading with sending, state }, response)
    else ({ reading with junk := true }, none)

/-- What frames of the server do, one after the other, until one that it may not send. -/
def sendFrames (connection : Conn) (reading : Reading hpack.Table) :
    List (RawFrame × Bytes) → Reading hpack.Table × List Event
  | [] => (reading, [])
  | (raw, octets) :: frames =>
    if reading.junk then (reading, [])
    else
      let (next, response) := sendRaw reading raw octets
      let (last, more) := sendFrames connection next frames
      (last, sentEvent connection next.junk response ++ more)

/-- What octets of the server do, and what they add to the history. -/
def sendOctets (connection : Conn) (reading : Reading hpack.Table) (octets : Bytes) :
    Reading hpack.Table × List Event :=
  if reading.junk then (reading, [])
  else
    let (frames, left) := rawFrames (reading.sent ++ octets)
    sendFrames connection { reading with sent := left } frames

/-! ## The history -/

/-- The HTTP events of the network events `history`, after `readings`. -/
def h2From (readings : Conn → Reading hpack.Table) : List NetEvent → List Event
  | [] => []
  | .recv connection octets :: history =>
    let (reading, arrived) := receiveOctets (readings connection) octets
    arrived.map (arrivedEvent connection) ++
      h2From (fun other => if other = connection then reading else readings other) history
  | .send connection octets :: history =>
    let (reading, events) := sendOctets connection (readings connection) octets
    events ++
      h2From (fun other => if other = connection then reading else readings other) history
  | .accept _ :: history => h2From readings history
  | .close _ :: history => h2From readings history

end Wandler.H2.Run

namespace Wandler.H2

/-- The HTTP history of a history of octets, for a server whose connections all speak HTTP/2 with
HPACK: `h2Of hpack`, as a program. -/
def h2Run (history : List NetEvent) : List Event :=
  Run.h2From (fun _ => Reading.initial hpack) history

end Wandler.H2

namespace Wandler.H2.Run

variable {Table : Type}

/-! ## The program is the specification -/

theorem receiveBlock_eq (state : State hpack.Table) (stream : Nat) (endStream : Bool)
    (block : Bytes) :
    receiveBlock state stream endStream block =
      H2.receiveBlock hpack state stream endStream block := by
  unfold receiveBlock H2.receiveBlock
  simp only [decode_hpack, arrival_eq_readRequest]
  cases Hpack.decode serverSettings.headerTableSize state.decoder block with
  | none => rfl
  | some result =>
    obtain ⟨fields, decoder⟩ := result
    dsimp only
    cases state.streams stream with
    | none =>
      dsimp only
      by_cases idle : state.Idle stream <;> by_cases client : byClient stream <;>
        by_cases goaway : ∃ last, state.goaway = some last ∧ last < stream <;>
        by_cases discards : state.Discards stream <;>
        simp only [idle, client, goaway, discards, ↓reduceIte] <;> rfl
    | some found => rfl

theorem receiveData_eq (state : State Table) (stream : Nat) (endStream : Bool) (data : Bytes) :
    receiveData state stream endStream data = H2.receiveData state stream endStream data := by
  unfold receiveData H2.receiveData
  simp only [arrival_eq_readRequest]
  rfl

theorem receiveSettings_eq {state : State Table}
    (known : ∀ identifier stream, state.streams identifier = some stream →
      identifier ≤ state.lastStream) (settings : List (Nat × Nat)) :
    receiveSettings state settings = H2.receiveSettings state settings := by
  unfold receiveSettings H2.receiveSettings
  cases state.client.setAll settings with
  | error code => rfl
  | ok client =>
    dsimp only
    by_cases tooLarge : windowTooLarge state client = true
    · have found := (windowTooLarge_iff known).1 tooLarge
      simp only [tooLarge, found, ↓reduceIte]
    · rw [ite_eq_right tooLarge,
        ite_eq_right fun found => tooLarge ((windowTooLarge_iff known).2 found)]

theorem receiveWindowUpdate_eq (state : State Table) (stream increment : Nat) :
    receiveWindowUpdate state stream increment = H2.receiveWindowUpdate state stream increment :=
  rfl

theorem receiveFrame_eq {state : State Table}
    (known : ∀ identifier stream, state.streams identifier = some stream →
      identifier ≤ state.lastStream) (frame : Frame) :
    receiveFrame state frame = H2.receiveFrame state frame := by
  cases frame <;>
    simp only [receiveFrame, H2.receiveFrame, receiveData_eq, receiveSettings_eq known,
      receiveWindowUpdate_eq]

/-- The program does what `receive` does, on a state whose streams the client has opened. -/
theorem receive_eq {state : State hpack.Table}
    (known : ∀ identifier stream, state.streams identifier = some stream →
      identifier ≤ state.lastStream) (piece : Piece) :
    receive state piece = H2.receive hpack state piece := by
  unfold receive H2.receive
  by_cases first : state.clientStarted = false ∧ ∀ settings, piece ≠ .frame (.settings settings)
  · rw [ite_eq_left first, ite_eq_left first]
  · rw [ite_eq_right first, ite_eq_right first]
    cases piece with
    | block stream endStream block => exact receiveBlock_eq state stream endStream block
    | frame frame => exact receiveFrame_eq known frame

theorem receiveRaw_eq {reading : Reading hpack.Table}
    (known : ∀ identifier stream, reading.state.streams identifier = some stream →
      identifier ≤ reading.state.lastStream) (raw : RawFrame) :
    receiveRaw reading raw = H2.receiveRaw hpack reading raw := by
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
          rw [receive_eq known]
          cases H2.receive hpack reading.state piece <;> rfl

theorem receiveFrames_eq {connection : Conn} (frames : List (RawFrame × Bytes)) :
    ∀ {reading : Reading hpack.Table} {H : List Event}, Tracks connection reading.state H →
      receiveFrames reading frames = H2.receiveFrames hpack reading frames := by
  induction frames with
  | nil => exact fun _ => rfl
  | cons frame frames ih =>
    intro reading H tracked
    obtain ⟨raw, octets⟩ := frame
    unfold receiveFrames H2.receiveFrames
    rw [receiveRaw_eq tracked.known]
    by_cases failed : reading.failed = true
    · rw [ite_eq_left failed, ite_eq_left failed]
    · rw [ite_eq_right failed, ite_eq_right failed]
      dsimp only
      rw [ih (tracked.receiveRaw raw).1]

theorem receiveOctets_eq {connection : Conn} {reading : Reading hpack.Table} {H : List Event}
    (tracked : Tracks connection reading.state H) (octets : Bytes) :
    receiveOctets reading octets = reading.receive hpack octets := by
  unfold receiveOctets Reading.receive
  by_cases failed : reading.failed = true
  · rw [ite_eq_left failed, ite_eq_left failed]
  · rw [ite_eq_right failed, ite_eq_right failed]
    dsimp only
    have prefaced : Tracks connection
        ({ reading with received := reading.received ++ octets }.afterPreface).state H := by
      rw [afterPreface_state]; exact tracked
    split
    · rfl
    · exact receiveFrames_eq _ prefaced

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
      (∀ connection, ∃ H, Tracks connection (readings connection).state H) →
      h2From readings history = H2.h2From hpack readings history := by
  induction history with
  | nil => exact fun _ _ => rfl
  | cons event history ih =>
    intro readings tracked
    cases event with
    | accept connection => exact ih readings tracked
    | close connection => exact ih readings tracked
    | recv connection octets =>
      obtain ⟨H, here⟩ := tracked connection
      simp only [h2From, H2.h2From, receiveOctets_eq here]
      rw [ih]
      intro other
      by_cases same : other = connection
      · subst same
        rw [ite_eq_left rfl]
        exact ⟨_, (here.receive octets).1⟩
      · rw [ite_eq_right same]
        exact tracked other
    | send connection octets =>
      obtain ⟨H, here⟩ := tracked connection
      simp only [h2From, H2.h2From, sendOctets_eq]
      rw [ih]
      intro other
      by_cases same : other = connection
      · subst same
        rw [ite_eq_left rfl]
        exact ⟨_, (here.send octets).1⟩
      · rw [ite_eq_right same]
        exact tracked other

end Wandler.H2.Run

namespace Wandler.H2

/-- The program computes the HTTP history of connections that speak HTTP/2 with HPACK. -/
theorem h2Run_eq (history : List NetEvent) : h2Run history = h2Of hpack history :=
  Run.h2From_eq history _ fun connection => ⟨[], tracks_initial hpack connection⟩

end Wandler.H2
