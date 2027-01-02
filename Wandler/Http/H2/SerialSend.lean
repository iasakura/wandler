/-
What a server sends on a connection of HTTP/2, by what it keeps of it (`Serial`).

Each theorem is one thing that the program sends. It says that the program may send the octets
(`MaySendAll`), what they show to the client, and that what the program keeps agrees with the
state of the connection afterwards.
-/
module

public import Wandler.Http.H2.Serial

@[expose] public section

namespace Wandler.H2

variable {Table : Type} {hpack : Compression}

/-- Octets that the server may send, and then more of them. -/
theorem MaySendAll.append {state : State hpack.Table} {first second : Bytes}
    {server last : ServerSide hpack.Table} {parts others : List (Nat × Part)}
    (before : MaySendAll hpack state first server parts)
    (after : MaySendAll hpack { state with server } second last others) :
    MaySendAll hpack state (first ++ second) last (parts ++ others) := by
  induction before with
  | nothing => exact after
  | piece encodes sends rest ih =>
    rw [List.append_assoc, List.append_assoc]
    exact .piece encodes sends (ih after)

/-- 4.2: every client accepts frames of 16384 octets. -/
theorem Serial.AgreesWithout.encodes {state : State Table} {serial : Serial Table}
    (agrees : serial.AgreesWithout state) {frame : Frame}
    (alone : assemble none frame = .ok (none, some (.frame frame))) (sendable : frame.Sendable)
    (small : frame.payloadLength ≤ 16384) : Encodes state.peer (.frame frame) frame.encode :=
  .frame alone sendable (by omega) (by
    have := agrees.sizes.1
    rw [agrees.peer, agrees.maxFrame]
    omega)

/-- The server's side changes by a step that it is about. -/
theorem elsewhere_server {stream : Nat} {state : State Table} {server : ServerSide Table}
    (responses : ∀ other, other ≠ stream → server.responses other = state.server.responses other)
    (sent : ∀ other, other ≠ stream → server.streamSent other = state.server.streamSent other)
    (ignores : ∀ other, other ≠ stream → server.Ignores other → state.server.Ignores other)
    (granted : ∀ other, other ≠ stream →
      server.granted other = state.server.granted other := by exact fun _ _ => rfl) :
    Elsewhere stream state { state with server } :=
  ⟨Nat.le_refl _, fun _ _ => rfl, fun _ _ => Nat.le_refl _, fun _ => Nat.le_refl _, responses, sent,
    granted, ignores, fun _ isEarly => isEarly⟩

/-! ## The connection -/

/-- 3.4: the server's first frame announces how many streams the client may open at a time. -/
theorem Serial.Agrees.start (hpack : Compression) {streams : Nat} (small : streams < 2 ^ 32) :
    ∃ server, MaySendAll hpack (State.initial hpack)
        (Frame.settings [(0x03, streams)]).encode server [] ∧
      (Serial.new hpack).Agrees { State.initial hpack with server } := by
  refine ⟨_, .one (.frame rfl (by simpa [Frame.Sendable] using small) ?_ ?_)
    (.settings (by simp)), ?_⟩
  · simp [Frame.payloadLength, Frame.encode, writeFrame_length, toUint_length]
  · simp [Frame.payloadLength, Frame.encode, writeFrame_length, toUint_length, State.peer,
      State.initial]
  · exact
      { started := rfl
        decoder := rfl
        last := rfl
        first := fun _ => rfl
        greeted := rfl
        noGoaway := rfl
        reset := by simp [State.initial]
        continued := by simp [State.initial]
        unopened := fun _ _ => ⟨rfl, rfl⟩
        lastResponse := Nat.le_refl _
        ungranted := fun _ _ => rfl
        granted := by simp [State.initial, Serial.new]
        acknowledged := rfl
        initial := rfl
        maxFrame := rfl
        window := by simp [State.window, State.initial, Serial.new]
        answered := by simp [State.initial]
        bounds := by simp [Serial.new]
        sizes := by simp [Serial.new]
        nodup := by simp [Serial.new]
        streams := by simp [Serial.new] }

/-- 6.5.3: the server acknowledges the settings that it has just read. -/
theorem Serial.Agrees.sendSettingsAck {state : State hpack.Table} {serial : Serial hpack.Table}
    (greeted : state.server.started = true)
    (new : state.server.acknowledged < state.client.settings.length)
    (agrees : serial.Agrees
      ⟨state.client, { state.server with acknowledged := state.server.acknowledged + 1 }⟩) :
    ∃ server, MaySendAll hpack state Frame.settingsAck.encode server [] ∧
      serial.Agrees { state with server } := by
  refine ⟨_, .one (.frame rfl trivial (by simp [Frame.payloadLength, Frame.encode, writeFrame_length])
    (by simp [Frame.payloadLength, Frame.encode, writeFrame_length])) (.settingsAck greeted new),
    agrees.others (stream := 0) rfl { agrees.toAgreesWithout with window := agrees.window }
      agrees.ne_zero (elsewhere_server (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => id)⟩

/-- 6.7: the server answers a PING frame that it has read. -/
theorem Serial.Agrees.sendPong {state : State hpack.Table} {serial : Serial hpack.Table}
    (agrees : serial.Agrees state) {data : Bytes} (eight : data.length = 8)
    (less : state.server.answered.count data < state.client.pings.count data) :
    ∃ server, MaySendAll hpack state (Frame.ping true data).encode server [] ∧
      serial.Agrees { state with server } := by
  refine ⟨_, .one (agrees.encodes rfl eight ?_) (.pingAck agrees.greeted less), ?_⟩
  · simp [Frame.payloadLength, Frame.encode, writeFrame_length, eight]
  · refine agrees.others (stream := 0) rfl ?_ agrees.ne_zero
      (elsewhere_server (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => id)
    exact
      { agrees.toAgreesWithout with
        answered := fun other => by
          have := agrees.answered other
          rw [List.count_cons]
          split
          · next same => rw [← beq_iff_eq.1 same]; exact less
          · omega }

/-- 6.8: the server ends the connection. It names the last stream that the client has opened. -/
theorem Serial.Agrees.sendGoaway {state : State hpack.Table} {serial : Serial hpack.Table}
    (agrees : serial.Agrees state) {code : Nat} (isCode : code < 2 ^ 32) :
    ∃ server, MaySendAll hpack state (Frame.goaway serial.last code []).encode server [] := by
  refine ⟨_, .one (agrees.encodes rfl ⟨agrees.bounds.1, isCode⟩ ?_)
    (.goaway agrees.greeted (by rw [agrees.noGoaway]; simp) agrees.lastResponse)⟩
  simp [Frame.payloadLength, Frame.encode, writeFrame_length, toUint_length]

/-- 6.9: the server lets the client send more on the connection. `rest` is what it has then read and not
let the client send again. It is negative by what the window is larger than at first, and by the octets
of the next DATA frame, if the server gives them back before it reads them. -/
theorem Serial.Agrees.sendWindow {state : State hpack.Table} {serial : Serial hpack.Table}
    (agrees : serial.Agrees state) {increment : Nat} {rest : Int}
    (isIncrement : increment ≠ 0 ∧ increment < 2 ^ 31)
    (read : rest + increment ≤ serial.consumed) (few : -(2 ^ 31 - 1 - 65535) ≤ rest) :
    ∃ server, MaySendAll hpack state (Frame.windowUpdate 0 increment).encode server [] ∧
      { serial with consumed := rest }.Agrees { state with server } := by
  have granted := agrees.granted
  refine ⟨_, .one (agrees.encodes rfl ⟨by decide, isIncrement⟩ ?_)
    (.windowUpdate agrees.greeted (.inl rfl) ?_), ?_⟩
  · simp [Frame.payloadLength, Frame.encode, writeFrame_length, toUint_length]
  · show ((65535 : Nat) + state.server.granted 0 + increment : Int) ≤ (2 ^ 31 - 1 : Nat) + _
    omega
  · refine agrees.others (stream := 0) rfl ?_ agrees.ne_zero
      (elsewhere_server (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => id)
        fun other ne => by simp [ne])
    exact
      { agrees.toAgreesWithout with
        ungranted := fun other (above : serial.last < other) => by
          have ne : other ≠ 0 := by omega
          simpa [ne] using agrees.ungranted other above
        window := agrees.window
        granted := by
          simp only [↓reduceIte]
          omega }

/-- 6.9: the server lets the client send more on a stream: what it has read, or more than that, if the
window does not get too large (6.9.1). -/
theorem Serial.Agrees.sendStreamWindow {state : State hpack.Table} {serial : Serial hpack.Table}
    {front back : List Kept} {kept : Kept} (agrees : serial.Agrees state)
    (isAt : serial.streams = front ++ kept :: back) {increment : Nat}
    (isIncrement : increment ≠ 0 ∧ increment < 2 ^ 31)
    (read : increment ≤ kept.consumed + (2 ^ 31 - 1 - 65535)) :
    ∃ server, MaySendAll hpack state (Frame.windowUpdate kept.stream increment).encode server [] ∧
      (serial.keep (front ++ { kept with consumed := kept.consumed - increment } :: back)).Agrees
        { state with server } := by
  have right := agrees.at isAt
  have granted := right.granted
  have mem : kept ∈ serial.streams := by rw [isAt]; simp
  have small := Nat.lt_of_le_of_lt (agrees.stream_le mem) agrees.bounds.1
  refine ⟨_, .one (agrees.encodes rfl ⟨small, isIncrement⟩ ?_)
    (.windowUpdate agrees.greeted (.inr right.opened) ?_), ?_⟩
  · simp [Frame.payloadLength, Frame.encode, writeFrame_length, toUint_length]
  · show ((65535 : Nat) + state.server.granted kept.stream + increment : Int) ≤
      (2 ^ 31 - 1 : Nat) + _
    omega
  · refine agrees.update isAt rfl ?_ rfl
      (elsewhere_server (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => id)
        fun other ne => by simp [ne])
      ⟨right.opened, right.credit, right.sent, by simp only [↓reduceIte]; omega, right.progress,
        right.early⟩
    exact
      { agrees.toAgreesWithout with
        ungranted := fun other (above : serial.last < other) => by
          have ne : other ≠ kept.stream := by have := agrees.stream_le mem; omega
          simpa [ne] using agrees.ungranted other above
        window := agrees.window
        granted := by
          have := agrees.granted
          simpa [right.ne_zero.symm] using this }

/-! ## Streams -/

/-- The number of a stream that the server keeps. -/
theorem Serial.Agrees.isStream {state : State Table} {serial : Serial Table} {kept : Kept}
    (agrees : serial.Agrees state) (mem : kept ∈ serial.streams) :
    kept.stream ≠ 0 ∧ kept.stream < 2 ^ 31 :=
  ⟨agrees.ne_zero kept mem, Nat.lt_of_le_of_lt (agrees.stream_le mem) agrees.bounds.1⟩

/-- The server has nothing more to do with a stream. -/
theorem Serial.Agrees.discard {state : State Table} {serial : Serial Table}
    {front back : List Kept} {kept : Kept} (agrees : serial.Agrees state)
    (isAt : serial.streams = front ++ kept :: back) :
    (serial.keep (front ++ { kept with progress := .discarding } :: back)).Agrees state := by
  have right := agrees.at isAt
  exact agrees.update isAt rfl { agrees.toAgreesWithout with } rfl
    ⟨Nat.le_refl _, fun _ _ => rfl, fun _ _ => Nat.le_refl _, fun _ => Nat.le_refl _,
      fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => id,
      fun _ isEarly => isEarly⟩
    ⟨right.opened, right.credit, right.sent, right.granted, right.known, right.early⟩

/-- The server has not begun the response of a stream whose message it reads or has just read. -/
theorem Progress.Agrees.unanswered {state : State Table} {stream : Nat} {progress : Progress}
    (agrees : progress.Agrees state stream) (notPast : ¬ progress.Past) :
    state.server.responses stream = .none := by
  cases progress with
  | receiving | arrived => exact agrees.2.1
  | handling | streaming | sending | answered | discarding => exact absurd trivial notPast

/-- 6.4: the server resets a stream. What the client still sends on it is discarded. 8.7: it does not
refuse a stream whose response has begun, nor one whose request a handler has got. 8.1: it says
NO_ERROR only after the whole response to a request, or to a message that it has refused before the
message ended. -/
theorem Serial.Agrees.sendReset {state : State hpack.Table} {serial : Serial hpack.Table}
    {front back : List Kept} {kept : Kept} (agrees : serial.Agrees state)
    (isAt : serial.streams = front ++ kept :: back)
    {code : Nat} (isCode : code < 2 ^ 32)
    (notRefused : code = ErrorCode.refusedStream.toNat → ¬ kept.progress.Past)
    (noError : code = ErrorCode.noError.toNat → ∃ request, kept.progress = .answered request ∧
      ∀ why, request = .error why → kept.early = true) :
    ∃ server, MaySendAll hpack state (Frame.rstStream kept.stream code).encode server [] ∧
      (serial.keep (front ++ { kept with progress := .discarding } :: back)).Agrees
        { state with server } := by
  have mem : kept ∈ serial.streams := by rw [isAt]; simp
  have right := agrees.streams kept mem
  obtain ⟨nonzero, small⟩ := agrees.isStream mem
  refine ⟨_, .one (agrees.encodes rfl ⟨nonzero, small, isCode⟩ ?_)
    (.reset agrees.greeted right.opened
      (fun refused => right.progress.unanswered (notRefused refused))
      fun isNoError => by
        obtain ⟨request, isAnswered, early⟩ := noError isNoError
        have progress := right.progress
        rw [isAnswered] at progress
        refine ⟨?_, progress.2⟩
        cases request with
        | ok request => exact .inr ⟨_, progress.1, trivial⟩
        | error why => exact .inl (right.early (early why rfl))), ?_⟩
  · simp [Frame.payloadLength, Frame.encode, writeFrame_length, toUint_length]
  · refine agrees.update isAt rfl ?_ rfl
      (elsewhere_server (fun _ _ => rfl) (fun _ _ => rfl) fun other ne => ?_)
      ⟨right.opened, right.credit, right.sent, right.granted, right.known, right.early⟩
    · exact
        { agrees.toAgreesWithout with
          reset := fun other mem' => by
            rcases List.mem_cons.1 mem' with rfl | before
            · exact agrees.stream_le mem
            · exact agrees.reset other before }
    · rintro (mem' | above)
      · exact .inl ((List.mem_cons.1 mem').resolve_left ne)
      · exact .inr above

/-- 6.4: the server resets a stream that it does not keep, with a code that names an error. -/
theorem Serial.Agrees.sendResetElsewhere {state : State hpack.Table} {serial : Serial hpack.Table}
    (agrees : serial.Agrees state) {stream code : Nat} (isCode : code < 2 ^ 32)
    (notRefused : code ≠ ErrorCode.refusedStream.toNat) (isError : code ≠ ErrorCode.noError.toNat)
    (opened : byClient stream ∧ stream ≤ serial.last)
    (absent : ∀ kept ∈ serial.streams, kept.stream ≠ stream) :
    ∃ server, MaySendAll hpack state (Frame.rstStream stream code).encode server [] ∧
      serial.Agrees { state with server } := by
  refine ⟨_, .one (agrees.encodes rfl ⟨?_, Nat.lt_of_le_of_lt opened.2 agrees.bounds.1, isCode⟩ ?_)
    (.reset agrees.greeted (not_idle_iff.2
      ⟨opened.1, by rw [agrees.last]; exact Nat.not_lt.2 opened.2⟩)
      (fun refused => absurd refused notRefused) fun isNoError => absurd isNoError isError), ?_⟩
  · rintro rfl; exact absurd opened.1 (by decide)
  · simp [Frame.payloadLength, Frame.encode, writeFrame_length, toUint_length]
  · refine agrees.others rfl ?_ absent
      (elsewhere_server (fun _ _ => rfl) (fun _ _ => rfl) fun other ne => ?_)
    · exact
        { agrees.toAgreesWithout with
          reset := fun other mem => by
            rcases List.mem_cons.1 mem with rfl | before
            · exact opened.2
            · exact agrees.reset other before }
    · rintro (mem | above)
      · exact .inl ((List.mem_cons.1 mem).resolve_left ne)
      · exact .inr above

/-- 8.1: the server sends 100 Continue. `block` encodes `continueSection`. -/
theorem Serial.Agrees.sendContinue {state : State hpack.Table} {serial : Serial hpack.Table}
    (agrees : serial.Agrees state) {stream : Nat} (may : state.MayContinue stream)
    (isStream : stream ≠ 0 ∧ stream ≤ serial.last) {block : Bytes} {encoder : hpack.Table}
    (isBlock : hpack.IsFieldBlock state.peer.headerTableSize state.server.encoder block
      continueSection encoder)
    (signals : hpack.Signals state.server.lowestTable state.server.encoder block) :
    ∃ server, MaySendAll hpack state (encodeBlock stream false block serial.maxFrame) server [] ∧
      serial.Agrees { state with server } := by
  refine ⟨_, .one (.block ⟨isStream.1, Nat.lt_of_le_of_lt isStream.2 agrees.bounds.1⟩
    ⟨by have := agrees.sizes.1; omega, agrees.sizes.2⟩
    (by rw [agrees.peer, agrees.maxFrame]; exact Nat.le_refl _))
    (.interim agrees.greeted may isBlock signals), ?_⟩
  refine agrees.others (stream := 0) rfl ?_ agrees.ne_zero
    (elsewhere_server (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => id)
  exact
    { agrees.toAgreesWithout with
      continued := fun other mem => by
        rcases List.mem_cons.1 mem with rfl | before
        · exact isStream.2
        · exact agrees.continued other before }

/-! ## Handlers -/

/-- The server gives the request of a stream to a handler. Nothing is sent, and nothing changes but
what the server may still do with the stream. -/
theorem Serial.Agrees.hand {state : State Table} {serial : Serial Table}
    {front back : List Kept} {kept : Kept} {request : Request} (agrees : serial.Agrees state)
    (isAt : serial.streams = front ++ kept :: back)
    (arrived : kept.progress = .arrived (.ok request)) :
    (serial.keep (front ++ { kept with progress := .handling request } :: back)).Agrees state := by
  have right := agrees.at isAt
  have progress := right.progress
  rw [arrived] at progress
  exact agrees.update isAt rfl { agrees.toAgreesWithout with } rfl
    ⟨Nat.le_refl _, fun _ _ => rfl, fun _ _ => Nat.le_refl _, fun _ => Nat.le_refl _,
      fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => id,
      fun _ isEarly => isEarly⟩
    ⟨right.opened, right.credit, right.sent, right.granted, progress, right.early⟩

/-- The handler of a stream has returned: the request is one that has arrived and is not answered
yet, as before the handler got it. -/
theorem Serial.Agrees.handled {state : State Table} {serial : Serial Table}
    {front back : List Kept} {kept : Kept} {request : Request} (agrees : serial.Agrees state)
    (isAt : serial.streams = front ++ kept :: back)
    (handling : kept.progress = .handling request) :
    (serial.keep (front ++ { kept with progress := .arrived (.ok request) } :: back)).Agrees
      state := by
  have right := agrees.at isAt
  have progress := right.progress
  rw [handling] at progress
  exact agrees.update isAt rfl { agrees.toAgreesWithout with } rfl
    ⟨Nat.le_refl _, fun _ _ => rfl, fun _ _ => Nat.le_refl _, fun _ => Nat.le_refl _,
      fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => id,
      fun _ isEarly => isEarly⟩
    ⟨right.opened, right.credit, right.sent, right.granted, progress, right.early⟩

/-! ## Responses -/

/-- How far the server is with a response when `rest` of its content has not left. -/
def leftover (request : Except Refusal Request) (response : Response) (rest : Bytes) : Progress :=
  if rest = [] then .answered request else .sending request response rest

/-- The end of a response, if nothing of its content is left. -/
def lastPart (stream : Nat) (response : Response) (rest : Bytes) : List (Nat × Part) :=
  if rest = [] then [(stream, .ended response)] else []

theorem answers_of_arrived {state : State Table} {stream : Nat}
    {request : Except Refusal Request} (opened : ¬ state.client.Idle stream)
    (arrived : state.client.requests stream = some (.arrived request))
    (heard : ¬ state.server.Ignores stream) :
    state.Answers stream (RequestState.arrived request).method :=
  ⟨opened, ⟨_, arrived, by cases request <;> trivial, rfl⟩, heard⟩

/-- 8.1: the server sends the header section of a response, which `block` encodes. If the response
has no content, this is all of it, and else the content is next. -/
theorem Serial.Agrees.sendHead {state : State hpack.Table} {serial : Serial hpack.Table}
    {front back : List Kept} {kept : Kept} (agrees : serial.Agrees state)
    (isAt : serial.streams = front ++ kept :: back) {request : Except Refusal Request}
    (arrived : kept.progress = .arrived request) {block content : Bytes} {fields : List Field}
    {encoder : hpack.Table} {response : Response}
    (isBlock : hpack.IsFieldBlock state.peer.headerTableSize state.server.encoder block fields
      encoder)
    (signals : hpack.Signals state.server.lowestTable state.server.encoder block)
    (isResponse : IsResponse (RequestState.arrived request).method fields content response) :
    ∃ server, MaySendAll hpack state
        (encodeBlock kept.stream (decide (content = [])) block serial.maxFrame) server
        ((kept.stream, .head response.status response.fields) ::
          lastPart kept.stream response content) ∧
      (serial.keep (front ++ { kept with
        progress := leftover request response content } :: back)).Agrees { state with server } ∧
      (content ≠ [] → server.responses kept.stream = .started fields []) := by
  have mem : kept ∈ serial.streams := by rw [isAt]; simp
  have right := agrees.streams kept mem
  have progress := right.progress
  rw [arrived] at progress
  obtain ⟨isRequest, unanswered, heard⟩ := progress
  have answers := answers_of_arrived right.opened isRequest heard
  have encodes : ∀ endStream, Encodes state.peer (.block kept.stream endStream block)
      (encodeBlock kept.stream endStream block serial.maxFrame) := fun _ =>
    .block (agrees.isStream mem) ⟨by have := agrees.sizes.1; omega, agrees.sizes.2⟩
      (by rw [agrees.peer, agrees.maxFrame]; exact Nat.le_refl _)
  have keeps : ∀ (answer : ResponseState) (progress : Progress),
      (∀ state' : State hpack.Table, state'.client = state.client →
        state'.server.responses kept.stream = answer →
        (state'.server.Ignores kept.stream → state.server.Ignores kept.stream) →
        progress.Agrees state' kept.stream) →
      (serial.keep (front ++ { kept with progress } :: back)).Agrees
        ⟨state.client, { state.server with
          encoder, lowestTable := state.peer.headerTableSize }.setResponse kept.stream answer⟩ := by
    intro answer progress isRight
    refine agrees.update isAt rfl ?_ rfl
      (elsewhere_server (fun other ne => by simp [ServerSide.setResponse, ne]) (fun _ _ => rfl)
        fun _ _ => id)
      ⟨right.opened, right.credit, right.sent, right.granted,
        isRight _ rfl (by simp [ServerSide.setResponse]) id, right.early⟩
    exact
      { agrees.toAgreesWithout with
        unopened := fun other (above : serial.last < other) => by
          have ne : other ≠ kept.stream := by have := agrees.stream_le mem; omega
          simpa [ServerSide.setResponse, ne] using agrees.unopened other above
        lastResponse := Nat.max_le.2 ⟨agrees.lastResponse, agrees.stream_le mem⟩ }
  unfold leftover lastPart
  by_cases empty : content = []
  · subst empty
    simp only [↓reduceIte, decide_true]
    exact ⟨_, .one (encodes _) (.responseWithoutContent agrees.greeted answers unanswered isBlock
      signals isResponse), keeps .ended (.answered request) fun state' client isAnswer _ =>
        ⟨by rw [client]; exact isRequest, isAnswer⟩, fun some => absurd rfl some⟩
  · simp only [ite_eq_right empty, decide_eq_false empty]
    exact ⟨_, .one (encodes _) (.responseHead agrees.greeted answers unanswered isBlock
      signals isResponse), keeps (.started fields []) (.sending request response content)
        fun state' client isAnswer ignores =>
          ⟨by rw [client]; exact isRequest, fun ignored => heard (ignores ignored), empty,
            fields, [], isAnswer, isResponse⟩, fun _ => by simp [ServerSide.setResponse]⟩

/-- 6.1, 6.9.1: the server sends `size` octets of the content of a response, which both windows
allow. If these are the last ones, the response is complete. -/
theorem Serial.Agrees.sendData {state : State hpack.Table} {serial : Serial hpack.Table}
    {front back : List Kept} {kept : Kept} (agrees : serial.Agrees state)
    (isAt : serial.streams = front ++ kept :: back) {request : Except Refusal Request}
    {response : Response} {rest : Bytes} (sending : kept.progress = .sending request response rest)
    {size : Nat} (isPart : size ≤ rest.length) (fits : size ≤ serial.maxFrame)
    (window : size ≤ serial.window)
    (streamWindow : kept.sent + size ≤ serial.initial + kept.credit) :
    ∃ server, MaySendAll hpack state
        (Frame.data kept.stream (decide (rest.drop size = [])) (rest.take size) none).encode server
        (dataPart kept.stream (rest.take size) ++
          lastPart kept.stream response (rest.drop size)) ∧
      { serial with
        window := serial.window - size
        streams := front ++ { kept with
          sent := kept.sent + size
          progress := leftover request response (rest.drop size) } :: back }.Agrees
            { state with server } := by
  have mem : kept ∈ serial.streams := by rw [isAt]; simp
  have right := agrees.streams kept mem
  have progress := right.progress
  rw [sending] at progress
  obtain ⟨isRequest, heard, -, fields, content, started, isResponse⟩ := progress
  have answers := answers_of_arrived right.opened isRequest heard
  have length : dataLength (rest.take size) none = size := by
    simp [dataLength, Nat.min_eq_left isPart]
  have inStream : (dataLength (rest.take size) none : Int) ≤ state.streamWindow kept.stream := by
    have := right.credit
    have := right.sent
    have := agrees.initial
    unfold State.streamWindow
    rw [length, agrees.peer]
    omega
  have inConnection : (dataLength (rest.take size) none : Int) ≤ state.window := by
    have := agrees.window
    rw [length]
    omega
  have encodes : ∀ endStream, Encodes state.peer
      (.frame (.data kept.stream endStream (rest.take size) none))
      (Frame.data kept.stream endStream (rest.take size) none).encode := fun endStream => by
    have payload : (Frame.data kept.stream endStream (rest.take size) none).payloadLength =
        size := by
      simp [Frame.payloadLength, Frame.encode, writeFrame_length, withPadding,
        Nat.min_eq_left isPart]
    have := agrees.sizes.2
    exact .frame rfl ⟨(agrees.isStream mem).1, (agrees.isStream mem).2, trivial⟩
      (by rw [payload]; omega) (by rw [payload, agrees.peer, agrees.maxFrame]; exact fits)
  have keeps : ∀ (answer : ResponseState) (progress : Progress),
      (∀ state' : State hpack.Table, state'.client = state.client →
        state'.server.responses kept.stream = answer →
        (state'.server.Ignores kept.stream → state.server.Ignores kept.stream) →
        progress.Agrees state' kept.stream) →
      { serial with
        window := serial.window - size
        streams := front ++ { kept with sent := kept.sent + size, progress } :: back }.Agrees
        { state with server := { state.server with
          sent := state.server.sent + dataLength (rest.take size) none
          streamSent := fun other =>
            if other = kept.stream then
              state.server.streamSent other + dataLength (rest.take size) none
            else state.server.streamSent other }.setResponse kept.stream answer } := by
    intro answer progress isRight
    refine agrees.update isAt rfl ?_ rfl
      (elsewhere_server (fun other ne => by simp [ServerSide.setResponse, ne])
        (fun other ne => by simp [ServerSide.setResponse, ne]) fun _ _ => id)
      ⟨right.opened, right.credit, by simp [ServerSide.setResponse, length, right.sent],
        right.granted, isRight _ rfl (by simp [ServerSide.setResponse]) id, right.early⟩
    exact
      { agrees.toAgreesWithout with
        unopened := fun other (above : serial.last < other) => by
          have ne : other ≠ kept.stream := by have := agrees.stream_le mem; omega
          simpa [ServerSide.setResponse, ne] using agrees.unopened other above
        lastResponse := Nat.max_le.2 ⟨agrees.lastResponse, agrees.stream_le mem⟩
        window := by
          have := agrees.window
          unfold State.window at this ⊢
          dsimp only [ServerSide.setResponse]
          rw [length]
          omega
        bounds := ⟨agrees.bounds.1, agrees.bounds.2⟩ }
  have whole : IsResponse (RequestState.arrived request).method fields
      ((content ++ rest.take size) ++ rest.drop size) response := by
    rw [List.append_assoc, List.take_append_drop]; exact isResponse
  unfold leftover lastPart
  by_cases empty : rest.drop size = []
  · rw [empty, List.append_nil] at whole
    simp only [ite_eq_left empty, decide_eq_true empty]
    exact ⟨_, .one (encodes _) (.lastContent agrees.greeted answers started
      (.inl ⟨inStream, inConnection⟩) whole), keeps .ended (.answered request) fun state' client isAnswer _ =>
        ⟨by rw [client]; exact isRequest, isAnswer⟩⟩
  · simp only [ite_eq_right empty, decide_eq_false empty, List.append_nil]
    exact ⟨_, .one (encodes _) (.content agrees.greeted answers started inStream inConnection whole),
      keeps (.started fields (content ++ rest.take size))
        (.sending request response (rest.drop size)) fun state' client isAnswer ignores =>
          ⟨by rw [client]; exact isRequest, fun ignored => heard (ignores ignored), empty,
            fields, _, isAnswer, whole⟩⟩

end Wandler.H2
