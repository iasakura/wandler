/-
What a server keeps of a connection of HTTP/2, and that it is enough.

`State` remembers every stream that the client has ever opened. The Go program (`h2conn.go`) keeps
only the streams that one of the two sides has not ended, and a few numbers. `Serial` is what it
keeps, and `Serial.Agrees` says that this is right for a state of the connection.

Each theorem of this file that is about `receive` is one thing that the program does when it has read
a piece of the client: `receive` makes no connection error of it, and what the program keeps then
agrees with the new state. Where the program ends the connection, it needs no theorem but
`Serial.Agrees.goaway`. What the program sends is in `Wandler/Http/H2/SerialSend.lean`.
-/
module

public import Wandler.Http.H2.Behind
public import Wandler.Http.H2.ReadMessage

@[expose] public section

namespace Wandler.H2

/-- How far the server is with a stream. -/
inductive Progress where
  /-- The request is arriving: its header section, and a part of the content. -/
  | receiving (fields : List Field) (content : Bytes)
  /-- The message has arrived, and nothing of the response has left. It is a request, or it is
  refused. -/
  | arrived (request : Except Refusal Request)
  /-- The request has arrived, and a handler has got it. Nothing of the response has left. 8.7: from
  here on, the server may not say that it has not processed the request. -/
  | handling (request : Request)
  /-- The handler of `request` has not returned, and sends its response in parts. So far it has given
  `soFar`, of which the header section has left, and the octets `rest` of the content have not. The
  response may become longer. -/
  | streaming (request : Request) (soFar : Response) (rest : Bytes)
  /-- The header section of the response to `request` has left, and the octets `rest` of its content
  have not. -/
  | sending (request : Except Refusal Request) (response : Response) (rest : Bytes)
  /-- The whole response to `request` has left, and the server has not ended the stream on its side yet.
  It does that at once: it forgets the stream if the client has ended it, and resets it otherwise (`finish`
  in `h2conn.go`). -/
  | answered (request : Except Refusal Request)
  /-- The server has nothing more to do with the stream, but the client may still send frames on it,
  which the server ignores: it has reset the stream, or answered before the message ended. -/
  | discarding
deriving DecidableEq

/-- What the server keeps of a stream. -/
structure Kept where
  stream : Nat
  /-- 6.9.1: how many octets of DATA the client has allowed with WINDOW_UPDATE. -/
  credit : Nat
  /-- How many octets of DATA the server has sent. -/
  sent : Nat
  /-- How many octets of DATA the server has read, and not let the client send again. It is negative if
  the server has let the client send more than it has read: then the window is larger than at first. -/
  consumed : Int
  progress : Progress
  /-- 8.1: the server has refused the message before it ended, because it is too long. The client has
  made no error, so the server may reset the stream with NO_ERROR after its response. -/
  early : Bool := false

/-- A stream that the client has just opened. -/
def Kept.new (stream : Nat) (progress : Progress) (early : Bool := false) : Kept :=
  ⟨stream, 0, 0, 0, progress, early⟩

/-- What the server keeps of a connection. -/
structure Serial (Table : Type) where
  /-- The client's first SETTINGS frame has arrived. -/
  started : Bool
  /-- The table for the field blocks of the client. -/
  decoder : Table
  /-- The greatest stream that the client has opened. -/
  last : Nat
  /-- How many octets of DATA the server may send on the connection. -/
  window : Nat
  /-- How many octets of DATA the server has read on the connection, and not let the client send again.
  It is negative if the server lets the client send them before the step that reads them, or has made
  the window larger than at first. -/
  consumed : Int
  /-- SETTINGS_INITIAL_WINDOW_SIZE of the client. -/
  initial : Nat
  /-- SETTINGS_MAX_FRAME_SIZE of the client. -/
  maxFrame : Nat
  streams : List Kept

/-- A new connection. -/
def Serial.new (hpack : Compression) : Serial hpack.Table :=
  ⟨false, hpack.initial, 0, 65535, 0, 65535, 16384, []⟩

variable {Table : Type}

/-- With the header section `fields`, the response to a request with the method `method` may be
`soFar`, or longer. -/
def MayGrow (method : Bytes) (fields : List Field) (soFar : Response) : Prop :=
  ∀ more, IsResponse method fields (soFar.body ++ more) { soFar with body := soFar.body ++ more }

/-- What the server keeps of how far it is with a stream is right. -/
def Progress.Agrees (state : State Table) (stream : Nat) : Progress → Prop
  | .receiving fields content =>
    state.client.requests stream = some (.started fields content) ∧
      state.server.responses stream = .none ∧ ¬ state.server.Ignores stream
  | .arrived request =>
    state.client.requests stream = some (.arrived request) ∧
      state.server.responses stream = .none ∧ ¬ state.server.Ignores stream
  | .handling request =>
    state.client.requests stream = some (.arrived (.ok request)) ∧
      state.server.responses stream = .none ∧ ¬ state.server.Ignores stream
  | .streaming request soFar rest =>
    state.client.requests stream = some (.arrived (.ok request)) ∧
      ¬ state.server.Ignores stream ∧
      ∃ fields content, state.server.responses stream = .started fields content ∧
        soFar.body = content ++ rest ∧ MayGrow request.method fields soFar
  | .sending request response rest =>
    state.client.requests stream = some (.arrived request) ∧
      ¬ state.server.Ignores stream ∧ rest ≠ [] ∧
      ∃ fields content, state.server.responses stream = .started fields content ∧
        IsResponse (RequestState.arrived request).method fields (content ++ rest) response
  | .answered request =>
    state.client.requests stream = some (.arrived request) ∧
      state.server.responses stream = .ended
  | .discarding => ∃ request, state.client.requests stream = some request

/-- What the server keeps of a stream is right. -/
structure Kept.Agrees (state : State Table) (kept : Kept) : Prop where
  opened : ¬ state.client.Idle kept.stream
  credit : kept.credit ≤ state.client.streamCredit kept.stream
  sent : state.server.streamSent kept.stream = kept.sent
  /-- 6.9: what the server has let the client send more is what it has read, without `consumed`. -/
  granted : (state.server.granted kept.stream : Int) + kept.consumed ≤
    state.client.received kept.stream
  progress : kept.progress.Agrees state kept.stream
  /-- 8.1: the server has refused the message before it ended. -/
  early : kept.early = true → kept.stream ∈ state.client.early

/-- `Kept.Agrees.granted` stays when more has arrived. -/
theorem Kept.Agrees.grantedOf {state : State Table} {kept : Kept} (right : kept.Agrees state)
    {received : Nat} (more : state.client.received kept.stream ≤ received) :
    (state.server.granted kept.stream : Int) + kept.consumed ≤ received :=
  Int.le_trans right.granted (Int.ofNat_le.2 more)

/-- What the server keeps of a connection is right, but for the streams. -/
structure Serial.AgreesWithout (state : State Table) (serial : Serial Table) : Prop where
  started : state.client.started = serial.started
  decoder : state.client.decoder = serial.decoder
  last : state.client.lastStream = serial.last
  /-- 3.4: the client opens no stream before its first SETTINGS frame. -/
  first : serial.started = false → serial.last = 0
  greeted : state.server.started = true
  noGoaway : state.server.goaway = none
  reset : ∀ stream ∈ state.server.reset, stream ≤ serial.last
  continued : ∀ stream ∈ state.server.continued, stream ≤ serial.last
  unopened : ∀ stream, serial.last < stream →
    state.server.responses stream = .none ∧ state.server.streamSent stream = 0
  /-- 8.7: GOAWAY with `last` is right. -/
  lastResponse : state.server.lastResponse ≤ serial.last
  ungranted : ∀ stream, serial.last < stream → state.server.granted stream = 0
  /-- 6.5.3: the server acknowledges settings as soon as it has read them. -/
  acknowledged : state.server.acknowledged = state.client.settings.length
  initial : (state.client.settings.getLastD {}).initialWindowSize = serial.initial
  maxFrame : (state.client.settings.getLastD {}).maxFrameSize = serial.maxFrame
  /-- The server may take the window for smaller than it is. -/
  window : (serial.window : Int) ≤ state.window
  /-- 6.9: what the server has let the client send more is what it has read, without `consumed`. -/
  granted : (state.server.granted 0 : Int) + serial.consumed ≤ state.client.received 0
  /-- 6.7: the server answers a PING frame as soon as it has read it. -/
  answered : ∀ data, state.server.answered.count data ≤ state.client.pings.count data
  /-- 4.1, 6.5.2, 6.9.1: streams and windows have 31 bits. -/
  bounds : serial.last < 2 ^ 31 ∧ serial.initial < 2 ^ 31
  /-- 6.5.2: what a client may choose. -/
  sizes : 16384 ≤ serial.maxFrame ∧ serial.maxFrame < 2 ^ 24

/-- What the server keeps of a connection is right. -/
structure Serial.Agrees (state : State Table) (serial : Serial Table) : Prop
    extends serial.AgreesWithout state where
  nodup : (serial.streams.map (·.stream)).Nodup
  streams : ∀ kept ∈ serial.streams, kept.Agrees state

/-! ## What a step leaves as it is -/

/-- A step is about one stream: the others stay as they are. Only their windows may grow. A step that
is about the connection is about the stream 0. -/
structure Elsewhere (stream : Nat) (before after : State Table) : Prop where
  last : before.client.lastStream ≤ after.client.lastStream
  requests : ∀ other, other ≠ stream →
    after.client.requests other = before.client.requests other
  credit : ∀ other, other ≠ stream →
    before.client.streamCredit other ≤ after.client.streamCredit other
  received : ∀ other, before.client.received other ≤ after.client.received other
  responses : ∀ other, other ≠ stream →
    after.server.responses other = before.server.responses other
  sent : ∀ other, other ≠ stream →
    after.server.streamSent other = before.server.streamSent other
  granted : ∀ other, other ≠ stream → after.server.granted other = before.server.granted other
  ignores : ∀ other, other ≠ stream → after.server.Ignores other → before.server.Ignores other
  early : ∀ other ∈ before.client.early, other ∈ after.client.early

theorem Kept.Agrees.elsewhere {before after : State Table} {kept : Kept} {stream : Nat}
    (agrees : kept.Agrees before) (other : kept.stream ≠ stream)
    (same : Elsewhere stream before after) : kept.Agrees after where
  opened := by
    obtain ⟨client, below⟩ := not_idle_iff.1 agrees.opened
    exact not_idle_iff.2 ⟨client, fun above => below (Nat.lt_of_le_of_lt same.last above)⟩
  credit := Nat.le_trans agrees.credit (same.credit _ other)
  sent := (same.sent _ other).trans agrees.sent
  granted := by
    rw [same.granted _ other]
    exact agrees.grantedOf (same.received _)
  progress := by
    have progress := agrees.progress
    have heard := mt (same.ignores _ other)
    unfold Progress.Agrees at progress ⊢
    rw [same.requests _ other, same.responses _ other]
    generalize kept.progress = how at progress ⊢
    cases how with
    | receiving fields content => exact ⟨progress.1, progress.2.1, heard progress.2.2⟩
    | arrived request => exact ⟨progress.1, progress.2.1, heard progress.2.2⟩
    | handling request => exact ⟨progress.1, progress.2.1, heard progress.2.2⟩
    | streaming request soFar rest => exact ⟨progress.1, heard progress.2.1, progress.2.2⟩
    | sending request response rest => exact ⟨progress.1, heard progress.2.1, progress.2.2⟩
    | answered request => exact progress
    | discarding => exact progress
  early isEarly := same.early _ (agrees.early isEarly)

/-- Something has arrived on a stream that the server keeps. -/
theorem Kept.Agrees.known {state : State Table} {kept : Kept} (agrees : kept.Agrees state) :
    ∃ request, state.client.requests kept.stream = some request := by
  have progress := agrees.progress
  generalize kept.progress = how at progress
  cases how with
  | receiving | arrived | handling | streaming | sending | answered => exact ⟨_, progress.1⟩
  | discarding => exact progress

theorem Kept.Agrees.ne_zero {state : State Table} {kept : Kept} (agrees : kept.Agrees state) :
    kept.stream ≠ 0 := by
  intro isZero
  have client := (not_idle_iff.1 agrees.opened).1
  rw [isZero] at client
  cases client

theorem Serial.Agrees.stream_le {state : State Table} {serial : Serial Table}
    (agrees : serial.Agrees state) {kept : Kept} (mem : kept ∈ serial.streams) :
    kept.stream ≤ serial.last :=
  Nat.not_lt.1 (agrees.last ▸ (not_idle_iff.1 (agrees.streams kept mem).opened).2)

/-- A server that keeps a stream has read the first SETTINGS frame of the client. -/
theorem Serial.Agrees.isStarted {state : State Table} {serial : Serial Table}
    (agrees : serial.Agrees state) {kept : Kept} (mem : kept ∈ serial.streams) :
    serial.started = true := by
  cases started : serial.started with
  | true => rfl
  | false =>
    have below := agrees.stream_le mem
    rw [agrees.first started] at below
    exact absurd (Nat.le_zero.1 below) (agrees.streams kept mem).ne_zero

/-- 6.5.3: the settings of the client bind the server as soon as it has read them. -/
theorem Serial.AgreesWithout.peer {state : State Table} {serial : Serial Table}
    (agrees : serial.AgreesWithout state) : state.peer = state.client.settings.getLastD {} := by
  unfold State.peer
  rw [agrees.acknowledged]
  generalize state.client.settings = settings
  cases settings with
  | nil => rfl
  | cons first rest => simp [List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD]

/-- A server that has not sent GOAWAY ignores the streams that it has reset, all of which the client
has opened. -/
theorem Serial.AgreesWithout.hears_new {state : State Table} {serial : Serial Table}
    (agrees : serial.AgreesWithout state) {stream : Nat} (isNew : serial.last < stream) :
    ¬ state.server.Ignores stream := by
  rintro (mem | ⟨last, isLast, -⟩)
  · exact absurd (agrees.reset _ mem) (Nat.not_le.2 isNew)
  · rw [agrees.noGoaway] at isLast; cases isLast

/-! ## What becomes of the streams that the server keeps -/

/-- A step about a stream that the server keeps. -/
theorem Serial.Agrees.update {state after : State Table} {serial next : Serial Table}
    {front back : List Kept} {kept new : Kept} (agrees : serial.Agrees state)
    (isAt : serial.streams = front ++ kept :: back) (isNext : next.streams = front ++ new :: back)
    (connection : next.AgreesWithout after) (same : new.stream = kept.stream)
    (elsewhere : Elsewhere kept.stream state after) (isNew : new.Agrees after) :
    next.Agrees after where
  toAgreesWithout := connection
  nodup := by
    have nodup := agrees.nodup
    rw [isAt] at nodup
    rw [isNext]
    simpa [same] using nodup
  streams := by
    have nodup := agrees.nodup
    rw [isAt] at nodup
    rw [isNext]
    intro other mem
    have all := agrees.streams other
    rw [isAt] at all
    simp only [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons,
      List.mem_map, List.mem_cons] at nodup
    rcases List.mem_append.1 mem with inFront | rest
    · refine (all (List.mem_append_left _ inFront)).elsewhere ?_ elsewhere
      exact nodup.2.2 _ ⟨other, inFront, rfl⟩ _ (.inl rfl)
    · rcases List.mem_cons.1 rest with rfl | inBack
      · exact isNew
      · refine (all (List.mem_append_right _ (List.mem_cons_of_mem _ inBack))).elsewhere ?_
          elsewhere
        exact fun eq => nodup.2.1.1 ⟨other, inBack, eq⟩

/-- A step about the connection, or about a stream that the server does not keep. -/
theorem Serial.Agrees.others {state after : State Table} {serial next : Serial Table}
    {stream : Nat} (agrees : serial.Agrees state) (isNext : next.streams = serial.streams)
    (connection : next.AgreesWithout after)
    (absent : ∀ kept ∈ serial.streams, kept.stream ≠ stream)
    (elsewhere : Elsewhere stream state after) : next.Agrees after where
  toAgreesWithout := connection
  nodup := isNext ▸ agrees.nodup
  streams kept mem := by
    rw [isNext] at mem
    exact (agrees.streams kept mem).elsewhere (absent kept mem) elsewhere

/-- No stream that the server keeps has the number 0. -/
theorem Serial.Agrees.ne_zero {state : State Table} {serial : Serial Table}
    (agrees : serial.Agrees state) : ∀ kept ∈ serial.streams, kept.stream ≠ 0 :=
  fun kept mem => (agrees.streams kept mem).ne_zero

/-- A step that opens a stream, which the server keeps. -/
theorem Serial.Agrees.add {state after : State Table} {serial next : Serial Table} {new : Kept}
    (agrees : serial.Agrees state) (isNext : next.streams = serial.streams ++ [new])
    (connection : next.AgreesWithout after) (isNew : serial.last < new.stream)
    (elsewhere : Elsewhere new.stream state after) (right : new.Agrees after) :
    next.Agrees after where
  toAgreesWithout := connection
  nodup := by
    rw [isNext, List.map_append, List.nodup_append]
    refine ⟨agrees.nodup, by simp, fun stream mem other isOther => ?_⟩
    obtain ⟨kept, isKept, rfl⟩ := List.mem_map.1 mem
    have isOther : other = new.stream := by simpa using isOther
    have := agrees.stream_le isKept
    omega
  streams kept mem := by
    rw [isNext] at mem
    rcases List.mem_append.1 mem with before | isLast
    · refine (agrees.streams kept before).elsewhere ?_ elsewhere
      have := agrees.stream_le before
      omega
    · rw [List.mem_singleton.1 isLast]; exact right

/-- The server forgets some of the streams that it keeps. -/
theorem Serial.Agrees.forget {state : State Table} {serial : Serial Table} {streams : List Kept}
    (agrees : serial.Agrees state) (less : streams.Sublist serial.streams) :
    { serial with streams }.Agrees state where
  toAgreesWithout := { agrees.toAgreesWithout with }
  nodup := agrees.nodup.sublist (less.map _)
  streams kept mem := agrees.streams kept (less.subset mem)

/-! ## What the server has read -/

variable {limits : Limits} {hpack : Compression}

/-- The client's side grows by a step that it is about. -/
theorem elsewhere_client {stream : Nat} {state : State Table} {client : ClientSide Table}
    (last : state.client.lastStream ≤ client.lastStream)
    (requests : ∀ other, other ≠ stream → client.requests other = state.client.requests other)
    (credit : ∀ other, other ≠ stream →
      state.client.streamCredit other ≤ client.streamCredit other)
    (received : ∀ other, state.client.received other ≤ client.received other := by
      exact fun _ => Nat.le_refl _)
    (early : ∀ other ∈ state.client.early, other ∈ client.early := by
      exact fun _ isEarly => isEarly) :
    Elsewhere stream state { state with client } :=
  ⟨last, requests, credit, received, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => id,
    early⟩

theorem requests_setRequest (client : ClientSide Table) (stream : Nat) (request : RequestState) :
    (client.setRequest stream request).requests stream = some request := by
  simp [ClientSide.setRequest]

theorem requests_setRequest_ne (client : ClientSide Table) {stream other : Nat}
    (request : RequestState) (ne : other ≠ stream) :
    (client.setRequest stream request).requests other = client.requests other := by
  simp [ClientSide.setRequest, ne]

/-- A frame that changes nothing of what the server keeps. -/
def Frame.Ignored : Frame → Prop
  | .settingsAck | .ping true _ | .goaway .. | .priority .. | .unknown .. => True
  | _ => False

theorem Serial.Agrees.ignored {state : State hpack.Table} {serial : Serial hpack.Table}
    (agrees : serial.Agrees state) (started : serial.started = true) {frame : Frame}
    (ignored : frame.Ignored) :
    receive limits hpack state (.frame frame) = .next state.client none := by
  unfold receive
  rw [ite_eq_right (by rw [agrees.started, started]; simp)]
  cases frame with
  | ping ack data => cases ack with
    | true => rfl
    | false => exact ignored.elim
  | settingsAck | goaway | priority | unknown => rfl
  | _ => exact ignored.elim

/-- 6.5.2: what a client may choose. -/
def Settings.Allowed (settings : Settings) : Prop :=
  settings.initialWindowSize < 2 ^ 31 ∧
    16384 ≤ settings.maxFrameSize ∧ settings.maxFrameSize < 2 ^ 24

theorem Settings.set_allowed {settings next : Settings} {identifier value : Nat}
    (allowed : settings.Allowed) (isNext : settings.set identifier value = .ok next) :
    next.Allowed := by
  unfold Settings.set at isNext
  unfold Settings.Allowed at allowed ⊢
  split at isNext
  all_goals
    first
      | (split at isNext)
      | skip
    all_goals
      cases isNext
      try exact allowed
  · dsimp only; omega
  · dsimp only; omega

theorem Settings.setAll_allowed {settings next : Settings} {list : List (Nat × Nat)}
    (allowed : settings.Allowed) (isNext : settings.setAll list = .ok next) : next.Allowed := by
  induction list generalizing settings with
  | nil => cases isNext; exact allowed
  | cons setting list ih =>
    unfold Settings.setAll at isNext
    split at isNext
    · next one => exact ih (Settings.set_allowed allowed one) isNext
    · cases isNext

/-- 6.5: a SETTINGS frame of the client. The server acknowledges it at once. -/
theorem Serial.Agrees.settings {state : State hpack.Table} {serial : Serial hpack.Table}
    (agrees : serial.Agrees state) {settings : List (Nat × Nat)} {next : Settings}
    (isNext : (state.client.settings.getLastD {}).setAll settings = .ok next) :
    ∃ client, receive limits hpack state (.frame (.settings settings)) = .next client none ∧
      state.server.acknowledged < client.settings.length ∧
      { serial with
        started := true, initial := next.initialWindowSize
        maxFrame := next.maxFrameSize }.Agrees
          ⟨client, { state.server with acknowledged := state.server.acknowledged + 1 }⟩ := by
  have allowed : next.Allowed := Settings.setAll_allowed
    ⟨by rw [agrees.initial]; exact agrees.bounds.2, by rw [agrees.maxFrame]; exact agrees.sizes⟩
    isNext
  refine ⟨{ state.client with started := true, settings := state.client.settings ++ [next] },
    ?_, ?_, ?_⟩
  · unfold receive
    rw [ite_eq_right (by rintro ⟨-, no⟩; exact no settings rfl)]
    dsimp only [receiveFrame]
    unfold receiveSettings
    rw [isNext]
  · simp [agrees.acknowledged]
  · refine agrees.others (stream := 0) rfl ?_ agrees.ne_zero
      ⟨Nat.le_refl _, fun _ _ => rfl, fun _ _ => Nat.le_refl _, fun _ => Nat.le_refl _,
        fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => id, fun _ isEarly => isEarly⟩
    exact
      { agrees.toAgreesWithout with
        started := rfl
        first := nofun
        acknowledged := by simp [agrees.acknowledged]
        initial := by simp
        maxFrame := by simp
        bounds := ⟨agrees.bounds.1, allowed.1⟩
        sizes := allowed.2 }

/-- 6.7: a PING frame of the client. The server may answer it. -/
theorem Serial.Agrees.ping {state : State hpack.Table} {serial : Serial hpack.Table}
    (agrees : serial.Agrees state) (started : serial.started = true) (data : Bytes) :
    ∃ client, receive limits hpack state (.frame (.ping false data)) = .next client none ∧
      state.server.answered.count data < client.pings.count data ∧
      serial.Agrees { state with client } := by
  refine ⟨{ state.client with pings := state.client.pings ++ [data] }, ?_, ?_, ?_⟩
  · unfold receive
    rw [ite_eq_right (by rw [agrees.started, started]; simp)]
    rfl
  · have := agrees.answered data
    simp only [List.count_append, List.count_singleton_self]
    omega
  · refine agrees.others (stream := 0) rfl ?_ agrees.ne_zero
      (elsewhere_client (Nat.le_refl _) (fun _ _ => rfl) fun _ _ => Nat.le_refl _)
    exact
      { agrees.toAgreesWithout with
        answered := fun other => by
          have := agrees.answered other
          simp only [List.count_append]
          omega }

/-- 6.9: a WINDOW_UPDATE frame of the client for the connection. -/
theorem Serial.Agrees.connectionWindow {state : State hpack.Table} {serial : Serial hpack.Table}
    (agrees : serial.Agrees state) (started : serial.started = true) {increment window : Nat}
    (grows : window ≤ serial.window + increment) :
    ∃ client, receive limits hpack state (.frame (.windowUpdate 0 increment)) =
        .next client none ∧
      { serial with window }.Agrees { state with client } := by
  refine ⟨{ state.client with credit := state.client.credit + increment }, ?_, ?_⟩
  · unfold receive
    rw [ite_eq_right (by rw [agrees.started, started]; simp)]
    rfl
  · refine agrees.others (stream := 0) rfl ?_ agrees.ne_zero
      (elsewhere_client (Nat.le_refl _) (fun _ _ => rfl) fun _ _ => Nat.le_refl _)
    exact
      { agrees.toAgreesWithout with
        window := by
          have := agrees.window
          unfold State.window at this ⊢
          dsimp only
          omega }

/-- What the server keeps, with other streams. -/
abbrev Serial.keep (serial : Serial Table) (streams : List Kept) : Serial Table :=
  { serial with streams }

theorem Serial.Agrees.at {state : State Table} {serial : Serial Table} {front back : List Kept}
    {kept : Kept} (agrees : serial.Agrees state) (isAt : serial.streams = front ++ kept :: back) :
    kept.Agrees state :=
  agrees.streams kept (by rw [isAt]; simp)

/-- What a step of the client about a stream changes: the table, and what it says of this stream. Octets
of DATA count for the connection too. -/
structure AboutStream (stream : Nat) (decoder : Table) (before after : ClientSide Table) :
    Prop where
  same : after = { before with
    decoder, requests := after.requests, streamCredit := after.streamCredit
    received := after.received, early := after.early }
  requests : ∀ other, other ≠ stream → after.requests other = before.requests other
  credit : ∀ other, other ≠ stream → before.streamCredit other ≤ after.streamCredit other
  received : ∀ other, before.received other ≤ after.received other
  early : ∀ other ∈ before.early, other ∈ after.early

theorem AboutStream.without {stream : Nat} {decoder : Table} {state : State Table}
    {client : ClientSide Table} {serial : Serial Table}
    (about : AboutStream stream decoder state.client client)
    (agrees : serial.AgreesWithout state) (streams : List Kept) :
    { serial with decoder, streams }.AgreesWithout { state with client } := by
  have received := about.received 0
  have granted := agrees.granted
  rw [about.same]
  exact
    { agrees with
      decoder := rfl
      window := agrees.window
      granted := by dsimp only; omega }

theorem AboutStream.elsewhere {stream : Nat} {decoder : Table} {state : State Table}
    {client : ClientSide Table} (about : AboutStream stream decoder state.client client) :
    Elsewhere stream state { state with client } :=
  elsewhere_client (by rw [about.same]; exact Nat.le_refl _) about.requests about.credit
    about.received about.early

/-- A stream that the client has opened stays so. -/
theorem AboutStream.opened {stream : Nat} {decoder : Table} {before after : ClientSide Table}
    (about : AboutStream stream decoder before after) {other : Nat} (opened : ¬ before.Idle other) :
    ¬ after.Idle other := by
  rw [about.same]; exact opened

theorem aboutStream_setRequest (client : ClientSide Table) (stream : Nat) (decoder : Table)
    (request : RequestState) :
    AboutStream stream decoder client ({ client with decoder }.setRequest stream request) :=
  ⟨rfl, fun _ ne => requests_setRequest_ne { client with decoder } request ne,
    fun _ _ => Nat.le_refl _, fun _ => Nat.le_refl _, fun _ isEarly => isEarly⟩

theorem aboutStream_decoder (client : ClientSide Table) (stream : Nat) (decoder : Table) :
    AboutStream stream decoder client { client with decoder } :=
  ⟨rfl, fun _ _ => rfl, fun _ _ => Nat.le_refl _, fun _ => Nat.le_refl _, fun _ isEarly => isEarly⟩

/-- 6.1: a DATA frame whose content is discarded. -/
theorem aboutStream_takes (client : ClientSide Table) (stream length : Nat) :
    AboutStream stream client.decoder client (client.takes stream length) :=
  ⟨rfl, fun _ _ => rfl, fun _ _ => Nat.le_refl _, client.takes_received stream length,
    fun _ isEarly => isEarly⟩

/-- 6.1: a DATA frame of a request that is arriving. -/
theorem aboutStream_content (client : ClientSide Table) (stream length : Nat)
    (request : RequestState) :
    AboutStream stream client.decoder client
      ((client.takes stream length).setRequest stream request) :=
  ⟨rfl, fun _ ne => requests_setRequest_ne (client.takes stream length) request ne,
    fun _ _ => Nat.le_refl _, client.takes_received stream length, fun _ isEarly => isEarly⟩

/-- 8.1: a DATA frame of a request that is arriving, which may make its content too long. -/
theorem aboutStream_marked (client : ClientSide Table) (stream length : Nat)
    (request : RequestState) {early : List Nat} (grows : ∀ other ∈ client.early, other ∈ early) :
    AboutStream stream client.decoder client
      ({ client.takes stream length with early }.setRequest stream request) :=
  ⟨rfl, fun _ ne => requests_setRequest_ne _ request ne,
    fun _ _ => Nat.le_refl _, client.takes_received stream length, grows⟩

/-- 6.9: the server has read a DATA frame whose payload has `length` octets. -/
abbrev Serial.reads (serial : Serial Table) (length : Nat) : Serial Table :=
  { serial with consumed := serial.consumed + length }

/-- A DATA frame counts for the connection, whatever becomes of its content. -/
theorem AboutStream.reads {stream length : Nat} {state : State Table} {client : ClientSide Table}
    {serial : Serial Table} (about : AboutStream stream state.client.decoder state.client client)
    (received : client.received = (state.client.takes stream length).received)
    (agrees : serial.AgreesWithout state) (streams : List Kept) :
    ((serial.reads length).keep streams).AgreesWithout { state with client } := by
  have without := about.without agrees streams
  rw [agrees.decoder] at without
  exact
    { without with
      window := without.window
      granted := by
        have granted := agrees.granted
        have counted : client.received 0 = state.client.received 0 + length := by
          rw [received]; rfl
        dsimp only [Serial.keep, Serial.reads]
        rw [counted]
        omega }

/-- 6.9: a WINDOW_UPDATE frame for a stream that the server keeps. -/
theorem Serial.Agrees.streamWindow {state : State hpack.Table} {serial : Serial hpack.Table}
    {front back : List Kept} {kept : Kept} (agrees : serial.Agrees state)
    (started : serial.started = true) (isAt : serial.streams = front ++ kept :: back)
    {increment credit : Nat} (grows : credit ≤ kept.credit + increment) :
    ∃ client, receive limits hpack state (.frame (.windowUpdate kept.stream increment)) =
        .next client none ∧
      (serial.keep (front ++ { kept with credit } :: back)).Agrees { state with client } := by
  have right := agrees.at isAt
  have about : AboutStream kept.stream state.client.decoder state.client { state.client with
      streamCredit := fun other =>
        if other = kept.stream then state.client.streamCredit other + increment
        else state.client.streamCredit other } :=
    ⟨rfl, fun _ _ => rfl, fun _ ne => by simp [ne], fun _ => Nat.le_refl _,
      fun _ isEarly => isEarly⟩
  refine ⟨_, ?_, agrees.update isAt rfl ?_ rfl about.elsewhere ?_⟩
  · unfold receive
    rw [ite_eq_right (by rw [agrees.started, started]; simp)]
    dsimp only [receiveFrame]
    unfold receiveWindowUpdate
    rw [ite_eq_right right.ne_zero, ite_eq_right right.opened]
  · have := about.without agrees.toAgreesWithout (front ++ { kept with credit } :: back)
    rwa [agrees.decoder] at this
  · refine ⟨right.opened, ?_, right.sent, right.granted, right.progress, right.early⟩
    have := right.credit
    simp only [↓reduceIte]
    omega

/-- 6.9: a WINDOW_UPDATE frame for a stream that the server does not keep. -/
theorem Serial.Agrees.windowElsewhere {state : State hpack.Table} {serial : Serial hpack.Table}
    (agrees : serial.Agrees state) (started : serial.started = true) {stream increment : Nat}
    (opened : byClient stream ∧ stream ≤ serial.last)
    (absent : ∀ kept ∈ serial.streams, kept.stream ≠ stream) :
    ∃ client, receive limits hpack state (.frame (.windowUpdate stream increment)) =
        .next client none ∧ serial.Agrees { state with client } := by
  have about : AboutStream stream state.client.decoder state.client { state.client with
      streamCredit := fun other =>
        if other = stream then state.client.streamCredit other + increment
        else state.client.streamCredit other } :=
    ⟨rfl, fun _ _ => rfl, fun _ ne => by simp [ne], fun _ => Nat.le_refl _,
      fun _ isEarly => isEarly⟩
  refine ⟨_, ?_, agrees.others rfl ?_ absent about.elsewhere⟩
  · unfold receive
    rw [ite_eq_right (by rw [agrees.started, started]; simp)]
    dsimp only [receiveFrame]
    unfold receiveWindowUpdate
    rw [ite_eq_right (by rintro rfl; exact absurd opened.1 (by decide)),
      ite_eq_right (not_idle_iff.2 ⟨opened.1, by rw [agrees.last]; exact Nat.not_lt.2 opened.2⟩)]
  · have := about.without agrees.toAgreesWithout serial.streams
    rwa [agrees.decoder] at this

/-- What RST_STREAM does to a stream that is not idle. -/
theorem receiveReset_opened (state : State Table) {stream : Nat}
    (opened : ¬ state.client.Idle stream) :
    ∃ client, receiveReset state stream = .next client none ∧
      AboutStream stream state.client.decoder state.client client ∧
      ((∃ request, state.client.requests stream = some request) →
        ∃ request, client.requests stream = some request) := by
  unfold receiveReset
  rw [ite_eq_right opened]
  split
  · exact ⟨_, rfl, aboutStream_setRequest _ _ _ _, fun _ => ⟨_, requests_setRequest _ _ _⟩⟩
  · exact ⟨_, rfl, aboutStream_decoder _ _ _, id⟩

/-- 6.4: a RST_STREAM frame for a stream that the server keeps. The client sends nothing
more on it. -/
theorem Serial.Agrees.resetByClient {state : State hpack.Table} {serial : Serial hpack.Table}
    {front back : List Kept} {kept : Kept} (agrees : serial.Agrees state)
    (started : serial.started = true) (isAt : serial.streams = front ++ kept :: back)
    (code : Nat) :
    ∃ client, receive limits hpack state (.frame (.rstStream kept.stream code)) =
        .next client none ∧
      (serial.keep (front ++ { kept with progress := .discarding } :: back)).Agrees
        { state with client } := by
  have right := agrees.at isAt
  obtain ⟨client, resets, about, known⟩ := receiveReset_opened state right.opened
  refine ⟨client, ?_, agrees.update isAt rfl ?_ rfl about.elsewhere ?_⟩
  · unfold receive
    rw [ite_eq_right (by rw [agrees.started, started]; simp)]
    exact resets
  · have := about.without agrees.toAgreesWithout
      (front ++ { kept with progress := .discarding } :: back)
    rwa [agrees.decoder] at this
  · exact ⟨about.opened right.opened,
      Nat.le_trans right.credit (by
        unfold receiveReset at resets
        rw [ite_eq_right right.opened] at resets
        split at resets <;> (cases resets; exact Nat.le_refl _)), right.sent,
      right.grantedOf (about.received _), known right.known,
      fun isEarly => about.early _ (right.early isEarly)⟩

/-- 6.4: a RST_STREAM frame for a stream that the server does not keep. -/
theorem Serial.Agrees.resetElsewhere {state : State hpack.Table} {serial : Serial hpack.Table}
    (agrees : serial.Agrees state) (started : serial.started = true) {stream : Nat} (code : Nat)
    (opened : byClient stream ∧ stream ≤ serial.last)
    (absent : ∀ kept ∈ serial.streams, kept.stream ≠ stream) :
    ∃ client, receive limits hpack state (.frame (.rstStream stream code)) = .next client none ∧
      serial.Agrees { state with client } := by
  obtain ⟨client, resets, about, -⟩ := receiveReset_opened state (stream := stream)
    (not_idle_iff.2 ⟨opened.1, by rw [agrees.last]; exact Nat.not_lt.2 opened.2⟩)
  refine ⟨client, ?_, agrees.others rfl ?_ absent about.elsewhere⟩
  · unfold receive
    rw [ite_eq_right (by rw [agrees.started, started]; simp)]
    exact resets
  · have := about.without agrees.toAgreesWithout serial.streams
    rwa [agrees.decoder] at this

/-! ## Messages -/

/-- The message that has just arrived, if there is one. -/
def Progress.request : Progress → Option (Except Refusal Request)
  | .arrived request => some request
  | _ => none

/-- The server does not read the message of the stream any more: a handler has got the request, or
the response has begun, or the server has nothing more to do with the stream. 8.7: the server does
not refuse such a stream (`Serial.Agrees.sendReset`). -/
def Progress.Past : Progress → Prop
  | .handling .. | .streaming .. | .sending .. | .answered _ | .discarding => True
  | _ => False

/-- 8.1: what the header section that opens a stream makes of it. -/
def opening (limits : Limits) (endStream : Bool) (fields : List Field) : Progress :=
  if endStream = true then .arrived (readRequest limits fields [])
  else if limits.head < Hpack.listSize fields then .arrived (.error .headTooLong)
  else .receiving fields []

/-- 8.1: the header section that opens a stream is too long, and does not end the message: the
server refuses the message before it has ended. -/
def opensEarly (limits : Limits) (endStream : Bool) (fields : List Field) : Bool :=
  !endStream && decide (limits.head < Hpack.listSize fields)

/-- 8.1: a DATA frame makes the content of a request too long, and does not end the message: the
server refuses the message before it has ended. -/
def dataEarly (limits : Limits) (content : Bytes) (endStream : Bool) (data : Bytes) : Bool :=
  !endStream && decide (limits.body < (content ++ data).length)

/-- 8.1: what a DATA frame makes of a stream whose request is arriving. -/
def withData (limits : Limits) (fields : List Field) (content : Bytes) (endStream : Bool)
    (data : Bytes) : Progress :=
  if endStream = true then .arrived (readRequest limits fields (content ++ data))
  else if limits.body < (content ++ data).length then .arrived (.error .bodyTooLong)
  else .receiving fields (content ++ data)

/-- 8.1: what a second header section makes of a stream whose request is arriving. -/
def withSection (limits : Limits) (fields : List Field) (content : Bytes) (endStream : Bool)
    (trailer : List Field) : Progress :=
  if endStream = true then
    .arrived (withTrailer limits trailer (readRequest limits fields content))
  else .arrived (.error .malformed)

theorem hears_some {server : ServerSide Table} {stream : Nat}
    (heard : ¬ server.Ignores stream) (request : Except Refusal Request) :
    server.hears stream request = some (stream, request) := by
  unfold ServerSide.hears; rw [ite_eq_right heard]

/-- 5.1.1, 8.1: a header section opens a stream, and the server keeps it. If the client may wait for
100 Continue, the server may send it. -/
theorem Serial.Agrees.opens (unique : hpack.Unique) {state : State hpack.Table}
    {serial : Serial hpack.Table} (agrees : serial.Agrees state) (started : serial.started = true)
    {stream : Nat} (byClient : byClient stream) (isNew : serial.last < stream)
    (small : stream < 2 ^ 31) {block : Bytes} {fields : List Field} {decoder : hpack.Table} (endStream : Bool)
    (isBlock : hpack.IsFieldBlock serverSettings.headerTableSize serial.decoder block fields
      decoder) :
    ∃ client, receive limits hpack state (.block stream endStream block) =
        .next client ((opening limits endStream fields).request.map (stream, ·)) ∧
      { serial with
        decoder, last := stream
        streams := serial.streams ++ [Kept.new stream (opening limits endStream fields)
          (opensEarly limits endStream fields)] }.Agrees
          { state with client } ∧
      (opening limits endStream fields = .receiving fields [] → ExpectsContinue fields →
        State.MayContinue { state with client } stream) := by
  have heard := agrees.hears_new isNew
  obtain ⟨none, zero⟩ := agrees.unopened stream isNew
  have keeps : ∀ (expecting early : List Nat) (request : RequestState) (progress : Progress)
      (mark : Bool),
      (∀ state' : State hpack.Table, state'.client.requests stream = some request →
        state'.server = state.server → progress.Agrees state' stream) →
      (∀ other ∈ state.client.early, other ∈ early) → (mark = true → stream ∈ early) →
      { serial with
        decoder, last := stream
        streams := serial.streams ++ [Kept.new stream progress mark] }.Agrees
          { state with client := { state.client with
            decoder, lastStream := stream, expecting, early }.setRequest stream request } := by
    intro expecting early request progress mark right grows marked
    refine agrees.add rfl ?_ isNew (elsewhere_client
      (by rw [agrees.last]; exact Nat.le_of_lt isNew)
      (fun other ne => requests_setRequest_ne _ request ne) (fun _ _ => Nat.le_refl _)
      (early := grows))
      ⟨not_idle_iff.2 ⟨byClient, Nat.lt_irrefl _⟩, Nat.zero_le _, zero,
        by
          show (state.server.granted stream : Int) + 0 ≤ _
          rw [agrees.ungranted stream isNew]; exact Int.natCast_nonneg _,
        right ⟨_, state.server⟩ (requests_setRequest _ _ _) rfl, marked⟩
    exact
      { agrees.toAgreesWithout with
        decoder := rfl
        last := rfl
        first := fun is => absurd (started.symm.trans is) (by decide)
        reset := fun other mem => Nat.le_trans (agrees.reset other mem) (Nat.le_of_lt isNew)
        continued := fun other mem =>
          Nat.le_trans (agrees.continued other mem) (Nat.le_of_lt isNew)
        unopened := fun other above => agrees.unopened other (Nat.lt_trans isNew above)
        lastResponse := Nat.le_trans agrees.lastResponse (Nat.le_of_lt isNew)
        ungranted := fun other above => agrees.ungranted other (Nat.lt_trans isNew above)
        bounds := ⟨small, agrees.bounds.2⟩ }
  have reads : receive limits hpack state (.block stream endStream block) =
      receiveBlock limits hpack state stream endStream block := by
    unfold receive
    rw [ite_eq_right (by rw [agrees.started, started]; simp)]
  rw [reads]
  unfold receiveBlock
  rw [agrees.decoder, decode_eq_some unique isBlock]
  dsimp only
  rw [ite_eq_right (fun no => no byClient), ite_eq_left (by rw [agrees.last]; exact isNew)]
  unfold opening opensEarly
  cases endStream with
  | true =>
    simp only [↓reduceIte, arrival_eq_readRequest, hears_some heard, Progress.request,
      Option.map_some, Bool.not_true, Bool.false_and]
    exact ⟨_, rfl, keeps _ state.client.early _ (.arrived (readRequest limits fields [])) false
      (fun state' isRequest same => ⟨isRequest, by rw [same]; exact none, by rw [same]; exact heard⟩)
      (fun _ isEarly => isEarly) nofun, by simp⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, hears_some heard, Bool.not_false, Bool.true_and]
    by_cases long : limits.head < Hpack.listSize fields
    · simp only [ite_eq_left long, Progress.request, Option.map_some, decide_eq_true long]
      exact ⟨_, rfl, keeps _ (stream :: state.client.early) _ (.arrived (.error .headTooLong)) true
        (fun state' isRequest same => ⟨isRequest, by rw [same]; exact none, by rw [same]; exact heard⟩)
        (fun _ isEarly => List.mem_cons_of_mem _ isEarly) (fun _ => List.mem_cons_self ..),
        by simp⟩
    · simp only [ite_eq_right long, Progress.request, Option.map_none, decide_eq_false long]
      refine ⟨_, rfl, keeps _ state.client.early _ (.receiving fields []) false
        (fun state' isRequest same => ⟨isRequest, by rw [same]; exact none, by rw [same]; exact heard⟩)
        (fun _ isEarly => isEarly) nofun,
        fun _ expects => ⟨?_, ?_, none, heard⟩⟩
      · dsimp only [ClientSide.setRequest]
        rw [ite_eq_left expects]
        exact List.mem_cons_self ..
      · exact fun mem => absurd (agrees.continued _ mem) (Nat.not_le.2 isNew)

/-- 8.1: another header section on a stream whose request is arriving: trailers, which end the
message, or a message that is malformed. -/
theorem Serial.Agrees.section (unique : hpack.Unique) {state : State hpack.Table}
    {serial : Serial hpack.Table} {front back : List Kept} {kept : Kept}
    (agrees : serial.Agrees state) (started : serial.started = true)
    (isAt : serial.streams = front ++ kept :: back) {fields trailer : List Field} {content : Bytes}
    (receiving : kept.progress = .receiving fields content)
    {block : Bytes} {decoder : hpack.Table} (endStream : Bool)
    (isBlock : hpack.IsFieldBlock serverSettings.headerTableSize serial.decoder block trailer
      decoder) :
    ∃ client, receive limits hpack state (.block kept.stream endStream block) =
        .next client ((withSection limits fields content endStream trailer).request.map
          (kept.stream, ·)) ∧
      { serial with
        decoder
        streams := front ++ { kept with
          progress := withSection limits fields content endStream trailer } :: back }.Agrees
          { state with client } := by
  have right := agrees.at isAt
  have progress := right.progress
  rw [receiving] at progress
  obtain ⟨isRequest, none, heard⟩ := progress
  have keeps : ∀ request : Except Refusal Request,
      { serial with
        decoder
        streams := front ++ { kept with progress := .arrived request } :: back }.Agrees
          ⟨{ state.client with decoder }.setRequest kept.stream (.arrived request),
            state.server⟩ := fun request => by
    have about := aboutStream_setRequest state.client kept.stream decoder (.arrived request)
    exact agrees.update isAt rfl (about.without agrees.toAgreesWithout _) rfl about.elsewhere
      ⟨about.opened right.opened, right.credit, right.sent, right.granted,
        ⟨requests_setRequest _ _ _, none, heard⟩,
        fun isEarly => about.early _ (right.early isEarly)⟩
  obtain ⟨client, below⟩ := not_idle_iff.1 right.opened
  have reads : receive limits hpack state (.block kept.stream endStream block) =
      receiveBlock limits hpack state kept.stream endStream block := by
    unfold receive
    rw [ite_eq_right (by rw [agrees.started, started]; simp)]
  rw [reads]
  unfold receiveBlock
  rw [agrees.decoder, decode_eq_some unique isBlock]
  dsimp only
  rw [ite_eq_right (fun no => no client), ite_eq_right below, isRequest]
  unfold withSection
  cases endStream with
  | true =>
    simp only [↓reduceIte, arrival_eq_readRequest, hears_some heard, Progress.request,
      Option.map_some]
    exact ⟨_, rfl, keeps _⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, hears_some heard, Progress.request,
      Option.map_some]
    exact ⟨_, rfl, keeps (.error .malformed)⟩

/-- 8.1: content arrives on a stream whose request is arriving. -/
theorem Serial.Agrees.content {state : State hpack.Table}
    {serial : Serial hpack.Table} {front back : List Kept} {kept : Kept}
    (agrees : serial.Agrees state) (started : serial.started = true)
    (isAt : serial.streams = front ++ kept :: back) {fields : List Field} {content : Bytes}
    (receiving : kept.progress = .receiving fields content) (endStream : Bool) (data : Bytes)
    (padding : Option Bytes) :
    ∃ client, receive limits hpack state (.frame (.data kept.stream endStream data padding)) =
        .next client ((withData limits fields content endStream data).request.map
          (kept.stream, ·)) ∧
      ((serial.reads (dataLength data padding)).keep (front ++ { kept with
        consumed := kept.consumed + dataLength data padding
        progress := withData limits fields content endStream data
        early := dataEarly limits content endStream data } :: back)).Agrees
          { state with client } := by
  have right := agrees.at isAt
  have progress := right.progress
  rw [receiving] at progress
  obtain ⟨isRequest, none, heard⟩ := progress
  have keeps : ∀ (early : List Nat) (request : RequestState) (progress : Progress) (mark : Bool),
      (∀ state' : State hpack.Table, state'.client.requests kept.stream = some request →
        state'.server = state.server → progress.Agrees state' kept.stream) →
      (∀ other ∈ state.client.early, other ∈ early) → (mark = true → kept.stream ∈ early) →
      ((serial.reads (dataLength data padding)).keep (front ++ { kept with
        consumed := kept.consumed + dataLength data padding, progress
        early := mark } :: back)).Agrees
        ⟨{ state.client.takes kept.stream (dataLength data padding) with early }.setRequest
          kept.stream request, state.server⟩ := by
    intro early request progress mark isRight grows marked
    have about := aboutStream_marked state.client kept.stream (dataLength data padding) request
      grows
    exact agrees.update isAt rfl (about.reads rfl agrees.toAgreesWithout _) rfl about.elsewhere
      ⟨about.opened right.opened, right.credit, right.sent, by
        have := right.granted
        show _ ≤ ((if kept.stream = 0 ∨ kept.stream = kept.stream then _ else _ : Nat) : Int)
        rw [ite_eq_left (.inr rfl)]
        dsimp only
        omega,
        isRight ⟨_, state.server⟩ (requests_setRequest _ _ _) rfl, marked⟩
  have reads : receive limits hpack state (.frame (.data kept.stream endStream data padding)) =
      receiveData limits state kept.stream endStream data (dataLength data padding) := by
    unfold receive
    rw [ite_eq_right (by rw [agrees.started, started]; simp)]
    rfl
  rw [reads]
  unfold receiveData
  rw [ite_eq_right right.opened, isRequest]
  dsimp only
  unfold withData dataEarly
  cases endStream with
  | true =>
    simp only [↓reduceIte, arrival_eq_readRequest, hears_some heard, Progress.request,
      Option.map_some, Bool.not_true, Bool.false_and]
    exact ⟨_, rfl, keeps state.client.early _
      (.arrived (readRequest limits fields (content ++ data))) false
      (fun state' isRequest same => ⟨isRequest, by rw [same]; exact none, by rw [same]; exact heard⟩)
      (fun _ isEarly => isEarly) nofun⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, hears_some heard, Bool.not_false, Bool.true_and]
    by_cases long : limits.body < (content ++ data).length
    · simp only [ite_eq_left long, Progress.request, Option.map_some, decide_eq_true long]
      exact ⟨_, rfl, keeps (kept.stream :: state.client.early) _ (.arrived (.error .bodyTooLong))
        true
        (fun state' isRequest same => ⟨isRequest, by rw [same]; exact none, by rw [same]; exact heard⟩)
        (fun _ isEarly => List.mem_cons_of_mem _ isEarly) (fun _ => List.mem_cons_self ..)⟩
    · simp only [ite_eq_right long, Progress.request, Option.map_none, decide_eq_false long]
      exact ⟨_, rfl, keeps state.client.early _ (.receiving fields (content ++ data)) false
        (fun state' isRequest same => ⟨isRequest, by rw [same]; exact none, by rw [same]; exact heard⟩)
        (fun _ isEarly => isEarly) nofun⟩

/-- 4.3, 5.1: a header section on a stream whose message the server does not read any more. It changes
the table only. -/
theorem Serial.Agrees.pastSection (unique : hpack.Unique) {state : State hpack.Table}
    {serial : Serial hpack.Table} {front back : List Kept} {kept : Kept}
    (agrees : serial.Agrees state) (started : serial.started = true)
    (isAt : serial.streams = front ++ kept :: back) (past : kept.progress.Past)
    {block : Bytes} {trailer : List Field} {decoder : hpack.Table} (endStream : Bool)
    (isBlock : hpack.IsFieldBlock serverSettings.headerTableSize serial.decoder block trailer
      decoder) :
    ∃ client arrived, receive limits hpack state (.block kept.stream endStream block) =
        .next client arrived ∧
      { serial with decoder }.Agrees { state with client } := by
  have right := agrees.at isAt
  have progress := right.progress
  obtain ⟨client, below⟩ := not_idle_iff.1 right.opened
  have keeps : ∀ client, AboutStream kept.stream decoder state.client client →
      client.streamCredit = state.client.streamCredit →
      kept.progress.Agrees { state with client } kept.stream →
      { serial with decoder }.Agrees { state with client } := fun client about credit isRight =>
    agrees.update isAt isAt (about.without agrees.toAgreesWithout _) rfl about.elsewhere
      ⟨about.opened right.opened, by rw [credit]; exact right.credit, right.sent,
        right.grantedOf (about.received _), isRight,
        fun isEarly => about.early _ (right.early isEarly)⟩
  have reads : receive limits hpack state (.block kept.stream endStream block) =
      receiveBlock limits hpack state kept.stream endStream block := by
    unfold receive
    rw [ite_eq_right (by rw [agrees.started, started]; simp)]
  rw [reads]
  unfold receiveBlock
  rw [agrees.decoder, decode_eq_some unique isBlock]
  dsimp only
  rw [ite_eq_right (fun no => no client), ite_eq_right below]
  generalize kept.progress = how at past progress keeps
  cases how with
  | receiving | arrived => exact past.elim
  | handling request =>
    rw [progress.1]
    exact ⟨_, _, rfl, keeps _ (aboutStream_decoder _ _ _) rfl progress⟩
  | streaming request soFar rest =>
    rw [progress.1]
    exact ⟨_, _, rfl, keeps _ (aboutStream_decoder _ _ _) rfl progress⟩
  | sending request response rest =>
    rw [progress.1]
    cases request <;>
      exact ⟨_, _, rfl, keeps _ (aboutStream_decoder _ _ _) rfl progress⟩
  | answered request =>
    rw [progress.1]
    cases request <;>
      exact ⟨_, _, rfl, keeps _ (aboutStream_decoder _ _ _) rfl progress⟩
  | discarding =>
    obtain ⟨request, isRequest⟩ := progress
    rw [isRequest]
    cases request with
    | started fields content =>
      cases endStream with
      | true =>
        exact ⟨_, _, rfl, keeps _ (aboutStream_setRequest _ _ _ _) rfl
          ⟨_, requests_setRequest _ _ _⟩⟩
      | false =>
        exact ⟨_, _, rfl, keeps _ (aboutStream_setRequest _ _ _ _) rfl
          ⟨_, requests_setRequest _ _ _⟩⟩
    | ended | refused | failed =>
      exact ⟨_, _, rfl, keeps _ (aboutStream_decoder _ _ _) rfl ⟨_, isRequest⟩⟩

/-- 6.1: content on a stream whose message the server does not read any more. It only counts for the
window of the connection. -/
theorem Serial.Agrees.pastContent {state : State hpack.Table}
    {serial : Serial hpack.Table} {front back : List Kept} {kept : Kept}
    (agrees : serial.Agrees state) (started : serial.started = true)
    (isAt : serial.streams = front ++ kept :: back) (past : kept.progress.Past)
    (endStream : Bool) (data : Bytes) (padding : Option Bytes) :
    ∃ client arrived, receive limits hpack state
        (.frame (.data kept.stream endStream data padding)) = .next client arrived ∧
      (serial.reads (dataLength data padding)).Agrees { state with client } := by
  have right := agrees.at isAt
  have progress := right.progress
  have keeps : ∀ client, AboutStream kept.stream state.client.decoder state.client client →
      client.received =
        (state.client.takes kept.stream (dataLength data padding)).received →
      client.streamCredit = state.client.streamCredit →
      kept.progress.Agrees { state with client } kept.stream →
      (serial.reads (dataLength data padding)).Agrees { state with client } :=
    fun client about received credit isRight =>
      agrees.update isAt isAt (about.reads received agrees.toAgreesWithout serial.streams) rfl
        about.elsewhere ⟨about.opened right.opened, by rw [credit]; exact right.credit, right.sent,
          right.grantedOf (about.received _), isRight,
          fun isEarly => about.early _ (right.early isEarly)⟩
  have reads : receive limits hpack state (.frame (.data kept.stream endStream data padding)) =
      receiveData limits state kept.stream endStream data (dataLength data padding) := by
    unfold receive
    rw [ite_eq_right (by rw [agrees.started, started]; simp)]
    rfl
  rw [reads]
  unfold receiveData
  rw [ite_eq_right right.opened]
  generalize kept.progress = how at past progress keeps
  cases how with
  | receiving | arrived => exact past.elim
  | handling request =>
    rw [progress.1]
    exact ⟨_, _, rfl, keeps _ (aboutStream_takes _ _ _) rfl rfl progress⟩
  | streaming request soFar rest =>
    rw [progress.1]
    exact ⟨_, _, rfl, keeps _ (aboutStream_takes _ _ _) rfl rfl progress⟩
  | sending request response rest =>
    rw [progress.1]
    cases request <;>
      exact ⟨_, _, rfl, keeps _ (aboutStream_takes _ _ _) rfl rfl progress⟩
  | answered request =>
    rw [progress.1]
    cases request <;>
      exact ⟨_, _, rfl, keeps _ (aboutStream_takes _ _ _) rfl rfl progress⟩
  | discarding =>
    obtain ⟨request, isRequest⟩ := progress
    rw [isRequest]
    cases request with
    | started fields content =>
      dsimp only
      split
      · exact ⟨_, _, rfl, keeps _ (aboutStream_content _ _ _ _) rfl rfl
          ⟨_, requests_setRequest _ _ _⟩⟩
      · split
        · exact ⟨_, _, rfl, keeps _
            (aboutStream_marked _ _ _ _ fun _ isEarly => List.mem_cons_of_mem _ isEarly) rfl rfl
            ⟨_, requests_setRequest _ _ _⟩⟩
        · exact ⟨_, _, rfl, keeps _ (aboutStream_content _ _ _ _) rfl rfl
            ⟨_, requests_setRequest _ _ _⟩⟩
    | ended | refused | failed =>
      exact ⟨_, _, rfl, keeps _ (aboutStream_takes _ _ _) rfl rfl ⟨_, isRequest⟩⟩

/-- 6.1: content on a stream that the server does not keep. It only counts for the window
of the connection. -/
theorem Serial.Agrees.contentElsewhere {state : State hpack.Table} {serial : Serial hpack.Table}
    (agrees : serial.Agrees state) (started : serial.started = true) {stream : Nat}
    (opened : byClient stream ∧ stream ≤ serial.last)
    (absent : ∀ kept ∈ serial.streams, kept.stream ≠ stream) (endStream : Bool) (data : Bytes)
    (padding : Option Bytes) :
    ∃ client arrived, receive limits hpack state
        (.frame (.data stream endStream data padding)) = .next client arrived ∧
      (serial.reads (dataLength data padding)).Agrees { state with client } := by
  have keeps : ∀ client, AboutStream stream state.client.decoder state.client client →
      client.received = (state.client.takes stream (dataLength data padding)).received →
      (serial.reads (dataLength data padding)).Agrees { state with client } :=
    fun client about received =>
      agrees.others rfl (about.reads received agrees.toAgreesWithout serial.streams) absent
        about.elsewhere
  have reads : receive limits hpack state (.frame (.data stream endStream data padding)) =
      receiveData limits state stream endStream data (dataLength data padding) := by
    unfold receive
    rw [ite_eq_right (by rw [agrees.started, started]; simp)]
    rfl
  rw [reads]
  unfold receiveData
  rw [ite_eq_right (not_idle_iff.2 ⟨opened.1, by rw [agrees.last]; exact Nat.not_lt.2 opened.2⟩)]
  split
  · split
    · exact ⟨_, _, rfl, keeps _ (aboutStream_content _ _ _ _) rfl⟩
    · split
      · exact ⟨_, _, rfl, keeps _
          (aboutStream_marked _ _ _ _ fun _ isEarly => List.mem_cons_of_mem _ isEarly) rfl⟩
      · exact ⟨_, _, rfl, keeps _ (aboutStream_content _ _ _ _) rfl⟩
  · exact ⟨_, _, rfl, keeps _ (aboutStream_takes _ _ _) rfl⟩

/-! ## Errors of a stream -/

theorem aboutStream_failStream (client : ClientSide Table) (stream : Nat) :
    AboutStream stream client.decoder client (client.failStream stream) := by
  unfold ClientSide.failStream
  split
  · exact aboutStream_setRequest client stream client.decoder .failed
  · exact aboutStream_decoder client stream client.decoder

/-- 5.4.2: an error of a stream that the server keeps. What the client still sends on it is
discarded. -/
theorem Serial.Agrees.fail {state : State hpack.Table} {serial : Serial hpack.Table}
    {front back : List Kept} {kept : Kept} (agrees : serial.Agrees state)
    (isAt : serial.streams = front ++ kept :: back) :
    (serial.keep (front ++ { kept with progress := .discarding } :: back)).Agrees
      { state with client := state.client.failStream kept.stream } := by
  have right := agrees.at isAt
  have about := aboutStream_failStream state.client kept.stream
  have without := about.without agrees.toAgreesWithout
    (front ++ { kept with progress := .discarding } :: back)
  rw [agrees.decoder] at without
  obtain ⟨request, isRequest⟩ := right.known
  refine agrees.update isAt rfl without rfl about.elsewhere
    ⟨about.opened right.opened, ?_, right.sent, right.grantedOf (about.received _), ?_,
      fun isEarly => about.early _ (right.early isEarly)⟩
  · refine Nat.le_trans right.credit ?_
    unfold ClientSide.failStream
    split <;> exact Nat.le_refl _
  · show ∃ request, (state.client.failStream kept.stream).requests kept.stream = some request
    unfold ClientSide.failStream
    rw [isRequest]
    cases request with
    | started => exact ⟨_, requests_setRequest _ _ _⟩
    | ended | refused | failed => exact ⟨_, isRequest⟩

/-- 5.4.2: an error of a stream that the server does not keep. -/
theorem Serial.Agrees.failElsewhere {state : State hpack.Table} {serial : Serial hpack.Table}
    (agrees : serial.Agrees state) {stream : Nat}
    (absent : ∀ kept ∈ serial.streams, kept.stream ≠ stream) :
    serial.Agrees { state with client := state.client.failStream stream } := by
  have about := aboutStream_failStream state.client stream
  have without := about.without agrees.toAgreesWithout serial.streams
  rw [agrees.decoder] at without
  exact agrees.others rfl without absent about.elsewhere

end Wandler.H2
