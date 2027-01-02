/-
The rules of an HTTP/2 connection are made for a server that is behind.

A server reads the octets of the client some time after they have arrived. Until then it knows its
own side of the connection, and the client's side as it was. These theorems say that it can still
tell what it may send, and that it does not learn of requests that have not arrived.

* `Sends.stable`: what the server may send does not become less when a piece of the client
  arrives. So a frame that the server may send by what it has read, it may send.
* `Receives.after_send`, for an error: whether a piece of the client is a connection error does
  not depend on what the server has sent.
* `Receives.after_send`, otherwise: a piece that the server reads after it has sent something
  does to the client's side what it did when it arrived, and the request that it completes is the
  one that arrived, or none. It is none if the server has said in between that it does not answer
  the stream.

`Sends.stable_all` and `receiveAll_server` are the same for any number of pieces of the client
that the server has not read yet.

What is needed of a state is `State.Sound`: the server has acknowledged no more SETTINGS frames
than have arrived. Both relations keep it (`State.Sound.grows`, `Sends.sound`).
-/
module

public import Wandler.Http.H2.ConnectionFacts

@[expose] public section

namespace Wandler.H2

variable {Table : Type}

/-! ## What a piece of the client does to the client's side -/

/-- What of the client's side the server reads when it sends, after more pieces of the client: it
has only grown. Streams that were not idle are not idle, requests that had arrived have arrived, a
client that might wait for 100 Continue on a stream still might, the settings that had arrived are
there, and the windows, the content that has arrived and the PING frames are not fewer. -/
structure ClientSide.Grows (before after : ClientSide Table) : Prop where
  lastStream : before.lastStream ≤ after.lastStream
  requests : ∀ stream request, ¬ before.Idle stream → before.requests stream = some request →
    request.Arrived → after.requests stream = some request
  expecting : ∀ stream ∈ before.expecting, stream ∈ after.expecting
  settings : ∃ more, after.settings = before.settings ++ more
  credit : before.credit ≤ after.credit
  streamCredit : ∀ stream, before.streamCredit stream ≤ after.streamCredit stream
  received : ∀ stream, before.received stream ≤ after.received stream
  pings : ∀ data, before.pings.count data ≤ after.pings.count data
  early : ∀ stream ∈ before.early, stream ∈ after.early

theorem ClientSide.Grows.refl (client : ClientSide Table) : client.Grows client where
  lastStream := Nat.le_refl _
  requests _ _ _ isRequest _ := isRequest
  expecting _ isExpecting := isExpecting
  settings := ⟨[], (List.append_nil _).symm⟩
  credit := Nat.le_refl _
  streamCredit _ := Nat.le_refl _
  received _ := Nat.le_refl _
  pings _ := Nat.le_refl _
  early _ isEarly := isEarly

theorem ClientSide.Grows.not_idle {before after : ClientSide Table} (grows : before.Grows after)
    {stream : Nat} (opened : ¬ before.Idle stream) : ¬ after.Idle stream := by
  obtain ⟨client, below⟩ := not_idle_iff.1 opened
  exact not_idle_iff.2 ⟨client, fun above => below (Nat.lt_of_le_of_lt grows.lastStream above)⟩

theorem ClientSide.Grows.trans {first second third : ClientSide Table}
    (one : first.Grows second) (two : second.Grows third) : first.Grows third where
  lastStream := Nat.le_trans one.lastStream two.lastStream
  requests stream request opened isRequest arrived :=
    two.requests stream request (one.not_idle opened)
      (one.requests stream request opened isRequest arrived) arrived
  expecting stream isExpecting := two.expecting stream (one.expecting stream isExpecting)
  settings := by
    obtain ⟨more, isSecond⟩ := one.settings
    obtain ⟨more', isThird⟩ := two.settings
    exact ⟨more ++ more', by rw [isThird, isSecond, List.append_assoc]⟩
  credit := Nat.le_trans one.credit two.credit
  streamCredit stream := Nat.le_trans (one.streamCredit stream) (two.streamCredit stream)
  received stream := Nat.le_trans (one.received stream) (two.received stream)
  pings data := Nat.le_trans (one.pings data) (two.pings data)
  early stream isEarly := two.early stream (one.early stream isEarly)

/-- A step that changes the request of one stream, which had not arrived or was idle. -/
theorem ClientSide.Grows.setRequest {client after : ClientSide Table} {stream : Nat}
    {request : RequestState}
    (last : client.lastStream ≤ after.lastStream)
    (requests : after.requests =
      fun other => if other = stream then some request else client.requests other)
    (wasNot : ¬ client.Idle stream → ∀ before, client.requests stream = some before →
      ¬ before.Arrived)
    (settings : after.settings = client.settings) (credit : after.credit = client.credit)
    (streamCredit : after.streamCredit = client.streamCredit) (pings : after.pings = client.pings)
    (expecting : ∀ other ∈ client.expecting, other ∈ after.expecting :=
      by exact fun _ isExpecting => isExpecting)
    (received : ∀ other, client.received other ≤ after.received other :=
      by exact fun _ => Nat.le_refl _)
    (early : ∀ other ∈ client.early, other ∈ after.early :=
      by exact fun _ isEarly => isEarly) :
    client.Grows after where
  lastStream := last
  requests other found opened isFound arrived := by
    rw [congrFun requests other]
    by_cases here : other = stream
    · subst here
      exact absurd arrived (wasNot opened found isFound)
    · rw [ite_eq_right here]
      exact isFound
  expecting := expecting
  settings := ⟨[], by rw [settings, List.append_nil]⟩
  credit := Nat.le_of_eq credit.symm
  streamCredit other := Nat.le_of_eq (congrFun streamCredit other).symm
  received := received
  pings data := Nat.le_of_eq (congrArg (List.count data) pings).symm
  early := early

/-- Content that arrives lets what has arrived grow. -/
theorem ClientSide.takes_received (client : ClientSide Table) (stream length other : Nat) :
    client.received other ≤ (client.takes stream length).received other := by
  show client.received other ≤
    if other = 0 ∨ other = stream then client.received other + length else client.received other
  split
  · exact Nat.le_add_right _ _
  · exact Nat.le_refl _

theorem ClientSide.takes_grows (client : ClientSide Table) (stream length : Nat) :
    client.Grows (client.takes stream length) :=
  { ClientSide.Grows.refl client with received := client.takes_received stream length }

variable {limits : Limits} {hpack : Compression}

/-- A piece of the client lets the client's side grow. -/
theorem Receives.grows {state : State hpack.Table} {piece : Piece}
    {client : ClientSide hpack.Table} {arrived : Option (Nat × Except Refusal Request)}
    (receives : Receives limits hpack state piece (.next client arrived)) :
    state.client.Grows client := by
  have started : ∀ {stream : Nat} {fields : List Field} {content : Bytes},
      state.client.requests stream = some (.started fields content) →
      ¬ state.client.Idle stream → ∀ before, state.client.requests stream = some before →
        ¬ before.Arrived := fun isStarted _ before isBefore => by
    rw [isStarted] at isBefore
    cases isBefore
    exact id
  have idle : ∀ {stream : Nat}, state.client.lastStream < stream →
      ¬ state.client.Idle stream → ∀ before, state.client.requests stream = some before →
        ¬ before.Arrived := fun above opened => absurd (.inr above) opened
  cases receives with
  | opens started isBlock client above fits =>
    exact .setRequest (Nat.le_of_lt above) rfl (idle above) rfl rfl rfl rfl
      fun other isExpecting => by
        show other ∈ if _ then _ else _
        split
        · exact List.mem_cons_of_mem _ isExpecting
        · exact isExpecting
  | opensTooLong started isBlock client above long =>
    exact .setRequest (Nat.le_of_lt above) rfl (idle above) rfl rfl rfl rfl
      (early := fun _ isEarly => List.mem_cons_of_mem _ isEarly)
  | opensAndEnds started isBlock client above arrives =>
    exact .setRequest (Nat.le_of_lt above) rfl (idle above) rfl rfl rfl rfl
  | trailers isStarted isBlock notIdle isRequest arrives =>
    exact .setRequest (Nat.le_refl _) rfl (started isRequest) rfl rfl rfl rfl
  | secondHeaders isStarted isBlock notIdle isRequest =>
    exact .setRequest (Nat.le_refl _) rfl (started isRequest) rfl rfl rfl rfl
  | headersAfterEnd isStarted isBlock notIdle isRequest notStarted =>
    exact { ClientSide.Grows.refl state.client with }
  | dataDiscarded isStarted notIdle notStarted => exact state.client.takes_grows _ _
  | content isStarted notIdle isRequest fits =>
    exact .setRequest (Nat.le_refl _) rfl (started isRequest) rfl rfl rfl rfl
      (received := state.client.takes_received _ _)
  | contentTooLong isStarted notIdle isRequest long =>
    exact .setRequest (Nat.le_refl _) rfl (started isRequest) rfl rfl rfl rfl
      (received := state.client.takes_received _ _)
      (early := fun _ isEarly => List.mem_cons_of_mem _ isEarly)
  | lastContent isStarted notIdle isRequest arrives =>
    exact .setRequest (Nat.le_refl _) rfl (started isRequest) rfl rfl rfl rfl
      (received := state.client.takes_received _ _)
  | resetBeforeEnd isStarted notIdle isRequest =>
    exact .setRequest (Nat.le_refl _) rfl (started isRequest) rfl rfl rfl rfl
  | resetAfterEnd isStarted notIdle notStarted => exact .refl _
  | @settings settings next isOk =>
    exact { ClientSide.Grows.refl state.client with settings := ⟨[next], rfl⟩ }
  | settingsAck isStarted => exact .refl _
  | @ping data isStarted =>
    exact { ClientSide.Grows.refl state.client with
      pings := fun other => by
        show List.count other state.client.pings ≤ List.count other (state.client.pings ++ [data])
        rw [List.count_append]
        exact Nat.le_add_right _ _ }
  | pingAck isStarted => exact .refl _
  | goaway isStarted => exact .refl _
  | connectionWindow isStarted =>
    exact { ClientSide.Grows.refl state.client with credit := Nat.le_add_right _ _ }
  | @streamWindow stream increment isStarted notConnection notIdle =>
    exact { ClientSide.Grows.refl state.client with
      streamCredit := fun other => by
        show state.client.streamCredit other ≤
          if other = stream then state.client.streamCredit other + increment
          else state.client.streamCredit other
        split
        · exact Nat.le_add_right _ _
        · exact Nat.le_refl _ }
  | priority isStarted => exact .refl _
  | unknown isStarted => exact .refl _

/-! ## What the server may send does not become less -/

/-- The server has acknowledged no more SETTINGS frames than have arrived. It holds on every
connection: `Sends.settingsAck` acknowledges a frame that has arrived. -/
def State.Sound (state : State Table) : Prop :=
  state.server.acknowledged ≤ state.client.settings.length

theorem State.Sound.grows {state : State Table} {client : ClientSide Table}
    (sound : state.Sound) (grows : state.client.Grows client) :
    State.Sound { state with client } := by
  obtain ⟨more, isMore⟩ := grows.settings
  show state.server.acknowledged ≤ client.settings.length
  rw [isMore, List.length_append]
  exact Nat.le_trans sound (Nat.le_add_right _ _)

/-- The settings that bind the server are those that it has acknowledged, whatever arrives. -/
theorem State.peer_grows {state : State Table} {client : ClientSide Table}
    (sound : state.Sound) (grows : state.client.Grows client) :
    State.peer { state with client } = state.peer := by
  obtain ⟨more, isMore⟩ := grows.settings
  unfold State.peer
  show (match state.server.acknowledged with
    | 0 => ({} : Settings)
    | count + 1 => client.settings.getD count {}) = _
  cases acknowledged : state.server.acknowledged with
  | zero => rfl
  | succ count =>
    have inside : count < state.client.settings.length := by
      have := sound
      unfold State.Sound at this
      omega
    simp only [isMore, List.getD_eq_getElem?_getD, List.getElem?_append_left inside]

theorem State.Answers.grows {state : State Table} {client : ClientSide Table} {stream : Nat}
    {method : Bytes} (answers : state.Answers stream method)
    (grows : state.client.Grows client) : State.Answers { state with client } stream method := by
  obtain ⟨request, isRequest, arrived, isMethod⟩ := answers.arrived
  exact ⟨grows.not_idle answers.opened,
    ⟨request, grows.requests stream request answers.opened isRequest arrived, arrived, isMethod⟩,
    answers.heard⟩

theorem State.MayContinue.grows {state : State Table} {client : ClientSide Table} {stream : Nat}
    (may : state.MayContinue stream) (grows : state.client.Grows client) :
    State.MayContinue { state with client } stream :=
  ⟨grows.expecting stream may.expected, may.first, may.before, may.heard⟩

theorem State.Blameless.grows {state : State Table} {client : ClientSide Table} {stream : Nat}
    (blameless : state.Blameless stream) (notIdle : ¬ state.client.Idle stream)
    (grows : state.client.Grows client) : State.Blameless { state with client } stream := by
  rcases blameless with isEarly | ⟨request, isRequest, served⟩
  · exact .inl (grows.early _ isEarly)
  · exact .inr ⟨request, grows.requests stream request notIdle isRequest (by
      cases request with
      | ended => trivial
      | started | refused | failed => exact served.elim), served⟩

/-- What the server may send, it may send when the client's side has grown, and it does the same
to the server's side. -/
theorem Sends.of_grows {state : State hpack.Table} {client : ClientSide hpack.Table}
    {out : Piece} {server : ServerSide hpack.Table} {parts : List (Nat × Part)}
    (sound : state.Sound) (grows : state.client.Grows client)
    (sends : Sends hpack state out server parts) :
    Sends hpack { state with client } out server parts := by
  have peer := State.peer_grows sound grows
  have window : state.window ≤ State.window { state with client } := by
    have := grows.credit
    unfold State.window
    show (65535 : Int) + state.client.credit - state.server.sent ≤
      65535 + client.credit - state.server.sent
    omega
  have streamWindow : ∀ stream,
      state.streamWindow stream ≤ State.streamWindow { state with client } stream :=
    fun stream => by
    have := grows.streamCredit stream
    unfold State.streamWindow
    rw [peer]
    show (state.peer.initialWindowSize : Int) + state.client.streamCredit stream -
        state.server.streamSent stream ≤
      state.peer.initialWindowSize + client.streamCredit stream - state.server.streamSent stream
    omega
  cases sends with
  | settings allowed => exact .settings allowed
  | settingsAck started pending =>
    obtain ⟨more, isMore⟩ := grows.settings
    have same : client.settings.getD state.server.acknowledged {} =
        state.client.settings.getD state.server.acknowledged {} := by
      simp only [isMore, List.getD_eq_getElem?_getD, List.getElem?_append_left pending]
    have sends := Sends.settingsAck (hpack := hpack) (state := { state with client }) started (by
      show state.server.acknowledged < client.settings.length
      rw [isMore, List.length_append]
      exact Nat.lt_of_lt_of_le pending (Nat.le_add_right _ _))
    dsimp only at sends
    rwa [same] at sends
  | interim started may isBlock signals =>
    exact peer ▸ .interim started (may.grows grows) (peer ▸ isBlock) signals
  | responseHead started answers isNone isBlock signals isResponse =>
    exact peer ▸
      .responseHead started (answers.grows grows) isNone (peer ▸ isBlock) signals isResponse
  | responseWithoutContent started answers isNone isBlock signals isResponse =>
    exact peer ▸
      .responseWithoutContent started (answers.grows grows) isNone (peer ▸ isBlock) signals isResponse
  | content started answers isOpen fitsStream fits goesOn =>
    exact .content started (answers.grows grows) isOpen
      (Int.le_trans fitsStream (streamWindow _)) (Int.le_trans fits window) goesOn
  | lastContent started answers isOpen fits isResponse =>
    exact .lastContent started (answers.grows grows) isOpen
      (fits.imp (fun both => ⟨Int.le_trans both.1 (streamWindow _), Int.le_trans both.2 window⟩)
        id)
      isResponse
  | reset started notIdle notRefused noError =>
    exact .reset started (grows.not_idle notIdle) notRefused
      fun isNoError => ⟨(noError isNoError).1.grows notIdle grows, (noError isNoError).2⟩
  | pingAck started owed =>
    exact .pingAck started (Nat.lt_of_lt_of_le owed (grows.pings _))
  | goaway started notHigher notBelow => exact .goaway started notHigher notBelow
  | @windowUpdate stream increment started allowed small =>
    exact .windowUpdate started (allowed.imp id grows.not_idle) (by
      have := grows.received stream
      dsimp only
      omega)

/-- What the server may send does not become less when a piece of the client arrives: the server
may send the same piece, and it does the same to the server's side and shows the same parts. -/
theorem Sends.stable {state : State hpack.Table} {piece out : Piece}
    {client : ClientSide hpack.Table} {arrived : Option (Nat × Except Refusal Request)}
    {server : ServerSide hpack.Table} {parts : List (Nat × Part)}
    (sound : state.Sound) (receives : Receives limits hpack state piece (.next client arrived))
    (sends : Sends hpack state out server parts) :
    Sends hpack { state with client } out server parts :=
  sends.of_grows sound receives.grows

/-! ## What a piece of the client does, after the server has sent something -/

/-- The server only says of more streams that it does not answer them. -/
theorem Sends.ignores {state : State hpack.Table} {out : Piece} {server : ServerSide hpack.Table}
    {parts : List (Nat × Part)} (sends : Sends hpack state out server parts) (stream : Nat)
    (ignored : state.server.Ignores stream) : server.Ignores stream := by
  cases sends with
  | settings allowed => exact ignored
  | settingsAck started pending => exact ignored
  | interim started may isBlock signals => exact ignored
  | responseHead started answers isNone isBlock signals isResponse => exact ignored
  | responseWithoutContent started answers isNone isBlock signals isResponse => exact ignored
  | content started answers isOpen fitsStream fits goesOn => exact ignored
  | lastContent started answers isOpen fits isResponse => exact ignored
  | reset started notIdle notRefused => exact ignored.imp (List.mem_cons_of_mem _) id
  | pingAck started owed => exact ignored
  | @goaway lastStream code debug started notHigher notBelow =>
    rcases ignored with wasReset | ⟨last, isLast, below⟩
    · exact .inl wasReset
    · exact .inr ⟨lastStream, rfl, Nat.lt_of_le_of_lt (notHigher last isLast) below⟩
  | windowUpdate started allowed small => exact ignored

/-- A request that a server hears which ignores more streams is the same, or none. -/
theorem hears_of_ignores {before after : ServerSide Table}
    (ignores : ∀ stream, before.Ignores stream → after.Ignores stream) (stream : Nat)
    (request : Except Refusal Request) :
    after.hears stream request = before.hears stream request ∨
      after.hears stream request = none := by
  unfold ServerSide.hears
  by_cases now : after.Ignores stream
  · exact .inr (ite_eq_left now)
  · rw [ite_eq_right now, ite_eq_right fun was => now (ignores stream was)]
    exact .inl rfl

/-- A piece of the client does to the client's side what it does whatever the server's side is,
and a connection error is a connection error. The request that it completes is the same, or none,
if the other server's side ignores no fewer streams. -/
theorem Receives.with_server {state : State hpack.Table} {piece : Piece}
    {outcome : Outcome hpack.Table} (receives : Receives limits hpack state piece outcome)
    (server : ServerSide hpack.Table) :
    match (generalizing := false) outcome with
    | .error code => Receives limits hpack { state with server } piece (.error code)
    | .next client arrived =>
      ∃ arrived', Receives limits hpack { state with server } piece (.next client arrived') ∧
        ((∀ stream, state.server.Ignores stream → server.Ignores stream) →
          arrived' = arrived ∨ arrived' = none) := by
  cases receives with
  | noSettingsFirst notStarted notSettings => exact .noSettingsFirst notStarted notSettings
  | notDecoded started undecoded => exact .notDecoded started undecoded
  | headersOnServerStream started isBlock server =>
    exact .headersOnServerStream started isBlock server
  | headersOnSkipped started isBlock notIdle noRequest =>
    exact .headersOnSkipped started isBlock notIdle noRequest
  | opens started isBlock client above fits =>
    exact ⟨none, .opens started isBlock client above fits, fun _ => .inl rfl⟩
  | opensTooLong started isBlock client above long =>
    exact ⟨_, .opensTooLong started isBlock client above long,
      fun ignores => hears_of_ignores ignores _ _⟩
  | opensAndEnds started isBlock client above arrives =>
    exact ⟨_, .opensAndEnds started isBlock client above arrives,
      fun ignores => hears_of_ignores ignores _ _⟩
  | trailers started isBlock notIdle isRequest arrives =>
    exact ⟨_, .trailers started isBlock notIdle isRequest arrives,
      fun ignores => hears_of_ignores ignores _ _⟩
  | secondHeaders started isBlock notIdle isRequest =>
    exact ⟨_, .secondHeaders started isBlock notIdle isRequest,
      fun ignores => hears_of_ignores ignores _ _⟩
  | headersAfterEnd started isBlock notIdle isRequest notStarted =>
    exact ⟨none, .headersAfterEnd started isBlock notIdle isRequest notStarted, fun _ => .inl rfl⟩
  | dataOnIdle started idle => exact .dataOnIdle started idle
  | dataDiscarded started notIdle notStarted =>
    exact ⟨none, .dataDiscarded started notIdle notStarted, fun _ => .inl rfl⟩
  | content started notIdle isRequest fits =>
    exact ⟨none, .content started notIdle isRequest fits, fun _ => .inl rfl⟩
  | contentTooLong started notIdle isRequest long =>
    exact ⟨_, .contentTooLong started notIdle isRequest long,
      fun ignores => hears_of_ignores ignores _ _⟩
  | lastContent started notIdle isRequest arrives =>
    exact ⟨_, .lastContent started notIdle isRequest arrives,
      fun ignores => hears_of_ignores ignores _ _⟩
  | resetIdle started idle => exact .resetIdle started idle
  | resetBeforeEnd started notIdle isRequest =>
    exact ⟨none, .resetBeforeEnd started notIdle isRequest, fun _ => .inl rfl⟩
  | resetAfterEnd started notIdle notStarted =>
    exact ⟨none, .resetAfterEnd started notIdle notStarted, fun _ => .inl rfl⟩
  | badSettings isError => exact .badSettings isError
  | settings isOk => exact ⟨none, .settings isOk, fun _ => .inl rfl⟩
  | settingsAck started => exact ⟨none, .settingsAck started, fun _ => .inl rfl⟩
  | pushPromise started => exact .pushPromise started
  | ping started => exact ⟨none, .ping started, fun _ => .inl rfl⟩
  | pingAck started => exact ⟨none, .pingAck started, fun _ => .inl rfl⟩
  | goaway started => exact ⟨none, .goaway started, fun _ => .inl rfl⟩
  | connectionWindow started => exact ⟨none, .connectionWindow started, fun _ => .inl rfl⟩
  | windowOnIdle started notConnection idle => exact .windowOnIdle started notConnection idle
  | streamWindow started notConnection notIdle =>
    exact ⟨none, .streamWindow started notConnection notIdle, fun _ => .inl rfl⟩
  | priority started => exact ⟨none, .priority started, fun _ => .inl rfl⟩
  | unknown started => exact ⟨none, .unknown started, fun _ => .inl rfl⟩

/-- A piece of the client that the server reads after it has sent something. Whether the piece
is a connection error does not depend on what the server has sent. If it is none, the piece does
the same to the client's side, and the request that it completes is the one that arrived, or
none. -/
theorem Receives.after_send {state : State hpack.Table} {piece out : Piece}
    {outcome : Outcome hpack.Table} {server : ServerSide hpack.Table}
    {parts : List (Nat × Part)}
    (receives : Receives limits hpack state piece outcome)
    (sends : Sends hpack state out server parts) :
    match (generalizing := false) outcome with
    | .error code => Receives limits hpack { state with server } piece (.error code)
    | .next client arrived =>
      ∃ arrived', Receives limits hpack { state with server } piece (.next client arrived') ∧
        (arrived' = arrived ∨ arrived' = none) := by
  have moved := receives.with_server server
  cases outcome with
  | error code => exact moved
  | next client arrived =>
    obtain ⟨arrived', isReceived, same⟩ := moved
    exact ⟨arrived', isReceived, same sends.ignores⟩

/-! ## Pieces that the server has not read yet -/

/-- The client's side after pieces of the client, one after the other. A piece that is a
connection error does nothing, and neither do the pieces after it. -/
noncomputable def receiveAll (limits : Limits) (hpack : Compression) (state : State hpack.Table) :
    List Piece → ClientSide hpack.Table
  | [] => state.client
  | piece :: pieces =>
    match receive limits hpack state piece with
    | .next client _ => receiveAll limits hpack { state with client } pieces
    | .error _ => state.client

/-- Pieces of the client let the client's side grow. -/
theorem receiveAll_grows (pieces : List Piece) :
    ∀ state : State hpack.Table, (∀ piece ∈ pieces, piece.Proper) →
      state.client.Grows (receiveAll limits hpack state pieces) := by
  induction pieces with
  | nil => exact fun state _ => .refl _
  | cons piece pieces ih =>
    intro state proper
    have receives := receive_receives limits state (proper piece List.mem_cons_self)
    unfold receiveAll
    cases received : receive limits hpack state piece with
    | error code => exact .refl _
    | next client arrived =>
      rw [received] at receives
      exact receives.grows.trans (ih { state with client } fun other mem =>
        proper other (List.mem_cons_of_mem _ mem))

/-- What the server may send by what it has read of the client, it may send, whatever pieces of
the client have arrived that it has not read: it does the same to the server's side, and shows the
same parts. `state.client` is the client's side as far as the server has read, and `pieces` are
the pieces after that. -/
theorem Sends.stable_all {state : State hpack.Table} {pieces : List Piece} {out : Piece}
    {server : ServerSide hpack.Table} {parts : List (Nat × Part)}
    (sound : state.Sound) (proper : ∀ piece ∈ pieces, piece.Proper)
    (sends : Sends hpack state out server parts) :
    Sends hpack { state with client := receiveAll limits hpack state pieces } out server parts :=
  sends.of_grows sound (receiveAll_grows pieces state proper)

/-- What a piece of the client does to the client's side, or that it is a connection error, as a
function of the piece and the client's side: the server's side does not matter. -/
theorem receive_server (unique : hpack.Unique) (state : State hpack.Table)
    (server : ServerSide hpack.Table) {piece : Piece} (proper : piece.Proper) :
    match receive limits hpack state piece with
    | .error code => receive limits hpack { state with server } piece = .error code
    | .next client _ =>
      ∃ arrived, receive limits hpack { state with server } piece = .next client arrived := by
  have moved := (receive_receives limits state proper).with_server server
  cases received : receive limits hpack state piece with
  | error code =>
    rw [received] at moved
    exact (moved.eq_receive unique).symm
  | next client arrived =>
    rw [received] at moved
    obtain ⟨arrived', isReceived, -⟩ := moved
    exact ⟨arrived', (isReceived.eq_receive unique).symm⟩

/-- The client's side after pieces of the client does not depend on the server's side: on what
the server has sent before, between or after them. -/
theorem receiveAll_server (unique : hpack.Unique) (pieces : List Piece) :
    ∀ (state : State hpack.Table) (server : ServerSide hpack.Table),
      (∀ piece ∈ pieces, piece.Proper) →
      receiveAll limits hpack { state with server } pieces =
        receiveAll limits hpack state pieces := by
  induction pieces with
  | nil => exact fun _ _ _ => rfl
  | cons piece pieces ih =>
    intro state server proper
    have moved := receive_server (limits := limits) unique state server
      (proper piece List.mem_cons_self)
    unfold receiveAll
    cases received : receive limits hpack state piece with
    | error code =>
      rw [received] at moved
      rw [moved]
    | next client arrived =>
      rw [received] at moved
      obtain ⟨arrived', isReceived⟩ := moved
      rw [isReceived]
      exact ih { state with client } server fun other mem =>
        proper other (List.mem_cons_of_mem _ mem)

/-- What the server sends keeps `State.Sound`. -/
theorem Sends.sound {state : State hpack.Table} {out : Piece} {server : ServerSide hpack.Table}
    {parts : List (Nat × Part)} (sound : state.Sound)
    (sends : Sends hpack state out server parts) : State.Sound { state with server } := by
  cases sends with
  | settingsAck started pending => exact pending
  | _ => exact sound

end Wandler.H2
