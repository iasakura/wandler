/-
What is proved of the rules of an HTTP/2 connection.

For every state and every piece of the client, exactly one thing happens:

* `receive_receives`: some rule of `Receives` applies, to every piece that `assemble` gives.
* `Receives.unique`: all rules that apply give the same outcome, if the header compression reads a
  block in one way.

So the rules have no gap and do not contradict each other, and the requests that arrive on a
connection are a function of what the client and the server have sent. The function is `receive`.
It is defined with the axiom of choice, to state these theorems, and is no program.
-/
module

public import Wandler.Http.H2.Connection

@[expose] public section

namespace Wandler.H2

/-! ## A message is at most one request -/

/-- A list is cut in one way into a part where `p` holds and a part where it does not. -/
theorem split_unique {α : Type} (p : α → Bool) :
    ∀ {first first' rest rest' : List α}, first ++ rest = first' ++ rest' →
      (∀ x ∈ first, p x = true) → (∀ x ∈ rest, p x = false) →
      (∀ x ∈ first', p x = true) → (∀ x ∈ rest', p x = false) →
      first = first' ∧ rest = rest'
  | [], [], _, _, same, _, _, _, _ => ⟨rfl, same⟩
  | [], x :: first', rest, _, same, _, no, yes, _ => by
    have h1 := no x (by rw [List.nil_append] at same; rw [same]; exact List.mem_cons_self)
    have h2 := yes x List.mem_cons_self
    rw [h1] at h2
    cases h2
  | x :: first, [], _, rest', same, yes, _, _, no => by
    have h1 := no x (by rw [List.nil_append] at same; rw [← same]; exact List.mem_cons_self)
    have h2 := yes x List.mem_cons_self
    rw [h1] at h2
    cases h2
  | x :: first, y :: first', rest, rest', same, yes, no, yes', no' => by
    rw [List.cons_append, List.cons_append] at same
    obtain ⟨rfl, tails⟩ := List.cons.inj same
    obtain ⟨rfl, rfl⟩ := split_unique p tails (fun z h => yes z (List.mem_cons_of_mem _ h)) no
      (fun z h => yes' z (List.mem_cons_of_mem _ h)) no'
    exact ⟨rfl, rfl⟩

/-- The pseudo-header fields of a request, in the order of `IsRequestSection`. -/
def controlData (method scheme path : Bytes) (authority : Option Bytes) : List Field :=
  [⟨ascii ":method", method⟩, ⟨ascii ":scheme", scheme⟩, ⟨ascii ":path", path⟩] ++
    authority.toList.map (⟨ascii ":authority", ·⟩)

theorem mem_controlData {method scheme path : Bytes} {authority : Option Bytes} {field : Field} :
    field ∈ controlData method scheme path authority ↔
      field = ⟨ascii ":method", method⟩ ∨ field = ⟨ascii ":scheme", scheme⟩ ∨
        field = ⟨ascii ":path", path⟩ ∨
        authority = some field.value ∧ field.name = ascii ":authority" := by
  cases authority with
  | none => simp [controlData]
  | some value =>
    simp only [controlData, Option.toList_some, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false, Option.some.injEq]
    constructor
    · rintro (h | h | h | rfl)
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr ⟨rfl, rfl⟩))
    · rintro (h | h | h | ⟨rfl, name⟩)
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (by cases field; cases name; rfl)))

theorem controlData_isPseudo {method scheme path : Bytes} {authority : Option Bytes} :
    ∀ field ∈ controlData method scheme path authority, isPseudo field = true := by
  intro field h
  have first : ∀ name : Bytes, name.head? = some 0x3a → ∀ value, isPseudo ⟨name, value⟩ = true :=
    fun name h value => by simp [isPseudo, h]
  rcases mem_controlData.1 h with rfl | rfl | rfl | ⟨-, name⟩
  · exact first _ (by decide) _
  · exact first _ (by decide) _
  · exact first _ (by decide) _
  · cases field
    cases name
    exact first _ (by decide) _

/-- The pseudo-header fields say what the method, the path and the authority are. -/
theorem controlData_unique {method scheme path method' scheme' path' : Bytes}
    {authority authority' : Option Bytes}
    (same : (controlData method scheme path authority).Perm
      (controlData method' scheme' path' authority')) :
    method = method' ∧ path = path' ∧ authority = authority' := by
  have n3 : ascii ":method" ≠ ascii ":authority" := by decide
  have n6 : ascii ":path" ≠ ascii ":authority" := by decide
  have isMethod : method = method' := by
    have h : (⟨ascii ":method", method⟩ : Field) ∈ controlData method' scheme' path' authority' :=
      same.subset (mem_controlData.2 (.inl rfl))
    rcases mem_controlData.1 h with h | h | h | ⟨-, h⟩
    · cases h; rfl
    · cases h
    · cases h
    · exact absurd h n3
  have isPath : path = path' := by
    have h : (⟨ascii ":path", path⟩ : Field) ∈ controlData method' scheme' path' authority' :=
      same.subset (mem_controlData.2 (.inr (.inr (.inl rfl))))
    rcases mem_controlData.1 h with h | h | h | ⟨-, h⟩
    · cases h
    · cases h
    · cases h; rfl
    · exact absurd h n6
  refine ⟨isMethod, isPath, ?_⟩
  cases authority with
  | none =>
    cases authority' with
    | none => rfl
    | some value => have := same.length_eq; simp [controlData] at this
  | some value =>
    have h : (⟨ascii ":authority", value⟩ : Field) ∈
        controlData method' scheme' path' authority' :=
      same.subset (mem_controlData.2 (.inr (.inr (.inr ⟨rfl, rfl⟩))))
    rcases mem_controlData.1 h with h | h | h | ⟨h, -⟩
    · cases h
    · cases h
    · cases h
    · exact h.symm

theorem IsRequestSection.unique {fields regular regular' : List Field}
    {method path method' path' : Bytes} {authority authority' : Option Bytes}
    (h : IsRequestSection fields method path authority regular)
    (h' : IsRequestSection fields method' path' authority' regular') :
    method = method' ∧ path = path' ∧ authority = authority' ∧ regular = regular' := by
  obtain ⟨pseudo, scheme, split, isRegular, perm, -⟩ := h
  obtain ⟨pseudo', scheme', split', isRegular', perm', -⟩ := h'
  have isPseudo : ∀ field ∈ pseudo, isPseudo field = true := fun field h =>
    controlData_isPseudo field (perm.subset h)
  have isPseudo' : ∀ field ∈ pseudo', H2.isPseudo field = true := fun field h =>
    controlData_isPseudo field (perm'.subset h)
  obtain ⟨rfl, rfl⟩ := split_unique H2.isPseudo (split.symm.trans split') isPseudo isRegular
    isPseudo' isRegular'
  obtain ⟨rfl, rfl, rfl⟩ := controlData_unique (perm.symm.trans perm')
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Fields and content are at most one request. -/
theorem IsRequest.unique {fields : List Field} {content : Bytes} {request request' : Request}
    (h : IsRequest fields content request) (h' : IsRequest fields content request') :
    request = request' := by
  obtain ⟨isSection, -⟩ := h
  obtain ⟨isSection', -⟩ := h'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := isSection.unique isSection'
  rfl

open Classical in
/-- The request that fields and content are, if Wandler serves it, or the reason to refuse it. -/
noncomputable def arrival (limits : Limits) (fields : List Field) (content : Bytes) :
    Except Refusal Request :=
  if limits.head < Hpack.listSize fields then .error .headTooLong
  else if limits.body < content.length then .error .bodyTooLong
  else if h : ∃ request, IsRequest fields content request ∧ Supported limits fields request then
    .ok h.choose
  else .error .malformed

/-- The content of a request is its body. -/
theorem IsRequest.body_eq {fields : List Field} {content : Bytes} {request : Request}
    (h : IsRequest fields content request) : request.body = content := by
  cases h; rfl

theorem arrives_iff {limits : Limits} {fields : List Field} {content : Bytes}
    {request : Except Refusal Request} :
    Arrives limits fields content request ↔ request = arrival limits fields content := by
  unfold arrival
  constructor
  · intro arrives
    match request, arrives with
    | .ok request, arrives =>
      have h : ∃ request, IsRequest fields content request ∧ Supported limits fields request :=
        ⟨request, arrives⟩
      have body := arrives.2.body
      rw [arrives.1.body_eq] at body
      rw [ite_eq_right (Nat.not_lt.2 arrives.2.head), ite_eq_right (Nat.not_lt.2 body),
        dite_eq_left h, arrives.1.unique h.choose_spec.1]
    | .error .headTooLong, long =>
      have long : limits.head < Hpack.listSize fields := long
      rw [ite_eq_left long]
    | .error .bodyTooLong, ⟨fits, long⟩ =>
      rw [ite_eq_right (Nat.not_lt.2 fits), ite_eq_left long]
    | .error .malformed, ⟨fits, fitsBody, noRequest⟩ =>
      rw [ite_eq_right (Nat.not_lt.2 fits), ite_eq_right (Nat.not_lt.2 fitsBody),
        dite_eq_right fun ⟨request, h⟩ => noRequest request h]
  · rintro rfl
    split
    · next long => exact long
    · next fits =>
      split
      · next long => exact ⟨Nat.not_lt.1 fits, long⟩
      · next fitsBody =>
        split
        · next h => exact h.choose_spec
        · next h =>
          exact ⟨Nat.not_lt.1 fits, Nat.not_lt.1 fitsBody, fun request both => h ⟨request, both⟩⟩

/-! ## A block is read in at most one way -/

/-- The header compression reads a block in at most one way. -/
def Compression.Unique (hpack : Compression) : Prop :=
  ∀ {limit : Nat} {before after after' : hpack.Table} {block : Bytes} {fields fields' : List Field},
    hpack.IsFieldBlock limit before block fields after →
    hpack.IsFieldBlock limit before block fields' after' → fields = fields' ∧ after = after'

open Classical in
/-- The fields of a block of the client, and the table after it. -/
noncomputable def decode (hpack : Compression) (table : hpack.Table) (block : Bytes) :
    Option (List Field × hpack.Table) :=
  if h : ∃ result : List Field × hpack.Table,
      hpack.IsFieldBlock serverSettings.headerTableSize table block result.1 result.2 then
    some h.choose
  else none

variable {limits : Limits} {hpack : Compression}

theorem isFieldBlock_of_decode {table after : hpack.Table} {block : Bytes} {fields : List Field}
    (h : decode hpack table block = some (fields, after)) :
    hpack.IsFieldBlock serverSettings.headerTableSize table block fields after := by
  unfold decode at h
  split at h
  · next found =>
    have spec := found.choose_spec
    rw [Option.some.inj h] at spec
    exact spec
  · cases h

theorem decode_eq_some (unique : hpack.Unique) {table after : hpack.Table} {block : Bytes}
    {fields : List Field}
    (h : hpack.IsFieldBlock serverSettings.headerTableSize table block fields after) :
    decode hpack table block = some (fields, after) := by
  have found : ∃ result : List Field × hpack.Table,
      hpack.IsFieldBlock serverSettings.headerTableSize table block result.1 result.2 :=
    ⟨(fields, after), h⟩
  unfold decode
  rw [dite_eq_left found]
  obtain ⟨sameFields, sameTable⟩ := unique found.choose_spec h
  exact congrArg some (Prod.ext sameFields sameTable)

theorem decode_eq_none {table : hpack.Table} {block : Bytes} :
    decode hpack table block = none ↔
      ∀ fields after,
        ¬ hpack.IsFieldBlock serverSettings.headerTableSize table block fields after := by
  unfold decode
  constructor
  · intro h fields after isBlock
    rw [dite_eq_left ⟨(fields, after), isBlock⟩] at h
    cases h
  · intro none
    rw [dite_eq_right fun ⟨result, isBlock⟩ => none result.1 result.2 isBlock]

/-! ## What a piece of the client does, as a function -/

/-- What a field block does. -/
noncomputable def receiveBlock (limits : Limits) (hpack : Compression) (state : State hpack.Table)
    (stream : Nat) (endStream : Bool) (block : Bytes) : Outcome hpack.Table :=
  match decode hpack state.client.decoder block with
  | none => .error .compressionError
  | some (fields, decoder) =>
    if ¬ byClient stream then .error .protocolError
    else if state.client.lastStream < stream then
      if endStream = true then
        .next
          ({ state.client with decoder, lastStream := stream }.setRequest stream
            (.arrived (arrival limits fields [])))
          (state.server.hears stream (arrival limits fields []))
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
              (.arrived (withTrailer limits fields (arrival limits requestFields content))))
            (state.server.hears stream
              (withTrailer limits fields (arrival limits requestFields content)))
        else
          .next ({ state.client with decoder }.setRequest stream .refused)
            (state.server.hears stream (.error .malformed))
      | some _ => .next { state.client with decoder } none

variable {Table : Type}

/-- What a DATA frame does. -/
noncomputable def receiveData (limits : Limits) (state : State Table) (stream : Nat)
    (endStream : Bool) (data : Bytes) (length : Nat) : Outcome Table :=
  if state.client.Idle stream then .error .protocolError
  else
    match state.client.requests stream with
    | some (.started fields content) =>
      if endStream = true then
        .next
          ((state.client.takes stream length).setRequest stream
            (.arrived (arrival limits fields (content ++ data))))
          (state.server.hears stream (arrival limits fields (content ++ data)))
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

/-- What a RST_STREAM frame does. -/
def receiveReset (state : State Table) (stream : Nat) : Outcome Table :=
  if state.client.Idle stream then .error .protocolError
  else
    match state.client.requests stream with
    | some (.started _ _) => .next (state.client.setRequest stream .failed) none
    | _ => .next state.client none

/-- What a SETTINGS frame does. -/
def receiveSettings (state : State Table) (settings : List (Nat × Nat)) : Outcome Table :=
  match (state.client.settings.getLastD {}).setAll settings with
  | .error code => .error code
  | .ok next =>
    .next { state.client with started := true, settings := state.client.settings ++ [next] } none

/-- What a WINDOW_UPDATE frame does. -/
def receiveWindowUpdate (state : State Table) (stream increment : Nat) : Outcome Table :=
  if stream = 0 then .next { state.client with credit := state.client.credit + increment } none
  else if state.client.Idle stream then .error .protocolError
  else
    .next
      { state.client with
        streamCredit := fun other =>
          if other = stream then state.client.streamCredit other + increment
          else state.client.streamCredit other }
      none

/-- What a frame that is a piece does. HEADERS and CONTINUATION frames are never pieces
(`assemble`), so what stands for them here does not matter. -/
noncomputable def receiveFrame (limits : Limits) (state : State Table) : Frame → Outcome Table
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

/-- The piece is a SETTINGS frame. -/
def Piece.isSettings : Piece → Bool
  | .frame (.settings _) => true
  | _ => false

instance (piece : Piece) : Decidable (∀ settings, piece ≠ .frame (.settings settings)) :=
  decidable_of_iff (piece.isSettings = false) (by
    cases piece with
    | block => simp [Piece.isSettings]
    | frame frame => cases frame <;> simp [Piece.isSettings])

/-- What a piece of the client does. -/
noncomputable def receive (limits : Limits) (hpack : Compression) (state : State hpack.Table)
    (piece : Piece) : Outcome hpack.Table :=
  if state.client.started = false ∧ ∀ settings, piece ≠ .frame (.settings settings) then
    .error .protocolError
  else
    match piece with
    | .block stream endStream block => receiveBlock limits hpack state stream endStream block
    | .frame frame => receiveFrame limits state frame

/-! ## Some rule applies -/

/-- The pieces that `assemble` gives: a HEADERS frame and a CONTINUATION frame are parts of a field
block, and never pieces. -/
def Piece.Proper : Piece → Prop
  | .frame (.headers ..) => False
  | .frame (.continuation ..) => False
  | _ => True

theorem assemble_proper {unfinished next : Option Unfinished} {frame : Frame} {piece : Piece}
    (h : assemble unfinished frame = .ok (next, some piece)) : piece.Proper := by
  unfold assemble at h
  split at h
  · cases h; trivial
  · cases h
  · cases h
  · next notHeaders notMore notContinuation =>
    cases h
    cases frame with
    | headers stream endStream endHeaders priority fragment padding =>
      cases endHeaders
      · exact (notMore stream endStream priority fragment padding rfl).elim
      · exact (notHeaders stream endStream priority fragment padding rfl).elim
    | continuation stream endHeaders fragment =>
      exact (notContinuation stream endHeaders fragment rfl).elim
    | _ => trivial
  · split at h
    · split at h
      · cases h; trivial
      · cases h
    · cases h
  · cases h

theorem not_idle_iff {client : ClientSide Table} {stream : Nat} :
    ¬ client.Idle stream ↔ byClient stream ∧ ¬ client.lastStream < stream := by
  unfold ClientSide.Idle
  constructor
  · intro notIdle
    exact ⟨Decidable.byContradiction fun server => notIdle (.inl server),
      fun above => notIdle (.inr above)⟩
  · rintro ⟨client, below⟩ (server | above)
    · exact server client
    · exact below above

theorem receiveBlock_receives {state : State hpack.Table} (started : state.client.started = true)
    (stream : Nat) (endStream : Bool) (block : Bytes) :
    Receives limits hpack state (.block stream endStream block)
      (receiveBlock limits hpack state stream endStream block) := by
  unfold receiveBlock
  split
  · next undecoded => exact .notDecoded started (decode_eq_none.1 undecoded)
  · next fields decoder decoded =>
    have isBlock := isFieldBlock_of_decode decoded
    by_cases client : byClient stream
    · rw [ite_eq_right (not_not_intro client)]
      by_cases above : state.client.lastStream < stream
      · rw [ite_eq_left above]
        cases endStream with
        | true => exact .opensAndEnds started isBlock client above (arrives_iff.2 rfl)
        | false =>
          by_cases long : limits.head < Hpack.listSize fields
          · simp only [Bool.false_eq_true, ↓reduceIte, long]
            exact .opensTooLong started isBlock client above long
          · simp only [Bool.false_eq_true, ↓reduceIte, long]
            exact .opens started isBlock client above (Nat.not_lt.1 long)
      · rw [ite_eq_right above]
        have notIdle : ¬ state.client.Idle stream := not_idle_iff.2 ⟨client, above⟩
        cases isRequest : state.client.requests stream with
        | none => exact .headersOnSkipped started isBlock notIdle isRequest
        | some request =>
          cases request with
          | started requestFields content =>
            cases endStream with
            | true =>
              exact .trailers started isBlock notIdle isRequest (arrives_iff.2 rfl)
            | false => exact .secondHeaders started isBlock notIdle isRequest
          | ended method => exact .headersAfterEnd started isBlock notIdle isRequest nofun
          | refused => exact .headersAfterEnd started isBlock notIdle isRequest nofun
          | failed => exact .headersAfterEnd started isBlock notIdle isRequest nofun
    · rw [ite_eq_left client]
      exact .headersOnServerStream started isBlock client

theorem receiveData_receives {state : State hpack.Table} (started : state.client.started = true)
    (stream : Nat) (endStream : Bool) (data : Bytes) (padding : Option Bytes) :
    Receives limits hpack state (.frame (.data stream endStream data padding))
      (receiveData limits state stream endStream data (dataLength data padding)) := by
  unfold receiveData
  by_cases idle : state.client.Idle stream
  · rw [ite_eq_left idle]
    exact .dataOnIdle started idle
  · rw [ite_eq_right idle]
    cases isRequest : state.client.requests stream with
    | none =>
      exact .dataDiscarded started idle fun _ _ same => by rw [isRequest] at same; cases same
    | some request =>
      cases request with
      | started fields content =>
        cases endStream with
        | true => exact .lastContent started idle isRequest (arrives_iff.2 rfl)
        | false =>
          by_cases long : limits.body < (content ++ data).length
          · simp only [Bool.false_eq_true, ↓reduceIte, long]
            exact .contentTooLong started idle isRequest long
          · simp only [Bool.false_eq_true, ↓reduceIte, long]
            exact .content started idle isRequest (Nat.not_lt.1 long)
      | ended method =>
        exact .dataDiscarded started idle fun _ _ same => by rw [isRequest] at same; cases same
      | refused =>
        exact .dataDiscarded started idle fun _ _ same => by rw [isRequest] at same; cases same
      | failed =>
        exact .dataDiscarded started idle fun _ _ same => by rw [isRequest] at same; cases same

theorem receiveReset_receives {state : State hpack.Table} (started : state.client.started = true)
    (stream code : Nat) :
    Receives limits hpack state (.frame (.rstStream stream code)) (receiveReset state stream) := by
  unfold receiveReset
  by_cases idle : state.client.Idle stream
  · rw [ite_eq_left idle]
    exact .resetIdle started idle
  · rw [ite_eq_right idle]
    cases isRequest : state.client.requests stream with
    | none =>
      exact .resetAfterEnd started idle fun _ _ same => by rw [isRequest] at same; cases same
    | some request =>
      cases request with
      | started fields content => exact .resetBeforeEnd started idle isRequest
      | ended method =>
        exact .resetAfterEnd started idle fun _ _ same => by rw [isRequest] at same; cases same
      | refused =>
        exact .resetAfterEnd started idle fun _ _ same => by rw [isRequest] at same; cases same
      | failed =>
        exact .resetAfterEnd started idle fun _ _ same => by rw [isRequest] at same; cases same

theorem receiveSettings_receives (state : State hpack.Table) (settings : List (Nat × Nat)) :
    Receives limits hpack state (.frame (.settings settings)) (receiveSettings state settings) := by
  unfold receiveSettings
  split
  · next code isError => exact .badSettings isError
  · next next isOk => exact .settings isOk

theorem receiveWindowUpdate_receives {state : State hpack.Table}
    (started : state.client.started = true) (stream increment : Nat) :
    Receives limits hpack state (.frame (.windowUpdate stream increment))
      (receiveWindowUpdate state stream increment) := by
  unfold receiveWindowUpdate
  by_cases connection : stream = 0
  · subst connection
    rw [ite_eq_left rfl]
    exact .connectionWindow started
  · rw [ite_eq_right connection]
    by_cases idle : state.client.Idle stream
    · rw [ite_eq_left idle]
      exact .windowOnIdle started connection idle
    · rw [ite_eq_right idle]
      exact .streamWindow started connection idle

/-- Some rule applies to every piece that `assemble` gives, in every state. -/
theorem receive_receives (limits : Limits) (state : State hpack.Table) {piece : Piece}
    (proper : piece.Proper) :
    Receives limits hpack state piece (receive limits hpack state piece) := by
  unfold receive
  split
  · next first => exact .noSettingsFirst first.1 first.2
  · next notFirst =>
    have started : (∀ settings, piece ≠ .frame (.settings settings)) →
        state.client.started = true := fun notSettings => by
      cases isStarted : state.client.started with
      | true => rfl
      | false => exact absurd ⟨isStarted, notSettings⟩ notFirst
    cases piece with
    | block stream endStream block =>
      exact receiveBlock_receives (started fun _ h => by cases h) stream endStream block
    | frame frame =>
      cases frame with
      | data stream endStream data padding =>
        exact receiveData_receives (started fun _ h => by cases h) stream endStream data padding
      | headers => exact proper.elim
      | priority stream priority => exact .priority (started fun _ h => by cases h)
      | rstStream stream code => exact receiveReset_receives (started fun _ h => by cases h) _ _
      | settings settings => exact receiveSettings_receives state settings
      | settingsAck => exact .settingsAck (started fun _ h => by cases h)
      | pushPromise => exact .pushPromise (started fun _ h => by cases h)
      | ping ack data =>
        have isStarted := started fun _ h => by cases h
        cases ack with
        | true => exact .pingAck isStarted
        | false => exact .ping isStarted
      | goaway => exact .goaway (started fun _ h => by cases h)
      | windowUpdate stream increment =>
        exact receiveWindowUpdate_receives (started fun _ h => by cases h) stream increment
      | continuation => exact proper.elim
      | unknown => exact .unknown (started fun _ h => by cases h)

/-! ## All rules that apply give the same -/

theorem receive_started {state : State hpack.Table} (started : state.client.started = true)
    (piece : Piece) :
    receive limits hpack state piece =
      match piece with
      | .block stream endStream block => receiveBlock limits hpack state stream endStream block
      | .frame frame => receiveFrame limits state frame := by
  unfold receive
  rw [ite_eq_right fun first => by rw [started] at first; exact absurd first.1 (by decide)]

theorem receive_settings (state : State hpack.Table) (settings : List (Nat × Nat)) :
    receive limits hpack state (.frame (.settings settings)) = receiveSettings state settings := by
  unfold receive
  rw [ite_eq_right fun first => first.2 settings rfl]
  rfl

/-- What a rule says is what the function computes. -/
theorem Receives.eq_receive (unique : hpack.Unique) {state : State hpack.Table} {piece : Piece}
    {outcome : Outcome hpack.Table} (h : Receives limits hpack state piece outcome) :
    outcome = receive limits hpack state piece := by
  cases h with
  | noSettingsFirst notStarted notSettings =>
    unfold receive
    rw [ite_eq_left ⟨notStarted, notSettings⟩]
  | notDecoded started undecoded =>
    simp only [receive_started started, receiveBlock, decode_eq_none.2 undecoded]
  | headersOnServerStream started isBlock server =>
    simp only [receive_started started, receiveBlock, decode_eq_some unique isBlock]
    rw [ite_eq_left server]
  | headersOnSkipped started isBlock notIdle noRequest =>
    obtain ⟨client, below⟩ := not_idle_iff.1 notIdle
    simp only [receive_started started, receiveBlock, decode_eq_some unique isBlock]
    rw [ite_eq_right (not_not_intro client), ite_eq_right below]
    simp only [noRequest]
  | opens started isBlock client above fits =>
    simp only [receive_started started, receiveBlock, decode_eq_some unique isBlock]
    rw [ite_eq_right (not_not_intro client), ite_eq_left above]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.not_lt.2 fits]
  | opensTooLong started isBlock client above long =>
    simp only [receive_started started, receiveBlock, decode_eq_some unique isBlock]
    rw [ite_eq_right (not_not_intro client), ite_eq_left above]
    simp only [Bool.false_eq_true, ↓reduceIte, long]
  | opensAndEnds started isBlock client above arrives =>
    cases arrives_iff.1 arrives
    simp only [receive_started started, receiveBlock, decode_eq_some unique isBlock]
    rw [ite_eq_right (not_not_intro client), ite_eq_left above]
    simp only [↓reduceIte]
  | trailers started isBlock notIdle isStarted arrives =>
    obtain ⟨client, below⟩ := not_idle_iff.1 notIdle
    cases arrives_iff.1 arrives
    simp only [receive_started started, receiveBlock, decode_eq_some unique isBlock]
    rw [ite_eq_right (not_not_intro client), ite_eq_right below]
    simp only [isStarted, ↓reduceIte]
  | secondHeaders started isBlock notIdle isStarted =>
    obtain ⟨client, below⟩ := not_idle_iff.1 notIdle
    simp only [receive_started started, receiveBlock, decode_eq_some unique isBlock]
    rw [ite_eq_right (not_not_intro client), ite_eq_right below]
    simp only [isStarted, Bool.false_eq_true, ↓reduceIte]
  | @headersAfterEnd stream endStream block fields decoder request started isBlock notIdle
      isRequest notStarted =>
    obtain ⟨client, below⟩ := not_idle_iff.1 notIdle
    simp only [receive_started started, receiveBlock, decode_eq_some unique isBlock]
    rw [ite_eq_right (not_not_intro client), ite_eq_right below]
    cases request with
    | started requestFields content => exact absurd rfl (notStarted requestFields content)
    | ended method => simp only [isRequest]
    | refused => simp only [isRequest]
    | failed => simp only [isRequest]
  | dataOnIdle started idle =>
    simp only [receive_started started, receiveFrame, receiveData]
    rw [ite_eq_left idle]
  | @dataDiscarded stream endStream data padding started notIdle notStarted =>
    simp only [receive_started started, receiveFrame, receiveData]
    rw [ite_eq_right notIdle]
  | content started notIdle isStarted fits =>
    simp only [receive_started started, receiveFrame, receiveData]
    rw [ite_eq_right notIdle]
    simp only [isStarted, Bool.false_eq_true, ↓reduceIte, Nat.not_lt.2 fits]
  | contentTooLong started notIdle isStarted long =>
    simp only [receive_started started, receiveFrame, receiveData]
    rw [ite_eq_right notIdle]
    simp only [isStarted, Bool.false_eq_true, ↓reduceIte, long]
  | lastContent started notIdle isStarted arrives =>
    cases arrives_iff.1 arrives
    simp only [receive_started started, receiveFrame, receiveData]
    rw [ite_eq_right notIdle]
    simp only [isStarted, ↓reduceIte]
  | resetIdle started idle =>
    simp only [receive_started started, receiveFrame, receiveReset]
    rw [ite_eq_left idle]
  | resetBeforeEnd started notIdle isStarted =>
    simp only [receive_started started, receiveFrame, receiveReset]
    rw [ite_eq_right notIdle]
    simp only [isStarted]
  | @resetAfterEnd stream code started notIdle notStarted =>
    simp only [receive_started started, receiveFrame, receiveReset]
    rw [ite_eq_right notIdle]
  | badSettings isError =>
    simp only [receive_settings, receiveSettings, isError]
  | settings isOk =>
    simp only [receive_settings, receiveSettings, isOk]
  | settingsAck started => simp only [receive_started started, receiveFrame]
  | pushPromise started => simp only [receive_started started, receiveFrame]
  | ping started =>
    simp only [receive_started started, receiveFrame, Bool.false_eq_true, ↓reduceIte]
  | pingAck started => simp only [receive_started started, receiveFrame, ↓reduceIte]
  | goaway started => simp only [receive_started started, receiveFrame]
  | connectionWindow started =>
    simp only [receive_started started, receiveFrame, receiveWindowUpdate, ↓reduceIte]
  | windowOnIdle started notConnection idle =>
    simp only [receive_started started, receiveFrame, receiveWindowUpdate]
    rw [ite_eq_right notConnection, ite_eq_left idle]
  | streamWindow started notConnection notIdle =>
    simp only [receive_started started, receiveFrame, receiveWindowUpdate]
    rw [ite_eq_right notConnection, ite_eq_right notIdle]
  | priority started => simp only [receive_started started, receiveFrame]
  | unknown started => simp only [receive_started started, receiveFrame]

/-- The function computes the relation, for the pieces that `assemble` gives. -/
theorem receives_iff (unique : hpack.Unique) {state : State hpack.Table} {piece : Piece}
    (proper : piece.Proper) {outcome : Outcome hpack.Table} :
    Receives limits hpack state piece outcome ↔ outcome = receive limits hpack state piece :=
  ⟨Receives.eq_receive unique, fun same => same ▸ receive_receives limits state proper⟩

/-- All rules that apply to a piece give the same outcome. -/
theorem Receives.unique (unique : hpack.Unique) {state : State hpack.Table} {piece : Piece}
    {outcome outcome' : Outcome hpack.Table} (h : Receives limits hpack state piece outcome)
    (h' : Receives limits hpack state piece outcome') : outcome = outcome' :=
  (h.eq_receive unique).trans (h'.eq_receive unique).symm

/-! ## What the server may send is determined -/

/-- Fields and content are at most one response. -/
theorem IsResponse.unique {method : Bytes} {fields : List Field} {content : Bytes}
    {response response' : Response}
    (h : IsResponse method fields content response)
    (h' : IsResponse method fields content response') : response = response' := by
  obtain ⟨⟨code, isFields, -, isStatus, -⟩, -⟩ := h
  obtain ⟨⟨code', isFields', -, isStatus', -⟩, -⟩ := h'
  rw [isFields] at isFields'
  cases isFields'
  rw [isStatus] at isStatus'
  cases isStatus'
  rfl

/-- The status and the fields of a response do not depend on its content. -/
theorem IsResponse.head_unique {method : Bytes} {fields : List Field} {content content' : Bytes}
    {response response' : Response}
    (h : IsResponse method fields content response)
    (h' : IsResponse method fields content' response') :
    response.status = response'.status ∧ response.fields = response'.fields := by
  obtain ⟨⟨code, isFields, -, isStatus, -⟩, -⟩ := h
  obtain ⟨⟨code', isFields', -, isStatus', -⟩, -⟩ := h'
  rw [isFields] at isFields'
  cases isFields'
  rw [isStatus] at isStatus'
  cases isStatus'
  exact ⟨rfl, rfl⟩

/-- 100 Continue is no answer: a response has a final status. -/
theorem IsResponse.not_continue {method content : Bytes} {response : Response} :
    ¬ IsResponse method continueSection content response := by
  rintro ⟨⟨code, isFields, -, isStatus, -⟩, final, -⟩
  cases isFields
  have hundred : Bytes.toNat? (ascii "100") = some 100 := by decide
  rw [hundred] at isStatus
  cases isStatus
  exact absurd final (by decide)

/-- The method of the request that the server answers on a stream. -/
theorem State.Answers.method_unique {state : State hpack.Table} {stream : Nat}
    {method method' : Bytes} (h : state.Answers stream method)
    (h' : state.Answers stream method') : method = method' := by
  obtain ⟨request, isRequest, -, isMethod⟩ := h.arrived
  obtain ⟨request', isRequest', -, isMethod'⟩ := h'.arrived
  rw [isRequest] at isRequest'
  cases isRequest'
  exact isMethod.symm.trans isMethod'

/-- All rules of `Sends` that apply to a piece give the same server's side and the same parts. -/
theorem Sends.unique (unique : hpack.Unique) {state : State hpack.Table} {piece : Piece}
    {server server' : ServerSide hpack.Table} {parts parts' : List (Nat × Part)}
    (h : Sends hpack state piece server parts) (h' : Sends hpack state piece server' parts') :
    server = server' ∧ parts = parts' := by
  cases h with
  | settings allowed => cases h'; exact ⟨rfl, rfl⟩
  | settingsAck started pending => cases h'; exact ⟨rfl, rfl⟩
  | interim started may isBlock signals =>
    cases h' with
    | interim started' may' isBlock' signals' =>
      obtain ⟨-, rfl⟩ := unique isBlock isBlock'
      exact ⟨rfl, rfl⟩
    | responseHead started' answers' isNone' isBlock' signals' isResponse' =>
      cases (unique isBlock isBlock').1
      exact (isResponse'.not_continue).elim
  | responseHead started answers isNone isBlock signals isResponse =>
    cases h' with
    | interim started' may' isBlock' signals' =>
      cases (unique isBlock isBlock').1
      exact (isResponse.not_continue).elim
    | responseHead started' answers' isNone' isBlock' signals' isResponse' =>
      obtain ⟨rfl, rfl⟩ := unique isBlock isBlock'
      cases answers.method_unique answers'
      obtain ⟨sameStatus, sameFields⟩ := isResponse.head_unique isResponse'
      rw [sameStatus, sameFields]
      exact ⟨rfl, rfl⟩
  | responseWithoutContent started answers isNone isBlock signals isResponse =>
    cases h' with
    | responseWithoutContent started' answers' isNone' isBlock' signals' isResponse' =>
      obtain ⟨rfl, rfl⟩ := unique isBlock isBlock'
      cases answers.method_unique answers'
      cases isResponse.unique isResponse'
      exact ⟨rfl, rfl⟩
  | content started answers isOpen fitsStream fits goesOn =>
    cases h' with
    | content started' answers' isOpen' fitsStream' fits' goesOn' =>
      rw [isOpen] at isOpen'
      cases isOpen'
      exact ⟨rfl, rfl⟩
  | lastContent started answers isOpen fits isResponse =>
    cases h' with
    | lastContent started' answers' isOpen' fits' isResponse' =>
      rw [isOpen] at isOpen'
      cases isOpen'
      cases answers.method_unique answers'
      cases isResponse.unique isResponse'
      exact ⟨rfl, rfl⟩
  | reset started notIdle notRefused => cases h'; exact ⟨rfl, rfl⟩
  | pingAck started owed => cases h'; exact ⟨rfl, rfl⟩
  | goaway started notHigher notBelow => cases h'; exact ⟨rfl, rfl⟩
  | windowUpdate started allowed small => cases h'; exact ⟨rfl, rfl⟩

end Wandler.H2
