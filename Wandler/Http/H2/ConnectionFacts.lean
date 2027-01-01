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
/-- The request that fields and content are, if Wandler serves it. -/
noncomputable def arrival (fields : List Field) (content : Bytes) : Option Request :=
  if h : ∃ request, IsRequest fields content request ∧ Supported request then some h.choose
  else none

theorem arrives_iff {fields : List Field} {content : Bytes} {request : Option Request} :
    Arrives fields content request ↔ request = arrival fields content := by
  unfold arrival
  constructor
  · intro arrives
    cases request with
    | none => rw [dite_eq_right fun ⟨request, h⟩ => arrives request h]
    | some request =>
      have h : ∃ request, IsRequest fields content request ∧ Supported request := ⟨request, arrives⟩
      rw [dite_eq_left h, arrives.1.unique h.choose_spec.1]
  · rintro rfl
    split
    · next h => exact h.choose_spec
    · next h => exact fun request both => h ⟨request, both⟩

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

variable {hpack : Compression}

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

open Classical in
/-- What a field block does. -/
noncomputable def receiveBlock (hpack : Compression) (state : State hpack.Table) (stream : Nat)
    (endStream : Bool) (block : Bytes) : Outcome hpack.Table :=
  match decode hpack state.decoder block with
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
                (some ⟨.arrived (arrival fields []), .none, state.client.initialWindowSize⟩))
              (some (stream, arrival fields []))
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
                  .arrived (if IsTrailerSection fields then arrival requestFields content
                    else none) }.closedIfEnded)
            (some (stream, if IsTrailerSection fields then arrival requestFields content else none))
        else
          .next
            ({ state with decoder }.setStream stream (some { found with request := .refused }))
            (some (stream, none))
      | _ => .next { state with decoder } none

variable {Table : Type}

open Classical in
/-- What a DATA frame does. -/
noncomputable def receiveData (state : State Table) (stream : Nat) (endStream : Bool)
    (data : Bytes) : Outcome Table :=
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
                request := .arrived (arrival fields (content ++ data)) }.closedIfEnded)
            (some (stream, arrival fields (content ++ data)))
        else
          .next
            (state.setStream stream
              (some { found with request := .started fields (content ++ data) }))
            none
      | _ => .next state none

open Classical in
/-- What a SETTINGS frame does. -/
noncomputable def receiveSettings (state : State Table) (settings : List (Nat × Nat)) :
    Outcome Table :=
  match state.client.setAll settings with
  | .error code => .error code
  | .ok client =>
    if ∃ identifier stream, state.streams identifier = some stream ∧
        maxWindow <
          stream.window + ((client.initialWindowSize : Int) - state.client.initialWindowSize) then
      .error .flowControlError
    else
      .next
        ({ state with
            clientStarted := true, client,
            unacknowledged := state.unacknowledged ++ [client.headerTableSize] }.adjustWindows
          ((client.initialWindowSize : Int) - state.client.initialWindowSize))
        none

open Classical in
/-- What a WINDOW_UPDATE frame does. -/
noncomputable def receiveWindowUpdate (state : State Table) (stream increment : Nat) :
    Outcome Table :=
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

open Classical in
/-- What a frame that is a piece does. HEADERS and CONTINUATION frames are never pieces
(`assemble`), so what stands for them here does not matter. -/
noncomputable def receiveFrame (state : State Table) : Frame → Outcome Table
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

open Classical in
/-- What a piece of the client does. -/
noncomputable def receive (hpack : Compression) (state : State hpack.Table) (piece : Piece) :
    Outcome hpack.Table :=
  if state.clientStarted = false ∧ ∀ settings, piece ≠ .frame (.settings settings) then
    .error .protocolError
  else
    match piece with
    | .block stream endStream block => receiveBlock hpack state stream endStream block
    | .frame frame => receiveFrame state frame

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

theorem receiveBlock_receives {state : State hpack.Table} (started : state.clientStarted = true)
    (stream : Nat) (endStream : Bool) (block : Bytes) :
    Receives hpack state (.block stream endStream block)
      (receiveBlock hpack state stream endStream block) := by
  unfold receiveBlock
  split
  · next undecoded => exact .notDecoded started (decode_eq_none.1 undecoded)
  · next fields decoder decoded =>
    have isBlock := isFieldBlock_of_decode decoded
    split
    · next noStream =>
      split
      · next idle =>
        split
        · next client =>
          split
          · next above =>
            obtain ⟨last, isLast, lt⟩ := above
            exact .opensAfterGoaway started isBlock idle client isLast lt
          · next notAbove =>
            have below : ∀ last ∈ state.goaway, stream ≤ last := fun last isLast =>
              Nat.le_of_not_lt fun lt => notAbove ⟨last, isLast, lt⟩
            cases endStream with
            | true => exact .opensAndEnds started isBlock idle client below (arrives_iff.2 rfl)
            | false => exact .opens started isBlock idle client below
        · next server => exact .headersOnServerStream started isBlock idle server
      · next notIdle =>
        split
        · next discards => exact .headersDiscarded started isBlock ⟨notIdle, noStream⟩ discards
        · next keeps => exact .headersOnClosed started isBlock ⟨notIdle, noStream⟩ keeps
    · next found isStream =>
      split
      · next requestFields content isStarted =>
        cases endStream with
        | true =>
          refine .trailers started isBlock isStream isStarted ?_
          split
          · exact arrives_iff.2 rfl
          · rfl
        | false => exact .secondHeaders started isBlock isStream isStarted
      · next notStarted =>
        refine .headersAfterEnd started isBlock isStream ?_
        cases request : found.request with
        | started requestFields content => exact (notStarted requestFields content request).elim
        | ended method => exact .inl trivial
        | refused => exact .inl trivial
        | failed => exact .inr rfl

theorem receiveData_receives {state : State hpack.Table} (started : state.clientStarted = true)
    (stream : Nat) (endStream : Bool) (data : Bytes) (padding : Option Bytes) :
    Receives hpack state (.frame (.data stream endStream data padding))
      (receiveData state stream endStream data) := by
  unfold receiveData
  split
  · next idle => exact .dataOnIdle started idle
  · next notIdle =>
    split
    · next noStream =>
      exact .dataDiscarded started notIdle fun found fields content isStream => by
        rw [noStream] at isStream
        cases isStream
    · next found isStream =>
      split
      · next fields content isStarted =>
        cases endStream with
        | true => exact .lastContent started isStream isStarted (arrives_iff.2 rfl)
        | false => exact .content started isStream isStarted
      · next notStarted =>
        exact .dataDiscarded started notIdle fun other fields content isOther => by
          rw [isStream] at isOther
          cases isOther
          exact notStarted fields content

theorem receiveSettings_receives (state : State hpack.Table) (settings : List (Nat × Nat)) :
    Receives hpack state (.frame (.settings settings)) (receiveSettings state settings) := by
  unfold receiveSettings
  split
  · next code bad => exact .badSettings (.inl bad)
  · next client good =>
    split
    · next tooLarge =>
      obtain ⟨identifier, stream, isStream, large⟩ := tooLarge
      exact .badSettings (.inr ⟨rfl, client, identifier, stream, good, isStream, large⟩)
    · next fits =>
      exact .settings good fun identifier stream isStream =>
        Int.not_lt.1 fun large => fits ⟨identifier, stream, isStream, large⟩

theorem receiveWindowUpdate_receives {state : State hpack.Table}
    (started : state.clientStarted = true) (stream increment : Nat) :
    Receives hpack state (.frame (.windowUpdate stream increment))
      (receiveWindowUpdate state stream increment) := by
  unfold receiveWindowUpdate
  split
  · next connection =>
    subst connection
    split
    · next fits => exact .connectionWindow started fits
    · next tooLarge => exact .connectionWindowTooLarge started (Int.not_le.1 tooLarge)
  · next onStream =>
    split
    · next idle => exact .windowOnIdle started onStream idle
    · next notIdle =>
      split
      · next noStream => exact .windowOnClosed started onStream ⟨notIdle, noStream⟩
      · next found isStream =>
        split
        · next fits => exact .streamWindow started onStream isStream fits
        · next tooLarge =>
          exact .streamWindowTooLarge started onStream isStream (Int.not_le.1 tooLarge)

/-- Some rule applies to every piece that `assemble` gives, in every state. -/
theorem receive_receives (state : State hpack.Table) {piece : Piece} (proper : piece.Proper) :
    Receives hpack state piece (receive hpack state piece) := by
  unfold receive
  split
  · next first => exact .noSettingsFirst first.1 first.2
  · next notFirst =>
    have started : (∀ settings, piece ≠ .frame (.settings settings)) →
        state.clientStarted = true := fun notSettings => by
      cases isStarted : state.clientStarted with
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
      | rstStream stream code =>
        have isStarted := started fun _ h => by cases h
        show Receives hpack state _ (if state.Idle stream then _ else _)
        split
        · next idle => exact .resetIdle isStarted idle
        · next notIdle => exact .resetByClient isStarted notIdle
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

theorem receive_started {state : State hpack.Table} (started : state.clientStarted = true)
    (piece : Piece) :
    receive hpack state piece =
      match piece with
      | .block stream endStream block => receiveBlock hpack state stream endStream block
      | .frame frame => receiveFrame state frame := by
  unfold receive
  rw [ite_eq_right fun first => by rw [started] at first; exact absurd first.1 (by decide)]

theorem receive_settings (state : State hpack.Table) (settings : List (Nat × Nat)) :
    receive hpack state (.frame (.settings settings)) = receiveSettings state settings := by
  unfold receive
  rw [ite_eq_right fun first => first.2 settings rfl]
  rfl

theorem not_idle_of_stream {state : State Table} {identifier : Nat} {stream : Stream}
    (isStream : state.streams identifier = some stream) : ¬ state.Idle identifier := fun idle => by
  rw [idle.1] at isStream
  cases isStream

/-- What a rule of `Receives` gives is what `receive` gives. -/
theorem Receives.eq_receive (unique : hpack.Unique) {state : State hpack.Table} {piece : Piece}
    {outcome : Outcome hpack.Table} (h : Receives hpack state piece outcome) :
    outcome = receive hpack state piece := by
  cases h with
  | noSettingsFirst first notSettings =>
    unfold receive
    rw [ite_eq_left ⟨first, notSettings⟩]
  | notDecoded started undecoded =>
    simp only [receive_started started, receiveBlock, decode_eq_none.2 undecoded]
  | headersOnServerStream started isBlock idle server =>
    simp only [receive_started started, receiveBlock, decode_eq_some unique isBlock, idle.1]
    rw [ite_eq_left idle, ite_eq_right server]
  | headersOnClosed started isBlock closed keeps =>
    simp only [receive_started started, receiveBlock, decode_eq_some unique isBlock, closed.2]
    rw [ite_eq_right closed.1, ite_eq_right keeps]
  | headersDiscarded started isBlock closed discards =>
    simp only [receive_started started, receiveBlock, decode_eq_some unique isBlock, closed.2]
    rw [ite_eq_right closed.1, ite_eq_left discards]
  | @opensAfterGoaway stream last endStream block fields decoder started isBlock idle client isLast
      above =>
    have isAbove : ∃ last, state.goaway = some last ∧ last < stream := ⟨last, isLast, above⟩
    simp only [receive_started started, receiveBlock, decode_eq_some unique isBlock, idle.1]
    rw [ite_eq_left idle, ite_eq_left client, ite_eq_left isAbove]
  | @opens stream block fields decoder started isBlock idle client below =>
    have notAbove : ¬ ∃ last, state.goaway = some last ∧ last < stream :=
      fun ⟨last, isLast, above⟩ => Nat.not_lt.2 (below last isLast) above
    simp only [receive_started started, receiveBlock, decode_eq_some unique isBlock, idle.1]
    rw [ite_eq_left idle, ite_eq_left client, ite_eq_right notAbove]
    simp only [Bool.false_eq_true, ↓reduceIte]
  | @opensAndEnds stream block fields decoder request started isBlock idle client below arrives =>
    have notAbove : ¬ ∃ last, state.goaway = some last ∧ last < stream :=
      fun ⟨last, isLast, above⟩ => Nat.not_lt.2 (below last isLast) above
    cases arrives_iff.1 arrives
    simp only [receive_started started, receiveBlock, decode_eq_some unique isBlock, idle.1]
    rw [ite_eq_left idle, ite_eq_left client, ite_eq_right notAbove]
    simp only [↓reduceIte]
  | @trailers identifier stream block fields trailer content decoder request started isBlock
      isStream isStarted arrives =>
    have isRequest :
        request = if IsTrailerSection trailer then arrival fields content else none := by
      by_cases isTrailer : IsTrailerSection trailer
      · rw [ite_eq_left isTrailer] at arrives ⊢
        exact arrives_iff.1 arrives
      · rw [ite_eq_right isTrailer] at arrives ⊢
        exact arrives
    cases isRequest
    simp only [receive_started started, receiveBlock, decode_eq_some unique isBlock, isStream,
      isStarted]
    rfl
  | secondHeaders started isBlock isStream isStarted =>
    simp only [receive_started started, receiveBlock, decode_eq_some unique isBlock, isStream,
      isStarted]
    rfl
  | @headersAfterEnd identifier stream endStream block fields decoder started isBlock isStream
      ended =>
    simp only [receive_started started, receiveBlock, decode_eq_some unique isBlock, isStream]
    cases request : stream.request with
    | started fields content =>
      rw [request] at ended
      rcases ended with arrived | failed
      · exact arrived.elim
      · cases failed
    | ended method => rfl
    | refused => rfl
    | failed => rfl
  | dataOnIdle started idle =>
    simp only [receive_started started, receiveFrame, receiveData]
    rw [ite_eq_left idle]
  | dataDiscarded started notIdle noRequest =>
    simp only [receive_started started, receiveFrame, receiveData]
    rw [ite_eq_right notIdle]
    split
    · rfl
    · next found isStream =>
      split
      · next fields content isStarted =>
        exact (noRequest found fields content isStream isStarted).elim
      · rfl
  | content started isStream isStarted =>
    simp only [receive_started started, receiveFrame, receiveData]
    rw [ite_eq_right (not_idle_of_stream isStream)]
    simp only [isStream, isStarted]
    rfl
  | lastContent started isStream isStarted arrives =>
    cases arrives_iff.1 arrives
    simp only [receive_started started, receiveFrame, receiveData]
    rw [ite_eq_right (not_idle_of_stream isStream)]
    simp only [isStream, isStarted]
    rfl
  | resetIdle started idle =>
    simp only [receive_started started, receiveFrame]
    rw [ite_eq_left idle]
  | resetByClient started notIdle =>
    simp only [receive_started started, receiveFrame]
    rw [ite_eq_right notIdle]
  | badSettings bad =>
    rw [receive_settings]
    unfold receiveSettings
    rcases bad with bad | ⟨rfl, client, identifier, stream, good, isStream, large⟩
    · simp only [bad]
    · simp only [good]
      rw [ite_eq_left ⟨identifier, stream, isStream, large⟩]
  | settings good fits =>
    rw [receive_settings]
    unfold receiveSettings
    simp only [good]
    rw [ite_eq_right fun ⟨identifier, stream, isStream, large⟩ =>
      absurd (fits identifier stream isStream) (Int.not_le.2 large)]
  | settingsAck started => simp only [receive_started started, receiveFrame]
  | pushPromise started => simp only [receive_started started, receiveFrame]
  | ping started =>
    simp only [receive_started started, receiveFrame]
    rfl
  | pingAck started =>
    simp only [receive_started started, receiveFrame]
    rfl
  | goaway started => simp only [receive_started started, receiveFrame]
  | connectionWindow started fits =>
    simp only [receive_started started, receiveFrame, receiveWindowUpdate, ↓reduceIte]
    rw [ite_eq_left fits]
  | connectionWindowTooLarge started large =>
    simp only [receive_started started, receiveFrame, receiveWindowUpdate, ↓reduceIte]
    rw [ite_eq_right (Int.not_le.2 large)]
  | windowOnIdle started onStream idle =>
    simp only [receive_started started, receiveFrame, receiveWindowUpdate]
    rw [ite_eq_right onStream, ite_eq_left idle]
  | windowOnClosed started onStream closed =>
    simp only [receive_started started, receiveFrame, receiveWindowUpdate]
    rw [ite_eq_right onStream, ite_eq_right closed.1]
    simp only [closed.2]
  | streamWindow started onStream isStream fits =>
    simp only [receive_started started, receiveFrame, receiveWindowUpdate]
    rw [ite_eq_right onStream, ite_eq_right (not_idle_of_stream isStream)]
    simp only [isStream]
    rw [ite_eq_left fits]
  | streamWindowTooLarge started onStream isStream large =>
    simp only [receive_started started, receiveFrame, receiveWindowUpdate]
    rw [ite_eq_right onStream, ite_eq_right (not_idle_of_stream isStream)]
    simp only [isStream]
    rw [ite_eq_right (Int.not_le.2 large)]
  | priority started => simp only [receive_started started, receiveFrame]
  | unknown started => simp only [receive_started started, receiveFrame]

/-- A rule of `Receives` applies to a piece exactly if its outcome is what `receive` gives. -/
theorem receives_iff (unique : hpack.Unique) {state : State hpack.Table} {piece : Piece}
    (proper : piece.Proper) {outcome : Outcome hpack.Table} :
    Receives hpack state piece outcome ↔ outcome = receive hpack state piece :=
  ⟨Receives.eq_receive unique, fun same => same ▸ receive_receives state proper⟩

/-- All rules that apply to a piece give the same outcome. -/
theorem Receives.unique (unique : hpack.Unique) {state : State hpack.Table} {piece : Piece}
    {outcome outcome' : Outcome hpack.Table} (h : Receives hpack state piece outcome)
    (h' : Receives hpack state piece outcome') : outcome = outcome' :=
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

/-- All rules of `Sends` that apply to a piece give the same state and the same response. -/
theorem Sends.unique (unique : hpack.Unique) {state next next' : State hpack.Table} {piece : Piece}
    {response response' : Option (Nat × Response)} (h : Sends hpack state piece next response)
    (h' : Sends hpack state piece next' response') : next = next' ∧ response = response' := by
  cases h with
  | settings => cases h'; exact ⟨rfl, rfl⟩
  | settingsAck started isOldest =>
    cases h' with
    | settingsAck started' isOldest' =>
      rw [isOldest] at isOldest'
      cases isOldest'
      exact ⟨rfl, rfl⟩
  | responseHead started isStream isNone arrived isBlock isResponse =>
    cases h' with
    | responseHead started' isStream' isNone' arrived' isBlock' isResponse' =>
      obtain ⟨rfl, rfl⟩ := unique isBlock isBlock'
      rw [isStream] at isStream'
      cases isStream'
      exact ⟨rfl, rfl⟩
  | responseWithoutContent started isStream isNone arrived isBlock isResponse =>
    cases h' with
    | responseWithoutContent started' isStream' isNone' arrived' isBlock' isResponse' =>
      obtain ⟨rfl, rfl⟩ := unique isBlock isBlock'
      rw [isStream] at isStream'
      cases isStream'
      cases isResponse.unique isResponse'
      exact ⟨rfl, rfl⟩
  | content started isStream isOpen arrived fitsStream fits =>
    cases h' with
    | content started' isStream' isOpen' arrived' fitsStream' fits' =>
      rw [isStream] at isStream'
      cases isStream'
      rw [isOpen] at isOpen'
      cases isOpen'
      exact ⟨rfl, rfl⟩
  | lastContent started isStream isOpen arrived fits isResponse =>
    cases h' with
    | lastContent started' isStream' isOpen' arrived' fits' isResponse' =>
      rw [isStream] at isStream'
      cases isStream'
      rw [isOpen] at isOpen'
      cases isOpen'
      cases isResponse.unique isResponse'
      exact ⟨rfl, rfl⟩
  | reset => cases h'; exact ⟨rfl, rfl⟩
  | pingAck => cases h'; exact ⟨rfl, rfl⟩
  | goaway => cases h'; exact ⟨rfl, rfl⟩
  | windowUpdate => cases h'; exact ⟨rfl, rfl⟩

end Wandler.H2
