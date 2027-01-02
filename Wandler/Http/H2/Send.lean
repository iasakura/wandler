/-
What a piece of the server does, as a function.

`sendPiece` computes the rules of `Sends` (`Wandler/Http/H2/Connection.lean`) with HPACK as the
header compression: `sendPiece_iff`. So `send`, which takes what a piece does from `Sends` with
the axiom of choice, is this function (`send_eq_sendPiece`).
-/
module

public import Wandler.Http.H2.Hpack
public import Wandler.Http.H2.ReadMessage

@[expose] public section

namespace Wandler.H2

variable {Table : Type}

/-- `Sends.responseHead`, `Sends.content`: with the content `content` and some more, the fields are a
response, as a function: that response. Nothing more comes, or as much as `content-length` says. -/
def readStart (method : Bytes) (fields : List Field) (content : Bytes) : Option Response :=
  match readResponse method fields content with
  | some response => some response
  | none =>
    match Fields.values fields.tail (ascii "content-length") with
    | value :: _ =>
      match Bytes.toNat? value with
      | some length =>
        readResponse method fields (content ++ List.replicate (length - content.length) 0)
      | none => none
    | [] => none

/-- `State.Answers`, as a function: the method of the request that the server may answer on the
stream. -/
def answerable (state : State Table) (stream : Nat) : Option Bytes :=
  if state.client.Idle stream ∨ state.server.Ignores stream then none
  else
    match state.client.requests stream with
    | some request => if request.Arrived then some request.method else none
    | none => none

/-- `Hpack.Signals`, as a function. -/
def signals (lowest : Nat) (table : Hpack.Table) (block : Bytes) : Bool :=
  table.maxSize ≤ lowest ||
    (block.head?.any fun octet => 0b001_00000 ≤ octet.toNat && octet.toNat < 0b01_000000) &&
      (Hpack.readInteger 5 block).any fun (maxSize, _) => maxSize ≤ lowest

/-- What a piece of the server does, if the server may send it. -/
def sendPiece (state : State hpack.Table) :
    Piece → Option (ServerSide hpack.Table × List (Nat × Part))
  | .block stream endStream block =>
    if state.server.started = true ∧ state.server.responses stream = .none ∧
        signals state.server.lowestTable state.server.encoder block = true then
      match Hpack.decode state.peer.headerTableSize state.server.encoder block with
      | none => none
      | some (fields, encoder) =>
        if fields = continueSection then
          if endStream = false ∧ stream ∈ state.client.expecting ∧
              stream ∉ state.server.continued ∧ ¬ state.server.Ignores stream then
            some
              ({ state.server with
                  encoder
                  lowestTable := state.peer.headerTableSize
                  continued := stream :: state.server.continued },
                [])
          else none
        else
          match answerable state stream with
          | none => none
          | some method =>
            if endStream = true then
              (readResponse method fields []).map fun response =>
                ({ state.server with encoder, lowestTable := state.peer.headerTableSize }.setResponse
                    stream .ended,
                  [(stream, .head response.status response.fields), (stream, .ended response)])
            else
              (readStart method fields []).map fun response =>
                ({ state.server with encoder, lowestTable := state.peer.headerTableSize }.setResponse
                    stream (.started fields []),
                  [(stream, .head response.status response.fields)])
    else none
  | .frame (.settings settings) =>
    if ∀ setting ∈ settings, setting.1 = 0x03 ∨ setting.1 = 0x06 then
      some ({ state.server with started := true }, [])
    else none
  | .frame .settingsAck =>
    if state.server.started = true ∧
        state.server.acknowledged < state.client.settings.length then
      some
        ({ state.server with
            acknowledged := state.server.acknowledged + 1
            lowestTable := min state.server.lowestTable
              (state.client.settings.getD state.server.acknowledged {}).headerTableSize },
          [])
    else none
  | .frame (.data stream endStream data padding) =>
    if state.server.started = true then
      match answerable state stream, state.server.responses stream with
      | some method, .started fields content =>
        if endStream = true then
          if ((dataLength data padding : Int) ≤ state.streamWindow stream ∧
              (dataLength data padding : Int) ≤ state.window) ∨
              dataLength data padding = 0 then
            (readResponse method fields (content ++ data)).map fun response =>
              ({ state.server with
                  sent := state.server.sent + dataLength data padding
                  streamSent := fun other =>
                    if other = stream then state.server.streamSent other + dataLength data padding
                    else state.server.streamSent other }.setResponse stream .ended,
                dataPart stream data ++ [(stream, .ended response)])
          else none
        else if (dataLength data padding : Int) ≤ state.streamWindow stream ∧
            (dataLength data padding : Int) ≤ state.window ∧
            (readStart method fields (content ++ data)).isSome = true then
          some
            ({ state.server with
                sent := state.server.sent + dataLength data padding
                streamSent := fun other =>
                  if other = stream then state.server.streamSent other + dataLength data padding
                  else state.server.streamSent other }.setResponse stream
              (.started fields (content ++ data)),
              dataPart stream data)
        else none
      | _, _ => none
    else none
  | .frame (.rstStream stream code) =>
    if state.server.started = true ∧ ¬ state.client.Idle stream ∧
        (code = ErrorCode.refusedStream.toNat → state.server.responses stream = .none) ∧
        (code = ErrorCode.noError.toNat →
          stream ∈ state.client.early ∧ state.server.responses stream = .ended) then
      some ({ state.server with reset := stream :: state.server.reset }, [])
    else none
  | .frame (.ping ack data) =>
    if ack = true ∧ state.server.started = true ∧
        state.server.answered.count data < state.client.pings.count data then
      some ({ state.server with answered := data :: state.server.answered }, [])
    else none
  | .frame (.goaway lastStream _ _) =>
    if state.server.started = true ∧ (∀ before ∈ state.server.goaway, lastStream ≤ before) ∧
        state.server.lastResponse ≤ lastStream then
      some ({ state.server with goaway := some lastStream }, [])
    else none
  | .frame (.windowUpdate stream increment) =>
    if state.server.started = true ∧ (stream = 0 ∨ ¬ state.client.Idle stream) ∧
        (serverSettings.initialWindowSize + state.server.granted stream + increment : Int) ≤
          maxWindow + state.client.received stream then
      some
        ({ state.server with
            granted := fun other =>
              if other = stream then state.server.granted other + increment
              else state.server.granted other },
          [])
    else none
  | .frame _ => none

/-! ## The function computes the rules -/

theorem answerable_iff {state : State Table} {stream : Nat} {method : Bytes} :
    answerable state stream = some method ↔ state.Answers stream method := by
  unfold answerable
  constructor
  · intro h
    split at h
    · cases h
    · next allowed =>
      have opened : ¬ state.client.Idle stream := fun idle => allowed (.inl idle)
      have heard : ¬ state.server.Ignores stream := fun ignored => allowed (.inr ignored)
      split at h
      · next request isRequest =>
        split at h
        · next arrived => exact ⟨opened, ⟨request, isRequest, arrived, Option.some.inj h⟩, heard⟩
        · cases h
      · cases h
  · rintro ⟨opened, ⟨request, isRequest, arrived, rfl⟩, heard⟩
    rw [ite_eq_right fun either => either.elim opened heard]
    simp only [isRequest]
    rw [ite_eq_left arrived]

theorem isResponse_of_readStart {method : Bytes} {fields : List Field} {content : Bytes}
    {response : Response} (h : readStart method fields content = some response) :
    ∃ more, IsResponse method fields (content ++ more) response := by
  unfold readStart at h
  split at h
  · next found isFound =>
    cases h
    exact ⟨[], by rw [List.append_nil]; exact readResponse_iff.1 isFound⟩
  · split at h
    · split at h
      · exact ⟨_, readResponse_iff.1 h⟩
      · cases h
    · cases h

theorem readStart_of_isResponse {method : Bytes} {fields : List Field} {content more : Bytes}
    {response : Response} (h : IsResponse method fields (content ++ more) response) :
    ∃ found, readStart method fields content = some found := by
  unfold readStart
  cases isWhole : readResponse method fields content with
  | some found => exact ⟨found, rfl⟩
  | none =>
    generalize isContent : content ++ more = whole at h
    cases h with
    | @response regular status _ isSection final valid noConnection noTe length noLength => ?_
    obtain ⟨code, rfl, three, isStatus, plain⟩ := isSection
    rw [List.tail_cons]
    by_cases without : WithoutContent method status
    · rw [ite_eq_left without] at length
      cases length
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 isContent
      rw [readResponse_iff.2 (.response ⟨code, rfl, three, isStatus, plain⟩ final valid
        noConnection noTe (by rw [ite_eq_left without]) noLength)] at isWhole
      cases isWhole
    · rw [ite_eq_right without] at length
      cases isValues : Fields.values regular (ascii "content-length") with
      | nil =>
        rw [readResponse_iff.2 (.response ⟨code, rfl, three, isStatus, plain⟩ final valid
          noConnection noTe
          (by
            rw [ite_eq_right without]
            intro value mem
            rw [isValues] at mem
            cases mem) noLength)] at isWhole
        cases isWhole
      | cons value rest =>
        dsimp only
        rw [length value (by rw [isValues]; exact List.mem_cons_self)]
        have same : (content ++ List.replicate (whole.length - content.length) (0 : Byte)).length =
            whole.length := by
          rw [← isContent, List.length_append, List.length_append, List.length_replicate]
          omega
        exact ⟨_, readResponse_iff.2 (.response ⟨code, rfl, three, isStatus, plain⟩ final valid
          noConnection noTe (by rw [ite_eq_right without, same]; exact length)
          noLength)⟩

theorem signals_iff {lowest : Nat} {table : Hpack.Table} {block : Bytes} :
    signals lowest table block = true ↔ Hpack.Signals lowest table block := by
  unfold signals Hpack.Signals
  rw [Bool.or_eq_true, decide_eq_true_eq]
  refine or_congr_right ⟨fun h => ?_, ?_⟩
  · cases block with
    | nil => simp at h
    | cons octet octets =>
      simp only [List.head?_cons, Option.any_some, Bool.and_eq_true, decide_eq_true_eq,
        Option.any_eq_true] at h
      obtain ⟨⟨atLeast, below⟩, ⟨maxSize, rest⟩, read, small⟩ := h
      obtain ⟨first, isBlock, isInteger⟩ := Hpack.readInteger_sound read
      rw [show octet.toNat - octet.toNat % 2 ^ 5 = 0b001_00000 by omega] at isInteger
      exact ⟨first, rest, maxSize, isBlock, isInteger, small⟩
  · rintro ⟨first, rest, maxSize, rfl, isInteger, small⟩
    rw [Hpack.readInteger_complete (by decide) isInteger]
    obtain ⟨octet, octets, rfl, atLeast, below⟩ := isInteger.head
    simp only [List.cons_append, List.head?_cons, Option.any_some, Bool.and_eq_true,
      decide_eq_true_eq]
    exact ⟨⟨atLeast, by omega⟩, small⟩

/-- `sendPiece` gives exactly what `Sends` allows. -/
theorem sendPiece_iff {state : State hpack.Table} {piece : Piece}
    {server : ServerSide hpack.Table} {parts : List (Nat × Part)} :
    sendPiece state piece = some (server, parts) ↔ Sends hpack state piece server parts := by
  constructor
  · intro h
    cases piece with
    | block stream endStream block =>
      simp only [sendPiece] at h
      split at h
      · next ok =>
        obtain ⟨started, isNone, isSignal⟩ := ok
        have signals := signals_iff.1 isSignal
        split at h
        · cases h
        · next fields encoder decoded =>
          have isBlock := Hpack.decode_iff.1 decoded
          split at h
          · next isContinue =>
            subst isContinue
            split at h
            · next may =>
              obtain ⟨rfl, expected, first, heard⟩ := may
              cases h
              exact .interim started ⟨expected, first, isNone, heard⟩ isBlock signals
            · cases h
          · split at h
            · cases h
            · next method isMethod =>
              have answers := answerable_iff.1 isMethod
              split at h
              · next ends =>
                cases ends
                cases read : readResponse method fields [] with
                | none => rw [read] at h; cases h
                | some found =>
                  rw [read] at h
                  cases h
                  exact .responseWithoutContent started answers isNone isBlock signals
                    (readResponse_iff.1 read)
              · next goesOn =>
                cases read : readStart method fields [] with
                | none => rw [read] at h; cases h
                | some found =>
                  rw [read] at h
                  cases h
                  obtain ⟨content, isResponse⟩ := isResponse_of_readStart read
                  cases endStream with
                  | true => exact absurd rfl goesOn
                  | false => exact .responseHead started answers isNone isBlock signals isResponse
      · cases h
    | frame frame =>
      cases frame with
      | settings settings =>
        simp only [sendPiece] at h
        split at h
        · next allowed => cases h; exact .settings allowed
        · cases h
      | settingsAck =>
        simp only [sendPiece] at h
        split at h
        · next ok => cases h; exact .settingsAck ok.1 ok.2
        · cases h
      | data stream endStream data padding =>
        simp only [sendPiece] at h
        split at h
        · next started =>
          split at h
          · next method fields content isMethod isOpen =>
            have answers := answerable_iff.1 isMethod
            split at h
            · next ends =>
              cases ends
              split at h
              · next fits =>
                cases read : readResponse method fields (content ++ data) with
                | none => rw [read] at h; cases h
                | some found =>
                  rw [read] at h
                  cases h
                  exact .lastContent started answers isOpen fits (readResponse_iff.1 read)
              · cases h
            · next goesOn =>
              split at h
              · next fits =>
                cases h
                obtain ⟨inStream, inConnection, isStart⟩ := fits
                obtain ⟨found, read⟩ := Option.isSome_iff_exists.1 isStart
                obtain ⟨more, isResponse⟩ := isResponse_of_readStart read
                cases endStream with
                | true => exact absurd rfl goesOn
                | false => exact .content started answers isOpen inStream inConnection isResponse
              · cases h
          · cases h
        · cases h
      | rstStream stream code =>
        simp only [sendPiece] at h
        split at h
        · next ok => cases h; exact .reset ok.1 ok.2.1 ok.2.2.1 ok.2.2.2
        · cases h
      | ping ack data =>
        simp only [sendPiece] at h
        split at h
        · next ok => cases h; cases ok.1; exact .pingAck ok.2.1 ok.2.2
        · cases h
      | goaway lastStream code debug =>
        simp only [sendPiece] at h
        split at h
        · next ok => cases h; exact .goaway ok.1 ok.2.1 ok.2.2
        · cases h
      | windowUpdate stream increment =>
        simp only [sendPiece] at h
        split at h
        · next ok => cases h; exact .windowUpdate ok.1 ok.2.1 ok.2.2
        · cases h
      | headers => simp [sendPiece] at h
      | priority => simp [sendPiece] at h
      | pushPromise => simp [sendPiece] at h
      | continuation => simp [sendPiece] at h
      | unknown => simp [sendPiece] at h
  · intro sends
    cases sends with
    | settings allowed =>
      simp only [sendPiece]
      rw [ite_eq_left allowed]
    | settingsAck started pending =>
      simp only [sendPiece]
      rw [ite_eq_left ⟨started, pending⟩]
    | interim started may isBlock signals =>
      simp only [sendPiece]
      rw [ite_eq_left ⟨started, may.before, signals_iff.2 signals⟩]
      simp only [Hpack.decode_iff.2 isBlock, ↓reduceIte]
      rw [ite_eq_left ⟨trivial, may.expected, may.first, may.heard⟩]
    | @responseHead stream method block fields encoder content response started answers isNone
        isBlock signals isResponse =>
      have notContinue : fields ≠ continueSection := fun same =>
        IsResponse.not_continue (same ▸ isResponse)
      obtain ⟨found, read⟩ := readStart_of_isResponse (content := []) isResponse
      obtain ⟨content, isFound⟩ := isResponse_of_readStart read
      obtain ⟨sameStatus, sameFields⟩ := isFound.head_unique isResponse
      simp only [sendPiece]
      rw [ite_eq_left ⟨started, isNone, signals_iff.2 signals⟩]
      simp [answerable_iff.2 answers, Hpack.decode_iff.2 isBlock, notContinue, read, sameStatus,
        sameFields]
      rfl
    | @responseWithoutContent stream method block fields encoder response started answers isNone
        isBlock signals isResponse =>
      have notContinue : fields ≠ continueSection := fun same =>
        IsResponse.not_continue (same ▸ isResponse)
      simp only [sendPiece]
      rw [ite_eq_left ⟨started, isNone, signals_iff.2 signals⟩]
      simp [answerable_iff.2 answers, Hpack.decode_iff.2 isBlock, notContinue,
        readResponse_iff.2 isResponse]
      rfl
    | content started answers isOpen fitsStream fits goesOn =>
      obtain ⟨found, read⟩ := readStart_of_isResponse goesOn
      simp [sendPiece, started, answerable_iff.2 answers, isOpen, fitsStream, fits, read]
    | lastContent started answers isOpen fits isResponse =>
      simp [sendPiece, started, answerable_iff.2 answers, isOpen, fits,
        readResponse_iff.2 isResponse]
    | reset started notIdle notRefused noError =>
      simp only [sendPiece]
      rw [ite_eq_left ⟨started, notIdle, notRefused, noError⟩]
    | pingAck started owed =>
      simp only [sendPiece]
      rw [ite_eq_left ⟨trivial, started, owed⟩]
    | goaway started notHigher notBelow =>
      simp only [sendPiece]
      rw [ite_eq_left ⟨started, notHigher, notBelow⟩]
    | windowUpdate started allowed small =>
      simp only [sendPiece]
      rw [ite_eq_left ⟨started, allowed, small⟩]

/-- `send`, which takes what a piece does from `Sends`, is the function `sendPiece`. -/
theorem send_eq_sendPiece (state : State hpack.Table) (piece : Piece) :
    send hpack state piece = sendPiece state piece := by
  cases sent : sendPiece state piece with
  | some result => exact send_of_sends hpack_unique (sendPiece_iff.1 sent)
  | none =>
    cases chosen : send hpack state piece with
    | none => rfl
    | some result =>
      rw [sendPiece_iff.2 (sends_of_send chosen)] at sent
      cases sent

end Wandler.H2
