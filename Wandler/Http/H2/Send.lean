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

/-- `Sends.responseHead`: "with some content the fields are a response", as a function: that
response. The content is empty, or it has the length that `content-length` says. -/
def readHead (method : Bytes) (fields : List Field) : Option Response :=
  match readResponse method fields [] with
  | some response => some response
  | none =>
    match Fields.values fields.tail (ascii "content-length") with
    | value :: _ =>
      match Bytes.toNat? value with
      | some length => readResponse method fields (List.replicate length 0)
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

/-- What a piece of the server does, if the server may send it. -/
def sendPiece (state : State hpack.Table) :
    Piece → Option (ServerSide hpack.Table × List (Nat × Part))
  | .block stream endStream block =>
    if state.server.started = true ∧ state.server.responses stream = .none then
      match Hpack.decode state.peer.headerTableSize state.server.encoder block with
      | none => none
      | some (fields, encoder) =>
        if fields = continueSection then
          if endStream = false ∧ stream ∈ state.client.expecting ∧
              stream ∉ state.server.continued ∧ ¬ state.server.Ignores stream then
            some ({ state.server with encoder, continued := stream :: state.server.continued }, [])
          else none
        else
          match answerable state stream with
          | none => none
          | some method =>
            if endStream = true then
              (readResponse method fields []).map fun response =>
                ({ state.server with encoder }.setResponse stream .ended,
                  [(stream, .head response.status response.fields), (stream, .ended response)])
            else
              (readHead method fields).map fun response =>
                ({ state.server with encoder }.setResponse stream (.started fields []),
                  [(stream, .head response.status response.fields)])
    else none
  | .frame (.settings settings) =>
    if ∀ setting ∈ settings, setting.1 = 0x03 ∨ setting.1 = 0x06 then
      some ({ state.server with started := true }, [])
    else none
  | .frame .settingsAck =>
    if state.server.started = true ∧
        state.server.acknowledged < state.client.settings.length then
      some ({ state.server with acknowledged := state.server.acknowledged + 1 }, [])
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
            (dataLength data padding : Int) ≤ state.window then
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
  | .frame (.rstStream stream _) =>
    if state.server.started = true ∧ ¬ state.client.Idle stream then
      some ({ state.server with reset := stream :: state.server.reset }, [])
    else none
  | .frame (.ping ack data) =>
    if ack = true ∧ state.server.started = true ∧
        state.server.answered.count data < state.client.pings.count data then
      some ({ state.server with answered := data :: state.server.answered }, [])
    else none
  | .frame (.goaway lastStream _ _) =>
    if state.server.started = true ∧ ∀ before ∈ state.server.goaway, lastStream ≤ before then
      some ({ state.server with goaway := some lastStream }, [])
    else none
  | .frame (.windowUpdate stream _) =>
    if state.server.started = true ∧ (stream = 0 ∨ ¬ state.client.Idle stream) then
      some (state.server, [])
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

theorem isResponse_of_readHead {method : Bytes} {fields : List Field} {response : Response}
    (h : readHead method fields = some response) :
    ∃ content, IsResponse method fields content response := by
  unfold readHead at h
  split at h
  · next found isFound =>
    cases h
    exact ⟨[], readResponse_iff.1 isFound⟩
  · split at h
    · split at h
      · exact ⟨_, readResponse_iff.1 h⟩
      · cases h
    · cases h

theorem readHead_of_isResponse {method : Bytes} {fields : List Field} {content : Bytes}
    {response : Response} (h : IsResponse method fields content response) :
    ∃ found, readHead method fields = some found := by
  unfold readHead
  cases isEmpty : readResponse method fields [] with
  | some found => exact ⟨found, rfl⟩
  | none =>
    cases h with
    | @response regular status _ isSection final valid noConnection noTe length noLength => ?_
    obtain ⟨code, rfl, three, isStatus, plain⟩ := isSection
    rw [List.tail_cons]
    by_cases without : WithoutContent method status
    · rw [ite_eq_left without] at length
      cases length
      rw [readResponse_iff.2 (.response ⟨code, rfl, three, isStatus, plain⟩ final valid
        noConnection noTe (by rw [ite_eq_left without]) noLength)] at isEmpty
      cases isEmpty
    · rw [ite_eq_right without] at length
      cases isValues : Fields.values regular (ascii "content-length") with
      | nil =>
        rw [readResponse_iff.2 (.response ⟨code, rfl, three, isStatus, plain⟩ final valid
          noConnection noTe
          (by
            rw [ite_eq_right without]
            intro value mem
            rw [isValues] at mem
            cases mem) noLength)] at isEmpty
        cases isEmpty
      | cons value rest =>
        dsimp only
        rw [length value (by rw [isValues]; exact List.mem_cons_self)]
        exact ⟨_, readResponse_iff.2 (.response ⟨code, rfl, three, isStatus, plain⟩ final valid
          noConnection noTe (by rw [ite_eq_right without, List.length_replicate]; exact length)
          noLength)⟩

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
        obtain ⟨started, isNone⟩ := ok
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
              exact .interim started ⟨expected, first, isNone, heard⟩ isBlock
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
                  exact .responseWithoutContent started answers isNone isBlock
                    (readResponse_iff.1 read)
              · next goesOn =>
                cases read : readHead method fields with
                | none => rw [read] at h; cases h
                | some found =>
                  rw [read] at h
                  cases h
                  obtain ⟨content, isResponse⟩ := isResponse_of_readHead read
                  cases endStream with
                  | true => exact absurd rfl goesOn
                  | false => exact .responseHead started answers isNone isBlock isResponse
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
                cases endStream with
                | true => exact absurd rfl goesOn
                | false => exact .content started answers isOpen fits.1 fits.2
              · cases h
          · cases h
        · cases h
      | rstStream stream code =>
        simp only [sendPiece] at h
        split at h
        · next ok => cases h; exact .reset ok.1 ok.2
        · cases h
      | ping ack data =>
        simp only [sendPiece] at h
        split at h
        · next ok => cases h; cases ok.1; exact .pingAck ok.2.1 ok.2.2
        · cases h
      | goaway lastStream code debug =>
        simp only [sendPiece] at h
        split at h
        · next ok => cases h; exact .goaway ok.1 ok.2
        · cases h
      | windowUpdate stream increment =>
        simp only [sendPiece] at h
        split at h
        · next ok => cases h; exact .windowUpdate ok.1 ok.2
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
    | interim started may isBlock =>
      simp only [sendPiece]
      rw [ite_eq_left ⟨started, may.before⟩]
      simp only [Hpack.decode_iff.2 isBlock, ↓reduceIte]
      rw [ite_eq_left ⟨trivial, may.expected, may.first, may.heard⟩]
    | @responseHead stream method block fields encoder content response started answers isNone
        isBlock isResponse =>
      have notContinue : fields ≠ continueSection := fun same =>
        IsResponse.not_continue (same ▸ isResponse)
      obtain ⟨found, read⟩ := readHead_of_isResponse isResponse
      obtain ⟨content, isFound⟩ := isResponse_of_readHead read
      obtain ⟨sameStatus, sameFields⟩ := isFound.head_unique isResponse
      simp only [sendPiece]
      rw [ite_eq_left ⟨started, isNone⟩]
      simp [answerable_iff.2 answers, Hpack.decode_iff.2 isBlock, notContinue, read, sameStatus,
        sameFields]
      rfl
    | @responseWithoutContent stream method block fields encoder response started answers isNone
        isBlock isResponse =>
      have notContinue : fields ≠ continueSection := fun same =>
        IsResponse.not_continue (same ▸ isResponse)
      simp only [sendPiece]
      rw [ite_eq_left ⟨started, isNone⟩]
      simp [answerable_iff.2 answers, Hpack.decode_iff.2 isBlock, notContinue,
        readResponse_iff.2 isResponse]
      rfl
    | content started answers isOpen fitsStream fits =>
      simp [sendPiece, started, answerable_iff.2 answers, isOpen, fitsStream, fits]
    | lastContent started answers isOpen fits isResponse =>
      simp [sendPiece, started, answerable_iff.2 answers, isOpen, fits,
        readResponse_iff.2 isResponse]
    | reset started notIdle =>
      simp only [sendPiece]
      rw [ite_eq_left ⟨started, notIdle⟩]
    | pingAck started owed =>
      simp only [sendPiece]
      rw [ite_eq_left ⟨trivial, started, owed⟩]
    | goaway started notHigher =>
      simp only [sendPiece]
      rw [ite_eq_left ⟨started, notHigher⟩]
    | windowUpdate started allowed =>
      simp only [sendPiece]
      rw [ite_eq_left ⟨started, allowed⟩]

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
