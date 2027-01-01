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

/-- `Sends.responseHead`: "with some content the fields are a response", as a function. The content
is empty, or it has the length that `content-length` says. -/
def startsResponse (method : Bytes) (fields : List Field) : Bool :=
  (readResponse method fields []).isSome ||
    match Fields.values fields.tail (ascii "content-length") with
    | value :: _ =>
      match Bytes.toNat? value with
      | some length => (readResponse method fields (List.replicate length 0)).isSome
      | none => false
    | [] => false

/-- What a piece of the server does, if the server may send it. -/
def sendPiece (state : State hpack.Table) :
    Piece → Option (State hpack.Table × Option (Nat × Response))
  | .block identifier endStream block =>
    if state.serverStarted = true then
      match state.streams identifier with
      | none => none
      | some stream =>
        if stream.response = .none ∧ stream.request.Arrived then
          match Hpack.decode state.encoderLimit state.encoder block with
          | none => none
          | some (fields, encoder) =>
            if endStream = true then
              (readResponse stream.request.method fields []).map fun response =>
                ({ state with encoder }.setStream identifier
                  { stream with response := .ended }.closedIfEnded, some (identifier, response))
            else if startsResponse stream.request.method fields = true then
              some ({ state with encoder }.setStream identifier
                (some { stream with response := .started fields [] }), none)
            else none
        else none
    else none
  | .frame (.settings settings) =>
    if settings = [] then some ({ state with serverStarted := true }, none) else none
  | .frame .settingsAck =>
    if state.serverStarted = true then
      match state.unacknowledged with
      | size :: rest => some ({ state with unacknowledged := rest, encoderLimit := size }, none)
      | [] => none
    else none
  | .frame (.data identifier endStream data padding) =>
    if state.serverStarted = true then
      match state.streams identifier with
      | none => none
      | some stream =>
        match stream.response with
        | .started fields content =>
          if stream.request.Arrived then
            if endStream = true then
              if ((dataLength data padding : Int) ≤ stream.window ∧
                  (dataLength data padding : Int) ≤ state.window) ∨
                  dataLength data padding = 0 then
                (readResponse stream.request.method fields (content ++ data)).map fun response =>
                  ({ state with window := state.window - dataLength data padding }.setStream
                    identifier
                    { stream with
                      response := .ended,
                      window := stream.window - dataLength data padding }.closedIfEnded,
                    some (identifier, response))
              else none
            else if (dataLength data padding : Int) ≤ stream.window ∧
                (dataLength data padding : Int) ≤ state.window then
              some ({ state with window := state.window - dataLength data padding }.setStream
                identifier
                (some { stream with
                  response := .started fields (content ++ data),
                  window := stream.window - dataLength data padding }), none)
            else none
          else none
        | _ => none
    else none
  | .frame (.rstStream stream _) =>
    if state.serverStarted = true ∧ ¬ state.Idle stream then
      some ({ state with reset := stream :: state.reset }.setStream stream none, none)
    else none
  | .frame (.ping ack data) =>
    if ack = true ∧ state.serverStarted = true ∧ data ∈ state.pings then
      some ({ state with pings := state.pings.erase data }, none)
    else none
  | .frame (.goaway lastStream _ _) =>
    if state.serverStarted = true ∧ ∀ before ∈ state.goaway, lastStream ≤ before then
      some ({ state with
        goaway := some lastStream
        streams := fun stream => if lastStream < stream then none else state.streams stream },
        none)
    else none
  | .frame (.windowUpdate stream _) =>
    if state.serverStarted = true ∧ (stream = 0 ∨ ¬ state.Idle stream) then some (state, none)
    else none
  | .frame _ => none

/-! ## The function computes the rules -/

theorem startsResponse_iff {method : Bytes} {fields : List Field} :
    startsResponse method fields = true ↔
      ∃ content response, IsResponse method fields content response := by
  unfold startsResponse
  rw [Bool.or_eq_true]
  constructor
  · rintro (empty | sized)
    · obtain ⟨response, read⟩ := Option.isSome_iff_exists.1 empty
      exact ⟨[], response, readResponse_iff.1 read⟩
    · split at sized
      · split at sized
        · obtain ⟨response, read⟩ := Option.isSome_iff_exists.1 sized
          exact ⟨_, response, readResponse_iff.1 read⟩
        · cases sized
      · cases sized
  · rintro ⟨content, response, isResponse⟩
    cases isResponse with
    | @response regular status _ isSection final valid noConnection noTe length noLength => ?_
    obtain ⟨code, rfl, three, isStatus, plain⟩ := isSection
    rw [List.tail_cons]
    by_cases without : WithoutContent method status
    · rw [ite_eq_left without] at length
      cases length
      exact .inl (Option.isSome_iff_exists.2 ⟨_, readResponse_iff.2
        (.response ⟨code, rfl, three, isStatus, plain⟩ final valid noConnection noTe
          (by rw [ite_eq_left without]) noLength)⟩)
    · rw [ite_eq_right without] at length
      split
      · next value rest isValues =>
        rw [length value (by rw [isValues]; exact List.mem_cons_self)]
        dsimp only
        exact .inr (Option.isSome_iff_exists.2 ⟨_, readResponse_iff.2
          (.response ⟨code, rfl, three, isStatus, plain⟩ final valid noConnection noTe
            (by rw [ite_eq_right without, List.length_replicate]; exact length) noLength)⟩)
      · next none =>
        exact .inl (Option.isSome_iff_exists.2 ⟨_, readResponse_iff.2
          (.response ⟨code, rfl, three, isStatus, plain⟩ final valid noConnection noTe
            (by
              rw [ite_eq_right without]
              intro value mem
              rw [none] at mem
              cases mem) noLength)⟩)

/-- `sendPiece` gives exactly what `Sends` allows. -/
theorem sendPiece_iff {state next : State hpack.Table} {piece : Piece}
    {response : Option (Nat × Response)} :
    sendPiece state piece = some (next, response) ↔ Sends hpack state piece next response := by
  constructor
  · intro h
    cases piece with
    | block identifier endStream block =>
      simp only [sendPiece] at h
      split at h
      · next started =>
        split at h
        · cases h
        · next stream isStream =>
          split at h
          · next ok =>
            obtain ⟨isNone, arrived⟩ := ok
            split at h
            · cases h
            · next fields encoder decoded =>
              have isBlock := Hpack.decode_iff.1 decoded
              split at h
              · next ends =>
                cases ends
                cases read : readResponse stream.request.method fields [] with
                | none => rw [read] at h; cases h
                | some found =>
                  rw [read] at h
                  cases h
                  exact .responseWithoutContent started isStream isNone arrived isBlock
                    (readResponse_iff.1 read)
              · next goesOn =>
                split at h
                · next starts =>
                  cases h
                  cases endStream with
                  | true => exact absurd rfl goesOn
                  | false =>
                    exact .responseHead started isStream isNone arrived isBlock
                      (startsResponse_iff.1 starts)
                · cases h
          · cases h
      · cases h
    | frame frame =>
      cases frame with
      | settings settings =>
        simp only [sendPiece] at h
        split at h
        · next empty => cases h; cases empty; exact .settings
        · cases h
      | settingsAck =>
        simp only [sendPiece] at h
        split at h
        · next started =>
          split at h
          · next size rest isOldest => cases h; exact .settingsAck started isOldest
          · cases h
        · cases h
      | data identifier endStream data padding =>
        simp only [sendPiece] at h
        split at h
        · next started =>
          split at h
          · cases h
          · next stream isStream =>
            split at h
            · next fields content isOpen =>
              split at h
              · next arrived =>
                split at h
                · next ends =>
                  cases ends
                  split at h
                  · next fits =>
                    cases read : readResponse stream.request.method fields (content ++ data) with
                    | none => rw [read] at h; cases h
                    | some found =>
                      rw [read] at h
                      cases h
                      exact .lastContent started isStream isOpen arrived fits
                        (readResponse_iff.1 read)
                  · cases h
                · next goesOn =>
                  split at h
                  · next fits =>
                    cases h
                    cases endStream with
                    | true => exact absurd rfl goesOn
                    | false => exact .content started isStream isOpen arrived fits.1 fits.2
                  · cases h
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
    | settings => simp [sendPiece]
    | settingsAck started isOldest => simp [sendPiece, started, isOldest]
    | responseHead started isStream isNone arrived isBlock isResponse =>
      simp [sendPiece, started, isStream, isNone, arrived, Hpack.decode_iff.2 isBlock,
        startsResponse_iff.2 isResponse]
    | responseWithoutContent started isStream isNone arrived isBlock isResponse =>
      simp [sendPiece, started, isStream, isNone, arrived, Hpack.decode_iff.2 isBlock,
        readResponse_iff.2 isResponse]
    | content started isStream isOpen arrived fitsStream fits =>
      simp [sendPiece, started, isStream, isOpen, arrived, fitsStream, fits]
    | lastContent started isStream isOpen arrived fits isResponse =>
      simp [sendPiece, started, isStream, isOpen, arrived, fits, readResponse_iff.2 isResponse]
    | reset started notIdle => simp [sendPiece, started, notIdle]
    | pingAck started isPing => simp [sendPiece, started, isPing]
    | goaway started notHigher =>
      simp only [sendPiece]
      rw [ite_eq_left ⟨started, notHigher⟩]
    | windowUpdate started allowed => simp [sendPiece, started, allowed]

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
