/-
What a server sends of a response in parts on a connection of HTTP/2, by what it keeps of the
connection (`Serial`).

The handler gives the response part by part, and while it has not returned, nobody knows the whole
response. `Progress.streaming` says how far the server is with such a response. The theorems are as
in `Wandler/Http/H2/SerialSend.lean`:

* `sendOpenHead`: the header section leaves, which does not say how long the response is.
* `give`: the handler gives more. Nothing is sent.
* `sendGiven`: a part of what the handler has given leaves, and the response goes on.
* `giveLast`: the handler returns, and has given more: the rest is sent as that of any response.
* `sendEnd`: the handler returns, and has given no more: an empty DATA frame ends the response.
-/
module

public import Wandler.Http.H2.SerialSend
public import Wandler.Http.H2.DatedSection
public import Wandler.Http.MayLeave

@[expose] public section

namespace Wandler

theorem Response.noBody_body (response : Response) (body : Bytes) :
    ({ response with body } : Response).noBody = response.noBody := rfl

/-- A response whose status allows content is a response with any content. -/
theorem Response.Valid.withBody {response : Response} (valid : response.Valid)
    (hasBody : response.noBody = false) (body : Bytes) :
    ({ response with body } : Response).Valid :=
  ⟨⟨valid.1.1, valid.1.2.1, fun none => by
    rw [Response.noBody_body, hasBody] at none; cases none⟩, valid.2⟩

namespace H2

variable {Table : Type} {hpack : Compression}

/-! ## The responses -/

/-- The header section that does not say the length is right however long the response becomes. -/
theorem mayGrow_datedSection {method : Bytes} {response : Response} (now : Nat)
    (valid : response.Valid) (hasBody : response.noBody = false) (notHead : method ≠ ascii "HEAD") :
    MayGrow method (datedSection now response false) (response.onWire method) := by
  intro more
  have same : ({ response with body := response.body ++ more } : Response).onWire method =
      { response.onWire method with body := (response.onWire method).body ++ more } := by
    unfold Response.onWire
    rw [ite_eq_right notHead, ite_eq_right notHead]
    rfl
  have right := isResponse_datedSection (method := method) now
    (valid.withBody hasBody (response.body ++ more)) false
  rw [same] at right
  exact right

/-- What a handler gives later does not change what the header section may say. -/
theorem MayGrow.more {method : Bytes} {fields : List Field} {soFar : Response}
    (grows : MayGrow method fields soFar) (data : Bytes) :
    MayGrow method fields { soFar with body := soFar.body ++ data } := by
  intro more
  have right := grows (data ++ more)
  rw [← List.append_assoc] at right
  exact right

theorem MayGrow.isResponse {method : Bytes} {fields : List Field} {soFar : Response}
    (grows : MayGrow method fields soFar) : IsResponse method fields soFar.body soFar := by
  have right := grows []
  rw [List.append_nil] at right
  exact right

/-! ## What leaves -/

variable {connection : Conn} {stream : Nat} {response : Response}

/-- The header section alone. -/
theorem mayLeaveAfter_openHead :
    MayLeaveAfter connection stream .none response
      [(stream, .head response.status response.fields)] :=
  fun _ shows => ⟨.head shows.1, trivial⟩

/-- Content that is not known to be the last. -/
theorem mayLeaveAfter_part {method content data rest : Bytes} {fields : List Field}
    (isResponse : IsResponse method fields (content ++ data ++ rest) response) :
    MayLeaveAfter connection stream (.started fields content) response (dataPart stream data) := by
  intro events shows
  have both := mayLeaveAfter_data isResponse events shows
  rw [List.map_append] at both
  exact (mayLeave_append.1 both).1

/-- The end, when all content has left. -/
theorem mayLeaveAfter_end {method content : Bytes} {fields : List Field}
    (isResponse : IsResponse method fields content response) :
    MayLeaveAfter connection stream (.started fields content) response
      [(stream, .ended response)] := by
  have both := mayLeaveAfter_data (connection := connection) (stream := stream) (method := method)
    (data := []) (rest := []) (response := response) (content := content) (fields := fields)
    (by simpa using isResponse)
  simpa [dataPart, lastPart] using both

/-! ## What the server keeps -/

/-- The response of a stream changes, and the table of the encoder. -/
theorem Serial.Agrees.setResponse {state : State hpack.Table} {serial : Serial hpack.Table}
    {front back : List Kept} {kept : Kept} (agrees : serial.Agrees state)
    (isAt : serial.streams = front ++ kept :: back) (encoder : hpack.Table) (lowest : Nat)
    (answer : ResponseState) (progress : Progress)
    (isRight : ∀ state' : State hpack.Table, state'.client = state.client →
      state'.server.responses kept.stream = answer →
      (state'.server.Ignores kept.stream → state.server.Ignores kept.stream) →
      progress.Agrees state' kept.stream) :
    (serial.keep (front ++ { kept with progress } :: back)).Agrees
      ⟨state.client, { state.server with
        encoder, lowestTable := lowest }.setResponse kept.stream answer⟩ := by
  have mem : kept ∈ serial.streams := by rw [isAt]; simp
  have right := agrees.streams kept mem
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

/-- `size` octets of content leave on a stream, which the window of the connection allows. -/
theorem Serial.Agrees.sentContent {state : State hpack.Table} {serial : Serial hpack.Table}
    {front back : List Kept} {kept : Kept} (agrees : serial.Agrees state)
    (isAt : serial.streams = front ++ kept :: back) {size : Nat} (window : size ≤ serial.window)
    (answer : ResponseState) (progress : Progress)
    (isRight : ∀ state' : State hpack.Table, state'.client = state.client →
      state'.server.responses kept.stream = answer →
      (state'.server.Ignores kept.stream → state.server.Ignores kept.stream) →
      progress.Agrees state' kept.stream) :
    { serial with
      window := serial.window - size
      streams := front ++ { kept with sent := kept.sent + size, progress } :: back }.Agrees
      { state with server := { state.server with
        sent := state.server.sent + size
        streamSent := fun other =>
          if other = kept.stream then state.server.streamSent other + size
          else state.server.streamSent other }.setResponse kept.stream answer } := by
  have mem : kept ∈ serial.streams := by rw [isAt]; simp
  have right := agrees.streams kept mem
  refine agrees.update isAt rfl ?_ rfl
    (elsewhere_server (fun other ne => by simp [ServerSide.setResponse, ne])
      (fun other ne => by simp [ServerSide.setResponse, ne]) fun _ _ => id)
    ⟨right.opened, right.credit, by simp [ServerSide.setResponse, right.sent],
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
        omega
      bounds := ⟨agrees.bounds.1, agrees.bounds.2⟩ }

/-- 8.1: the handler gives the first part, and the server sends the header section of the response.
`response` is the response as far as the handler has given it, and nothing of its content leaves with
the header section. -/
theorem Serial.Agrees.sendOpenHead {state : State hpack.Table} {serial : Serial hpack.Table}
    {front back : List Kept} {kept : Kept} (agrees : serial.Agrees state)
    (isAt : serial.streams = front ++ kept :: back) {request : Request}
    (handling : kept.progress = .handling request) {block : Bytes} {fields : List Field}
    {encoder : hpack.Table} {response : Response}
    (isBlock : hpack.IsFieldBlock state.peer.headerTableSize state.server.encoder block fields
      encoder)
    (signals : hpack.Signals state.server.lowestTable state.server.encoder block)
    (grows : MayGrow request.method fields { response with body := [] }) :
    state.server.responses kept.stream = .none ∧
    ∃ server, MaySendAll hpack state (encodeBlock kept.stream false block serial.maxFrame) server
        [(kept.stream, .head response.status response.fields)] ∧
      (serial.keep (front ++ { kept with
        progress := .streaming request { response with body := [] } [] } :: back)).Agrees
          { state with server } := by
  have mem : kept ∈ serial.streams := by rw [isAt]; simp
  have right := agrees.streams kept mem
  have progress := right.progress
  rw [handling] at progress
  obtain ⟨isRequest, unanswered, heard⟩ := progress
  have encodes : Encodes state.peer (.block kept.stream false block)
      (encodeBlock kept.stream false block serial.maxFrame) :=
    .block (agrees.isStream mem) ⟨by have := agrees.sizes.1; omega, agrees.sizes.2⟩
      (by rw [agrees.peer, agrees.maxFrame]; exact Nat.le_refl _)
  have sends := Sends.responseHead (hpack := hpack) agrees.greeted
    (answers_of_arrived right.opened isRequest heard) unanswered isBlock signals
    grows.isResponse
  exact ⟨unanswered, _, .one encodes sends,
    agrees.setResponse isAt encoder state.peer.headerTableSize (.started fields []) _
      fun state' client isAnswer ignores => ⟨by rw [client]; exact isRequest,
        fun ignored => heard (ignores ignored), fields, [], isAnswer, rfl, grows⟩⟩

/-- The handler gives `data`, when all that it has given before has left. Nothing is sent. -/
theorem Serial.Agrees.give {state : State Table} {serial : Serial Table}
    {front back : List Kept} {kept : Kept} (agrees : serial.Agrees state)
    (isAt : serial.streams = front ++ kept :: back) {request : Request} {soFar : Response}
    (streaming : kept.progress = .streaming request soFar []) (data : Bytes) :
    (serial.keep (front ++ { kept with
      progress := .streaming request { soFar with body := soFar.body ++ data } data } :: back)).Agrees
        state := by
  have right := agrees.at isAt
  have progress := right.progress
  rw [streaming] at progress
  obtain ⟨isRequest, heard, fields, content, started, whole, grows⟩ := progress
  rw [List.append_nil] at whole
  exact agrees.update isAt rfl { agrees.toAgreesWithout with } rfl
    ⟨Nat.le_refl _, fun _ _ => rfl, fun _ _ => Nat.le_refl _, fun _ => Nat.le_refl _,
      fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => id,
      fun _ isEarly => isEarly⟩
    ⟨right.opened, right.credit, right.sent, right.granted,
      ⟨isRequest, heard, fields, content, started, by dsimp only; rw [whole], grows.more data⟩,
      right.early⟩

/-- The handler returns when all that it has given before has left, and gives the end `data` of the
response. Now the whole response is known. -/
theorem Serial.Agrees.giveLast {state : State Table} {serial : Serial Table}
    {front back : List Kept} {kept : Kept} (agrees : serial.Agrees state)
    (isAt : serial.streams = front ++ kept :: back) {request : Request} {soFar : Response}
    (streaming : kept.progress = .streaming request soFar []) {data : Bytes} (some : data ≠ []) :
    (serial.keep (front ++ { kept with
      progress := .sending (.ok request) { soFar with body := soFar.body ++ data } data } ::
        back)).Agrees state := by
  have right := agrees.at isAt
  have progress := right.progress
  rw [streaming] at progress
  obtain ⟨isRequest, heard, fields, content, started, whole, grows⟩ := progress
  rw [List.append_nil] at whole
  exact agrees.update isAt rfl { agrees.toAgreesWithout with } rfl
    ⟨Nat.le_refl _, fun _ _ => rfl, fun _ _ => Nat.le_refl _, fun _ => Nat.le_refl _,
      fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => id,
      fun _ isEarly => isEarly⟩
    ⟨right.opened, right.credit, right.sent, right.granted,
      ⟨isRequest, heard, some, fields, content, started, by rw [← whole]; exact grows data⟩,
      right.early⟩

/-- 6.1, 6.9.1: the server sends `size` octets of what the handler has given, which both windows
allow. The response goes on, also if these are the last octets that the handler has given. -/
theorem Serial.Agrees.sendGiven {state : State hpack.Table} {serial : Serial hpack.Table}
    {front back : List Kept} {kept : Kept} (agrees : serial.Agrees state)
    (isAt : serial.streams = front ++ kept :: back) {request : Request} {soFar : Response}
    {rest : Bytes} (streaming : kept.progress = .streaming request soFar rest)
    {size : Nat} (isPart : size ≤ rest.length) (fits : size ≤ serial.maxFrame)
    (window : size ≤ serial.window)
    (streamWindow : kept.sent + size ≤ serial.initial + kept.credit) :
    ∃ server, MaySendAll hpack state
        (Frame.data kept.stream false (rest.take size) none).encode server
        (dataPart kept.stream (rest.take size)) ∧
      { serial with
        window := serial.window - size
        streams := front ++ { kept with
          sent := kept.sent + size
          progress := .streaming request soFar (rest.drop size) } :: back }.Agrees
            { state with server } := by
  have mem : kept ∈ serial.streams := by rw [isAt]; simp
  have right := agrees.streams kept mem
  have progress := right.progress
  rw [streaming] at progress
  obtain ⟨isRequest, heard, fields, content, started, whole, grows⟩ := progress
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
  have encodes : Encodes state.peer (.frame (.data kept.stream false (rest.take size) none))
      (Frame.data kept.stream false (rest.take size) none).encode := by
    have payload : (Frame.data kept.stream false (rest.take size) none).payloadLength = size := by
      simp [Frame.payloadLength, Frame.encode, writeFrame_length, withPadding,
        Nat.min_eq_left isPart]
    have := agrees.sizes.2
    exact .frame rfl ⟨(agrees.isStream mem).1, (agrees.isStream mem).2, trivial⟩
      (by rw [payload]; omega) (by rw [payload, agrees.peer, agrees.maxFrame]; exact fits)
  have isContent : content ++ rest.take size ++ rest.drop size = soFar.body := by
    rw [List.append_assoc, List.take_append_drop, whole]
  have sends := Sends.content (hpack := hpack) (padding := none) agrees.greeted
    (answers_of_arrived right.opened isRequest heard) started inStream inConnection
    (by rw [isContent]; exact grows.isResponse)
  rw [length] at sends
  exact ⟨_, .one encodes sends, agrees.sentContent isAt window _ _
    fun state' client isAnswer ignores => ⟨by rw [client]; exact isRequest,
      fun ignored => heard (ignores ignored), fields, _, isAnswer, isContent.symm, grows⟩⟩

/-- 8.1, 6.9.1: the handler returns when all of its response has left. A DATA frame without content
ends it, whatever the windows are. -/
theorem Serial.Agrees.sendEnd {state : State hpack.Table} {serial : Serial hpack.Table}
    {front back : List Kept} {kept : Kept} (agrees : serial.Agrees state)
    (isAt : serial.streams = front ++ kept :: back) {request : Request} {soFar : Response}
    (streaming : kept.progress = .streaming request soFar []) :
    (∃ fields, state.server.responses kept.stream = .started fields soFar.body ∧
      IsResponse request.method fields soFar.body soFar) ∧
    ∃ server, MaySendAll hpack state (Frame.data kept.stream true [] none).encode server
        [(kept.stream, .ended soFar)] ∧
      (serial.keep (front ++ { kept with progress := .answered (.ok request) } :: back)).Agrees
        { state with server } := by
  have mem : kept ∈ serial.streams := by rw [isAt]; simp
  have right := agrees.streams kept mem
  have progress := right.progress
  rw [streaming] at progress
  obtain ⟨isRequest, heard, fields, content, started, whole, grows⟩ := progress
  rw [List.append_nil] at whole
  subst whole
  have encodes : Encodes state.peer (.frame (.data kept.stream true [] none))
      (Frame.data kept.stream true [] none).encode :=
    agrees.encodes rfl ⟨(agrees.isStream mem).1, (agrees.isStream mem).2, trivial⟩ (by
      simp [Frame.payloadLength, Frame.encode, writeFrame_length, withPadding])
  have sends := Sends.lastContent (hpack := hpack) (data := []) (padding := none) agrees.greeted
    (answers_of_arrived right.opened isRequest heard) started (.inr rfl)
    (by rw [List.append_nil]; exact grows.isResponse)
  refine ⟨⟨fields, started, grows.isResponse⟩, _, .one encodes sends, ?_⟩
  exact agrees.sentContent (size := 0) isAt (Nat.zero_le _) .ended (.answered (.ok request))
    fun state' client isAnswer _ => ⟨by rw [client]; exact isRequest, isAnswer⟩

end H2

end Wandler
