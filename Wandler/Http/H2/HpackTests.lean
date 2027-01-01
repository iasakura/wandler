/-
An exchange on one connection, from the octets to the HTTP history, with HPACK as the header
compression. The request and the response are examples of RFC 7541, appendix C.
-/
import Wandler.Http.H2.Hpack
import Wandler.Http.H2.Tests

namespace Wandler.H2.Tests

/-! ## The request -/

/-- RFC 7541, C.3.1: the first request of a connection, without Huffman coding. -/
def c31 : Bytes := hex "8286 8441 0f77 7777 2e65 7861 6d70 6c65 2e63 6f6d"

def c31Fields : List Field :=
  [field ":method" "GET", field ":scheme" "http", field ":path" "/",
    field ":authority" "www.example.com"]

/-- The table of the server's decoder after the block, as C.3.1 prints it. -/
def c31Table : Hpack.Table := ⟨[field ":authority" "www.example.com"], 4096⟩

theorem c31_isFieldBlock : Hpack.IsFieldBlock 4096 ⟨[], 4096⟩ c31 c31Fields c31Table :=
  Hpack.decode_iff.1 (by decide +kernel)

/-- What a handler gets: the authority is the `host`. -/
def get : Request :=
  { method := ascii "GET", target := ascii "/", fields := [field "host" "www.example.com"], body := []
    proto := ascii "HTTP/2.0" }

theorem c31_isRequest : IsRequest c31Fields [] get := by
  have h := @IsRequest.request c31Fields [] (ascii "GET") (ascii "/") []
    (some (ascii "www.example.com"))
    ⟨c31Fields, ascii "http", rfl, by decide, .refl _, (Rfc9110.token_iff _).2 (by decide),
      (Rfc3986.scheme_iff _).2 (by decide),
      .origin (.origin (by decide) ((Rfc3986.absolutePath_iff _).2 (by decide))),
      fun value isAuthority => by
        cases isAuthority
        exact ((isHostPort_iff _).1 (by decide)).1⟩
    (by decide) (by decide) (by decide) (by decide)
  exact h

theorem get_supported : Supported get where
  host := ⟨ascii "www.example.com", by decide, ((isHostPort_iff _).1 (by decide)).1⟩
  noBracket := by decide
  body := by decide
  notHead := by decide

/-! ## The response -/

/-- RFC 7541, C.5.1: the first response of a connection, without Huffman coding. -/
def c51 : Bytes :=
  hex "4803 3330 3258 0770 7269 7661 7465 611d 4d6f 6e2c 2032 3120 4f63 7420 3230 3133 \
      2032 303a 3133 3a32 3120 474d 546e 1768 7474 7073 3a2f 2f77 7777 2e65 7861 6d70 \
      6c65 2e63 6f6d"

def c51Fields : List Field :=
  [field ":status" "302", field "cache-control" "private",
    field "date" "Mon, 21 Oct 2013 20:13:21 GMT", field "location" "https://www.example.com"]

/-- The table of the server's encoder after the block, as C.5.1 prints it. The RFC has a table of
256 octets there, and this connection one of 4096. The entries are the same. -/
def c51Table : Hpack.Table :=
  ⟨[field "location" "https://www.example.com", field "date" "Mon, 21 Oct 2013 20:13:21 GMT",
    field "cache-control" "private", field ":status" "302"], 4096⟩

theorem c51_isFieldBlock : Hpack.IsFieldBlock 4096 ⟨[], 4096⟩ c51 c51Fields c51Table :=
  Hpack.decode_iff.1 (by decide +kernel)

def found : Response :=
  ⟨302, [field "cache-control" "private", field "date" "Mon, 21 Oct 2013 20:13:21 GMT",
    field "location" "https://www.example.com"], []⟩

theorem c51_isResponse : IsResponse c51Fields [] found := by
  have h := @IsResponse.response c51Fields
    [field "cache-control" "private", field "date" "Mon, 21 Oct 2013 20:13:21 GMT",
      field "location" "https://www.example.com"] 302 []
    ⟨ascii "302", rfl, rfl, by decide, by decide⟩ (by decide) (by decide) (by decide) (by decide)
    (by decide)
  exact h

/-! ## The connection, frame by frame -/

/-- The reading of a connection whose client has sent its preface and whole frames, and whose
server has sent whole frames. -/
def reading (state : State hpack.Table) : Reading hpack.Table := { state, prefaced := true }

/-- The client's SETTINGS frame has arrived. The server owes an acknowledgement. -/
def started : State hpack.Table :=
  { State.initial hpack with clientStarted := true, unacknowledged := [4096] }

/-- The request has arrived on stream 1. -/
def asked : State hpack.Table :=
  { started with decoder := c31Table, lastStream := 1 }.setStream 1 (some ⟨.ended, .none, 65535⟩)

/-- The server's SETTINGS frame has left. -/
def served : State hpack.Table := { asked with serverStarted := true }

/-- The server has acknowledged the client's settings. -/
def acknowledged : State hpack.Table := { served with unacknowledged := [], encoderLimit := 4096 }

def settingsOctets : Bytes := (Frame.settings []).encode
def requestOctets : Bytes := (Frame.headers 1 true true none c31 none).encode
def responseOctets : Bytes := (Frame.headers 1 true true none c51 none).encode

/-! What each piece does, by the rules of `Receives` and `Sends`. -/

theorem settings_receives :
    Receives hpack (State.initial hpack) (.frame (.settings [])) (.next started none) :=
  Receives.settings (client := {}) rfl (fun _ _ h => nomatch h)

theorem request_receives :
    Receives hpack started (.block 1 true c31) (.next asked (some (1, some get))) :=
  Receives.opensAndEnds (state := started) (stream := 1) (fields := c31Fields)
    (decoder := c31Table) (request := some get)
    rfl c31_isFieldBlock (by decide) (by decide) (fun _ h => nomatch h)
    ⟨c31_isRequest, get_supported⟩

theorem settings_sends : Sends hpack asked (.frame (.settings [])) served none := Sends.settings

theorem acknowledgement_sends : Sends hpack served (.frame .settingsAck) acknowledged none :=
  Sends.settingsAck (size := 4096) (rest := []) rfl rfl

theorem response_sends :
    ∃ closed, Sends hpack acknowledged (.block 1 true c51) closed (some (1, found)) ∧
      closed.Closed 1 :=
  ⟨_, Sends.responseWithoutContent (state := acknowledged) (identifier := 1)
    (fields := c51Fields) (encoder := c51Table)
    (stream := ⟨.ended, .none, 65535⟩) rfl rfl rfl (.inl rfl) c51_isFieldBlock c51_isResponse,
    by decide, rfl⟩

/-! What the octets of each frame do. -/

theorem preface_step :
    (Reading.initial hpack).receive hpack clientPreface = (reading (State.initial hpack), []) :=
  Reading.receive_preface rfl rfl rfl

theorem settings_step :
    (reading (State.initial hpack)).receive hpack settingsOctets = (reading started, []) :=
  Reading.receive_frame hpack_unique (reading := reading (State.initial hpack))
    (raw := ⟨4, 0x00, false, 0, []⟩) (frame := .settings []) (receiving := none)
    rfl rfl rfl (isRawFrame_of_read (by decide +kernel)) (by decide)
    (isFrame_iff.2 (by decide)) rfl settings_receives

theorem request_step :
    (reading started).receive hpack requestOctets = (reading asked, [(1, some get)]) :=
  Reading.receive_frame hpack_unique (reading := reading started)
    (raw := ⟨1, 0x05, false, 1, c31⟩) (frame := .headers 1 true true none c31 none)
    (receiving := none)
    rfl rfl rfl (isRawFrame_of_read (by decide +kernel)) (by decide +kernel)
    (isFrame_iff.2 (by decide +kernel)) rfl request_receives

theorem serverSettings_step (connection : Conn) :
    (reading asked).send hpack connection settingsOctets = (reading served, []) :=
  have maySend : MaySend asked (.settings []) := ⟨(fun _ h => nomatch h), by decide⟩
  Reading.send_frame hpack_unique (reading := reading asked) (sending := none) rfl rfl
    maySend (by decide) rfl settings_sends

theorem acknowledgement_step (connection : Conn) :
    (reading served).send hpack connection Frame.settingsAck.encode =
      (reading acknowledged, []) :=
  have maySend : MaySend served .settingsAck := ⟨trivial, by decide⟩
  Reading.send_frame hpack_unique (reading := reading served) (sending := none) rfl rfl
    maySend (by decide) rfl acknowledgement_sends

theorem response_step (connection : Conn) :
    ((reading acknowledged).send hpack connection responseOctets).2 =
      [.resp ⟨connection, 1⟩ found] := by
  obtain ⟨closed, sends, _⟩ := response_sends
  have maySend : MaySend acknowledged (.headers 1 true true none c51 none) :=
    ⟨⟨by decide, by decide, trivial, fun _ h => nomatch h⟩, by decide +kernel⟩
  exact congrArg Prod.snd
    (Reading.send_frame hpack_unique (reading := reading acknowledged) (sending := none)
      rfl rfl maySend (by decide +kernel) rfl sends)

/-- From octets to the HTTP history. The client sends its preface, a SETTINGS frame, and the
request of C.3.1 in a HEADERS frame that ends stream 1. The server sends its SETTINGS frame, the
acknowledgement of the client's, and the response of C.5.1 in a HEADERS frame that ends the
stream. The history has the request, with the authority as its `host`, and then the response. -/
theorem exchange (connection : Conn) :
    h2Of hpack
        [.recv connection clientPreface, .recv connection settingsOctets,
          .recv connection requestOctets, .send connection settingsOctets,
          .send connection Frame.settingsAck.encode, .send connection responseOctets] =
      [.req ⟨connection, 1⟩ get, .resp ⟨connection, 1⟩ found] := by
  show h2Of hpack
      ([] ++ [.recv connection clientPreface] ++ [.recv connection settingsOctets] ++
        [.recv connection requestOctets] ++ [.send connection settingsOctets] ++
        [.send connection Frame.settingsAck.encode] ++ [.send connection responseOctets]) = _
  simp only [h2Of_recv, h2Of_send, readingsAfter_recv, readingsAfter_send, readingsAfter_nil,
    preface_step, settings_step, request_step, serverSettings_step, acknowledgement_step,
    response_step]
  rfl

/-- The server has sent nothing that it may not send, so the history is well-formed. -/
example (connection : Conn) :
    Wf (h2Of hpack
      [.recv connection clientPreface, .recv connection settingsOctets,
        .recv connection requestOctets, .send connection settingsOctets,
        .send connection Frame.settingsAck.encode, .send connection responseOctets]) :=
  (wf_h2Of_iff _).2 (by rw [exchange]; simp)

end Wandler.H2.Tests
