/-
An exchange on one connection, from the octets to the HTTP history, with HPACK as the header
compression. The request and the response are examples of RFC 7541, appendix C.
-/
import Wandler.Http.H2.Run
import Wandler.Http.H2.Tests
import Wandler.Http.Hpack.Encode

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
  ⟨ascii "GET", ascii "/", [field "host" "www.example.com"], [], ascii "HTTP/2.0"⟩

theorem c31_isRequest : IsRequest c31Fields [] get := by
  have h := @IsRequest.request c31Fields [] (ascii "GET") (ascii "/") []
    (some (ascii "www.example.com"))
    ⟨c31Fields, ascii "http", rfl, by decide, .refl _, (Rfc9110.token_iff _).2 (by decide),
      (Rfc3986.scheme_iff _).2 (by decide),
      .origin (.origin (by decide) ((Rfc3986.absolutePath_iff _).2 (by decide))),
      fun value isAuthority => by
        cases isAuthority
        exact (isHostPort_iff _).1 (by decide)⟩
    (by decide) (by decide) (by decide) (by decide)
  exact h

theorem get_supported : Supported .default c31Fields get where
  head := by decide
  scheme := fun scheme sent => (isHttpScheme_iff scheme).1 <|
    (by decide : ∀ f ∈ c31Fields, f.name = ascii ":scheme" → isHttpScheme f.value = true) _ sent rfl
  host := ⟨ascii "www.example.com", by decide, (hasHost_iff _).1 (by decide)⟩
  length := by decide
  body := by decide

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

/-- Without the date, which is the framework's to write. -/
def found : Response :=
  ⟨302, [field "cache-control" "private", field "location" "https://www.example.com"], []⟩

theorem c51_isResponse : IsResponse (ascii "GET") c51Fields [] found := by
  have h := @IsResponse.response (ascii "GET") c51Fields
    [field "cache-control" "private", field "date" "Mon, 21 Oct 2013 20:13:21 GMT",
      field "location" "https://www.example.com"] 302 []
    ⟨ascii "302", rfl, rfl, by decide, by decide⟩ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  exact h

/-! ## The connection, frame by frame -/

/-- The reading of a connection whose client has sent its preface and whole frames, and whose
server has sent whole frames. -/
def reading (state : State hpack.Table) : Reading hpack.Table := { state, prefaced := true }

/-- The client's SETTINGS frame has arrived. The server owes an acknowledgement. -/
def started : State hpack.Table :=
  { State.initial hpack with
    client := { (State.initial hpack).client with started := true, settings := [{}] } }

/-- The request has arrived on stream 1. -/
def asked : State hpack.Table :=
  { started with
    client :=
      { started.client with decoder := c31Table, lastStream := 1 }.setRequest 1
        (.ended (ascii "GET")) }

/-- The server's SETTINGS frame has left. -/
def served : State hpack.Table := { asked with server := { asked.server with started := true } }

/-- The server has acknowledged the client's settings. -/
def acknowledged : State hpack.Table :=
  { served with server := { served.server with acknowledged := 1 } }

def settingsOctets : Bytes := (Frame.settings []).encode
def requestOctets : Bytes := (Frame.headers 1 true true none c31 none).encode
def responseOctets : Bytes := (Frame.headers 1 true true none c51 none).encode

/-! What each piece does, by the rules of `Receives` and `Sends`. A piece of the client gives the
next client's side, and a piece of the server the next server's side. -/

theorem settings_receives :
    Receives .default hpack (State.initial hpack) (.frame (.settings []))
      (.next started.client none) :=
  Receives.settings (next := {}) rfl

theorem request_receives :
    Receives .default hpack started (.block 1 true c31) (.next asked.client (some (1, .ok get))) :=
  Receives.opensAndEnds (state := started) (stream := 1) (fields := c31Fields)
    (decoder := c31Table) (request := .ok get)
    rfl c31_isFieldBlock (by decide) (by decide) ⟨c31_isRequest, get_supported⟩

theorem settings_sends : Sends hpack asked (.frame (.settings [])) served.server [] :=
  Sends.settings (fun _ h => nomatch h)

theorem acknowledgement_sends :
    Sends hpack served (.frame .settingsAck) acknowledged.server [] :=
  Sends.settingsAck rfl (by decide)

theorem response_sends :
    ∃ answered, Sends hpack acknowledged (.block 1 true c51) answered
        [(1, .head 302 found.fields), (1, .ended found)] ∧
      answered.responses 1 = .ended :=
  ⟨_, Sends.responseWithoutContent (state := acknowledged) (stream := 1)
    (method := ascii "GET") (fields := c51Fields) (encoder := c51Table) rfl
    ⟨by decide, ⟨.ended (ascii "GET"), rfl, trivial, rfl⟩, by decide⟩ rfl c51_isFieldBlock
    (.inl (by decide)) c51_isResponse,
    rfl⟩

/-! What the octets of each frame do. -/

theorem preface_step :
    (Reading.initial hpack).receive .default hpack clientPreface =
      (reading (State.initial hpack), []) :=
  Reading.receive_preface rfl rfl rfl

theorem settings_step :
    (reading (State.initial hpack)).receive .default hpack settingsOctets = (reading started, []) :=
  Reading.receive_frame hpack_unique (reading := reading (State.initial hpack))
    (raw := ⟨4, 0x00, false, 0, []⟩) (frame := .settings []) (receiving := none)
    rfl rfl rfl (isRawFrame_of_read (by decide +kernel)) (by decide)
    (isFrame_iff.2 (by decide)) rfl settings_receives

theorem request_step :
    (reading started).receive .default hpack requestOctets = (reading asked, [(1, .ok get)]) :=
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
  obtain ⟨answered, sends, _⟩ := response_sends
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
    h2Of .default hpack
        [.recv connection clientPreface, .recv connection settingsOctets,
          .recv connection requestOctets, .send connection settingsOctets,
          .send connection Frame.settingsAck.encode, .send connection responseOctets] =
      [.req ⟨connection, 1⟩ get, .resp ⟨connection, 1⟩ found] := by
  show h2Of .default hpack
      ([] ++ [.recv connection clientPreface] ++ [.recv connection settingsOctets] ++
        [.recv connection requestOctets] ++ [.send connection settingsOctets] ++
        [.send connection Frame.settingsAck.encode] ++ [.send connection responseOctets]) = _
  simp only [h2Of_recv, h2Of_send, readingsAfter_recv, readingsAfter_send, readingsAfter_nil,
    preface_step, settings_step, request_step, serverSettings_step, acknowledgement_step,
    response_step]
  rfl

/-- The server has sent nothing that it may not send, so the history is well-formed. -/
example (connection : Conn) :
    Wf (h2Of .default hpack
      [.recv connection clientPreface, .recv connection settingsOctets,
        .recv connection requestOctets, .send connection settingsOctets,
        .send connection Frame.settingsAck.encode, .send connection responseOctets]) :=
  (wf_h2Of_iff _).2 (by rw [exchange]; simp)

/-! ## The history, run

`h2Run` is `h2Of` with HPACK as a program (`h2Run_eq`). So these lines say what `h2Of` is for
some octets. -/

/-- In these tests a number is the connection of that number in the first run of the first
node. -/
local instance (n : Nat) : OfNat Conn n := ⟨⟨⟨0, 0⟩, BitVec.ofNat 64 n⟩⟩

-- The exchange above. How the octets are cut into network events does not matter: here all
-- octets of the client arrive at once, and those of the server are cut in the middle of a frame.
#guard h2Run .default
    [.recv 7 (clientPreface ++ settingsOctets ++ requestOctets),
      .send 7 (settingsOctets ++ Frame.settingsAck.encode ++ responseOctets.take 20),
      .send 7 (responseOctets.drop 20)] =
  [.req ⟨7, 1⟩ get, .resp ⟨7, 1⟩ found]

-- 3.4: octets that are not the client's preface are a connection error. Nothing arrives.
#guard h2Run .default [.recv 7 (ascii "GET / HTTP/1.1\r\nHost: example.org\r\n\r\n")] = []
#guard h2Run .default [.recv 7 (settingsOctets ++ requestOctets)] = []
-- 3.4: the first frame of the client is a SETTINGS frame.
#guard h2Run .default [.recv 7 (clientPreface ++ requestOctets)] = []

/-- A frame with the fields of a header section, as the encoder of
`Wandler/Http/Hpack/Encode.lean` writes them. -/
def headers (stream : Nat) (endStream : Bool) (fields : List Field) : Bytes :=
  (Frame.headers stream endStream true none (Hpack.encode fields) none).encode

def post : List Field :=
  asks "POST" "/notes" (some "example.org") [field "content-length" "2"]

-- 8.1: a request with content: a HEADERS frame, and a DATA frame that ends the stream. The
-- request arrives with the last octet of the DATA frame.
#guard h2Run .default
    [.recv 7 (clientPreface ++ settingsOctets ++ headers 1 false post),
      .recv 7 ((Frame.data 1 true (ascii "hi") none).encode.take 10)] = []
#guard h2Run .default
    [.recv 7 (clientPreface ++ settingsOctets ++ headers 1 false post ++
      (Frame.data 1 true (ascii "hi") none).encode)] =
  [.req ⟨7, 1⟩ ⟨ascii "POST", ascii "/notes",
    [field "host" "example.org", field "content-length" "2"], ascii "hi", ascii "HTTP/2.0"⟩]
-- 8.1.1: content that is not as long as `content-length` says. The message is no request.
#guard h2Run .default
    [.recv 7 (clientPreface ++ settingsOctets ++ headers 1 false post ++
      (Frame.data 1 true (ascii "hello") none).encode)] =
  [.bad ⟨7, 1⟩ .malformed]
-- What Wandler refuses (`Supported`): a request without a host.
#guard h2Run .default
    [.recv 7 (clientPreface ++ settingsOctets ++ headers 1 true (asks "GET" "/" none []))] =
  [.bad ⟨7, 1⟩ .malformed]

/-! ## Messages that are too long

The server has limits on the header section and on the content. A message that exceeds one is
refused with the reason, as soon as that is clear: the client need not have ended it. -/

/-- At most 200 octets of header section, and 3 of content. -/
def small : Limits := { head := 200, body := 3 }

/-- The client's preface, its SETTINGS frame, and these frames. -/
def connected (frames : Bytes) : Bytes := clientPreface ++ settingsOctets ++ frames

/-- A POST request with a field of `length` octets. -/
def upload (length : Nat) : List Field :=
  asks "POST" "/" (some "a.org") [⟨ascii "x", List.replicate length 97⟩]

-- 6.5.2: the size of the section counts 32 octets for each of its five fields.
#guard Hpack.listSize (upload 0) = 5 * 32 + (7 + 4) + (7 + 5) + (10 + 5) + (5 + 1) + 1
#guard Hpack.listSize (upload 0) = 205
#guard Hpack.listSize (upload 10) = 215

def content (endStream : Bool) (data : String) : Bytes :=
  (Frame.data 1 endStream (ascii data) none).encode

/-- The limits for which `upload 10` is as long as it may be. -/
def exact : Limits := { head := 215, body := 3 }

-- A section that is too long is refused when its frame has arrived. Nothing that follows on the
-- stream is an event.
#guard h2Run small [.recv 7 (connected (headers 1 false (upload 10)))] = [.bad ⟨7, 1⟩ .headTooLong]
#guard h2Run small [.recv 7 (connected (headers 1 false (upload 10) ++ content true "abcd"))] =
  [.bad ⟨7, 1⟩ .headTooLong]
#guard h2Run small [.recv 7 (connected (headers 1 true (upload 10)))] = [.bad ⟨7, 1⟩ .headTooLong]
#guard (h2Run exact [.recv 7 (connected (headers 1 true (upload 10)))]).length = 1
#guard (h2Run exact [.recv 7 (connected (headers 1 true (upload 10)))]).all fun event =>
  match event with | .req _ _ => true | _ => false
#guard h2Run exact [.recv 7 (connected (headers 1 true (upload 11)))] = [.bad ⟨7, 1⟩ .headTooLong]
-- Content that is too long is refused when the frame that exceeds the limit has arrived.
#guard h2Run exact
    [.recv 7 (connected (headers 1 false (upload 0) ++ content false "ab" ++ content false "cd"))] =
  [.bad ⟨7, 1⟩ .bodyTooLong]
#guard h2Run exact [.recv 7 (connected (headers 1 false (upload 0) ++ content true "abcd"))] =
  [.bad ⟨7, 1⟩ .bodyTooLong]
#guard h2Run exact
    [.recv 7 (connected (headers 1 false (upload 0) ++ content false "ab" ++ content false "c"))] =
  []
-- The server may answer at once, before the client has ended the message (8.1).
#guard h2Run exact
    [.recv 7 (connected (headers 1 false (upload 0) ++ content false "abcd")),
      .send 7 (settingsOctets ++ headers 1 false (responseSection (.refusal .bodyTooLong)) ++
        (Frame.data 1 true (Response.refusal .bodyTooLong).body none).encode),
      .recv 7 (content true "e")] =
  [.bad ⟨7, 1⟩ .bodyTooLong, .resp ⟨7, 1⟩ (.refusal .bodyTooLong)]
-- 8.1: "a server MAY request that the client abort transmission of a request without error by sending
-- a RST_STREAM with an error code of NO_ERROR after sending a complete response". The client is free
-- to send the rest all the same.
#guard h2Run exact
    [.recv 7 (connected (headers 1 false (upload 0) ++ content false "abcd")),
      .send 7 (settingsOctets ++ headers 1 false (responseSection (.refusal .bodyTooLong)) ++
        (Frame.data 1 true (Response.refusal .bodyTooLong).body none).encode ++
        (Frame.rstStream 1 0).encode),
      .recv 7 (content true "e" ++ headers 3 false (upload 10)),
      .recv 7 (content true "abc")] =
  [.bad ⟨7, 1⟩ .bodyTooLong, .resp ⟨7, 1⟩ (.refusal .bodyTooLong)]
-- It may not before that is clear.
#guard (h2Run exact
    [.recv 7 (connected (headers 1 false (upload 0) ++ content false "abc")),
      .send 7 (settingsOctets ++ headers 1 false (responseSection (.refusal .bodyTooLong)))]
    ).getLast? = some (.junk ⟨7, 0⟩)
-- 4.3: the section that is refused is decoded all the same, because a later one may refer to it.
-- The first one is that of RFC 7541, C.3.1, and a long field. The second one takes its authority
-- from the table, where the first one has put it.
#guard h2Run small
    [.recv 7 (connected
      ((Frame.headers 1 false true none (c31 ++ Hpack.encodeField (field "x" "0123456789"))
          none).encode ++
        (Frame.headers 3 true true none (hex "8286 84be") none).encode))] =
  [.bad ⟨7, 1⟩ .headTooLong, .req ⟨7, 3⟩ get]

/-- A trailer section with the size 33 + `length`. -/
def trailer (length : Nat) : Bytes := headers 1 true [⟨ascii "x", List.replicate length 97⟩]

-- 6.5.2: a trailer section has the limit of the header section, by itself: here 215.
#guard (h2Run exact
    [.recv 7 (connected (headers 1 false (upload 10) ++ trailer 182))]).length = 1
#guard (h2Run exact
    [.recv 7 (connected (headers 1 false (upload 10) ++ trailer 182))]).all fun event =>
  match event with | .req _ _ => true | _ => false
#guard h2Run exact [.recv 7 (connected (headers 1 false (upload 10) ++ trailer 183))] =
  [.bad ⟨7, 1⟩ .headTooLong]
#guard h2Run .default [.recv 7 (connected
    (headers 1 false (upload 0) ++ headers 1 true [field ":path" "/"]))] = [.bad ⟨7, 1⟩ .malformed]

/-! ## 100 Continue

RFC 9110, 10.1.1: a client that sends `expect: 100-continue` may wait for 100 Continue before it
sends the content. The server may send it once, before the response. It is no event. -/

/-- A request whose client may wait. -/
def careful : List Field := asks "POST" "/" (some "a.org") [field "expect" "100-Continue"]

/-- The request, as a handler gets it. -/
def carefulRequest (body : String) : Request :=
  ⟨ascii "POST", ascii "/", [field "host" "a.org", field "expect" "100-Continue"], ascii body,
    ascii "HTTP/2.0"⟩

/-- 100 Continue on stream 1. -/
def goOn : Bytes := headers 1 false continueSection

/-- The response to the request on stream 1, and nothing that the server sends before it. -/
def answer : Bytes :=
  headers 1 false (responseSection ⟨200, [], ascii "ok"⟩) ++ content true "ok"

def answered : Event := .resp ⟨7, 1⟩ ⟨200, [defaultType], ascii "ok"⟩

-- The client sends the header section and waits. The server asks for the content, and answers.
#guard h2Run .default
    [.recv 7 (connected (headers 1 false careful)), .send 7 (settingsOctets ++ goOn),
      .recv 7 (content true "data"), .send 7 answer] =
  [.req ⟨7, 1⟩ (carefulRequest "data"), answered]
-- The client has not waited, and the server does not know yet. It may send 100 Continue when some
-- of the content has arrived, and when all of it has.
#guard h2Run .default
    [.recv 7 (connected (headers 1 false careful ++ content false "da")),
      .send 7 (settingsOctets ++ goOn), .recv 7 (content true "ta"), .send 7 answer] =
  [.req ⟨7, 1⟩ (carefulRequest "data"), answered]
#guard h2Run .default
    [.recv 7 (connected (headers 1 false careful ++ content true "data")),
      .send 7 (settingsOctets ++ goOn), .send 7 answer] =
  [.req ⟨7, 1⟩ (carefulRequest "data"), answered]
-- So it is if the client has reset the stream, or has sent more than the limit.
#guard h2Run .default
    [.recv 7 (connected (headers 1 false careful ++ (Frame.rstStream 1 8).encode)),
      .send 7 (settingsOctets ++ goOn)] = []
#guard h2Run ⟨65536, 3, 0⟩
    [.recv 7 (connected (headers 1 false careful ++ content false "data")),
      .send 7 (settingsOctets ++ goOn ++
        headers 1 false (responseSection (.refusal .bodyTooLong)) ++
        (Frame.data 1 true (Response.refusal .bodyTooLong).body none).encode)] =
  [.bad ⟨7, 1⟩ .bodyTooLong, .resp ⟨7, 1⟩ (.refusal .bodyTooLong)]
-- The server may answer without it.
#guard h2Run .default
    [.recv 7 (connected (headers 1 false careful ++ content true "data")),
      .send 7 (settingsOctets ++ answer)] = [.req ⟨7, 1⟩ (carefulRequest "data"), answered]

/-- The history has junk if the server sends `sent` after its SETTINGS frame, and the client has
sent `received` after its own. -/
def junk (received sent : Bytes) : Bool :=
  (h2Run ⟨300, 1048576, 0⟩ [.recv 7 (connected received), .send 7 (settingsOctets ++ sent)]
    ).contains (.junk ⟨7, 0⟩)

#guard !junk (headers 1 false careful) goOn
-- Not twice, not with or after the response, and not with END_STREAM.
#guard junk (headers 1 false careful) (goOn ++ goOn)
#guard !junk (headers 1 false careful ++ content true "data") (goOn ++ answer)
#guard junk (headers 1 false careful ++ content true "data") (answer ++ goOn)
#guard junk (headers 1 false careful ++ content true "data")
  (headers 1 false (responseSection ⟨200, [], ascii "ok"⟩) ++ goOn)
#guard junk (headers 1 false careful) (headers 1 true continueSection)
-- Not if the client does not wait: it has no expectation, no content follows, or the header section
-- is too long.
#guard junk (headers 1 false post) goOn
#guard junk (headers 1 true careful) goOn
#guard junk (headers 1 false (careful ++ [⟨ascii "x", List.replicate 200 97⟩])) goOn
-- Not on another stream, not before the SETTINGS frame, and not after the server has reset the
-- stream.
#guard junk (headers 1 false careful ++ headers 3 false post) (headers 3 false continueSection)
#guard (h2Run .default [.recv 7 (connected (headers 1 false careful)), .send 7 goOn]).contains
  (.junk ⟨7, 0⟩)
#guard junk (headers 1 false careful) ((Frame.rstStream 1 0).encode ++ goOn)
-- No other interim response, and no response before the message has ended.
#guard junk (headers 1 false careful) (headers 1 false [field ":status" "103"])
#guard junk (headers 1 false careful) (headers 1 false [field ":status" "100", field "a" "b"])
#guard junk (headers 1 false careful) answer

/-! Rules for the server that the client cannot see from one frame alone. -/

/-- A request without content on each of these streams. -/
def gets (streams : List Nat) : Bytes :=
  streams.flatMap fun stream => headers stream true (asks "GET" "/" (some "example.org") [])

/-- The header section of a response whose content has five octets, and content of it. -/
def fiveOctets : Bytes := headers 1 false (responseSection ⟨200, [], ascii "hello"⟩)
def someOf (data : String) : Bytes := (Frame.data 1 false (ascii data) none).encode

-- 8.1.1: content, as long as the whole can still be a response (`Sends.content`).
#guard !junk (gets [1]) (fiveOctets ++ someOf "hel" ++ someOf "lo" ++ someOf "")
#guard junk (gets [1]) (fiveOctets ++ someOf "hel" ++ someOf "lo!")
-- 8.7: REFUSED_STREAM, and GOAWAY without the stream, only before the response has begun.
#guard !junk (gets [1]) (Frame.rstStream 1 7).encode
#guard junk (gets [1]) (fiveOctets ++ (Frame.rstStream 1 7).encode)
#guard !junk (gets [1]) (fiveOctets ++ (Frame.rstStream 1 2).encode)
#guard !junk (gets [1, 3]) (fiveOctets ++ (Frame.goaway 1 0 []).encode)
#guard junk (gets [1, 3]) (fiveOctets ++ (Frame.goaway 0 0 []).encode)
-- 6.9.1: the window of the client has at most 2^31-1 octets. It starts with 65535, and the content of
-- the client makes it smaller.
#guard !junk [] (Frame.windowUpdate 0 (2 ^ 31 - 65536)).encode
#guard junk [] (Frame.windowUpdate 0 (2 ^ 31 - 65535)).encode
#guard !junk (headers 1 false post ++ content true "hi") (Frame.windowUpdate 0 (2 ^ 31 - 65534)).encode
#guard junk (headers 1 false post ++ content true "hi") (Frame.windowUpdate 0 (2 ^ 31 - 65533)).encode

-- 4.3.1: a response enters a field into the table, and the next one refers to it. In between the
-- server acknowledges that the client has made the table smaller and larger again. Then the block has
-- to begin with the smaller size (RFC 7541, 4.2).
def lowered (between : Bytes) (block : Bytes) : Bool :=
  let sized (size : Nat) := (Frame.settings [(0x01, size)]).encode
  let response (stream : Nat) (block : Bytes) := (Frame.headers stream true true none block none).encode
  junk (gets [1, 3] ++ sized 0 ++ sized 4096)
    (Frame.settingsAck.encode ++ response 1 (hex "88 40 01 61 01 62") ++ between ++ response 3 block)
#guard !lowered [] (hex "88 be")
#guard lowered (Frame.settingsAck.encode ++ Frame.settingsAck.encode) (hex "88 be")
#guard lowered (Frame.settingsAck.encode ++ Frame.settingsAck.encode) (hex "88")
#guard !lowered (Frame.settingsAck.encode ++ Frame.settingsAck.encode) (hex "20 3f e1 1f 88")
-- A block that begins with the size 0 is right in every case: so does `Hpack.encode`.
#guard !lowered (Frame.settingsAck.encode ++ Frame.settingsAck.encode)
  (Hpack.encode (responseSection ⟨204, [], []⟩))

def ok (body : String) : List Field :=
  responseSection ⟨200, [], ascii body⟩

/-- The client's preface, its SETTINGS frame, and one request for `/` with this method. -/
def oneRequest (method : String) : Bytes :=
  clientPreface ++ settingsOctets ++ headers 1 true (asks method "/" (some "example.org") [])

-- 8.1.1, RFC 9110, 9.3.2: the response to HEAD is the response to GET without its content. The
-- server writes the header section of the response with the content "hello", and no DATA frame.
-- The history has the response without the content, and with its type (`Response.onWire`, as for
-- HTTP/1.1).
#guard h2Run .default
    [.recv 7 (oneRequest "HEAD"), .send 7 (settingsOctets ++ headers 1 true (ok "hello"))] =
  [.req ⟨7, 1⟩ ⟨ascii "HEAD", ascii "/", [field "host" "example.org"], [], ascii "HTTP/2.0"⟩,
    .resp ⟨7, 1⟩ ⟨200, [defaultType], []⟩]
-- The same octets are no response to GET: the content is missing.
#guard (h2Run .default
    [.recv 7 (oneRequest "GET"), .send 7 (settingsOctets ++ headers 1 true (ok "hello"))]
    ).getLast? = some (.junk ⟨7, 0⟩)
-- Content in a response to HEAD is junk.
#guard (h2Run .default
    [.recv 7 (oneRequest "HEAD"),
      .send 7 (settingsOctets ++ headers 1 false (ok "hello") ++
        (Frame.data 1 true (ascii "hello") none).encode)]).getLast? = some (.junk ⟨7, 0⟩)
-- RFC 9110, 8.6: a response with the status 204 has no content and no `content-length`.
#guard h2Run .default
    [.recv 7 (oneRequest "GET"),
      .send 7 (settingsOctets ++ headers 1 true (responseSection ⟨204, [], []⟩))] =
  [.req ⟨7, 1⟩ ⟨ascii "GET", ascii "/", [field "host" "example.org"], [], ascii "HTTP/2.0"⟩,
    .resp ⟨7, 1⟩ ⟨204, [], []⟩]
#guard (h2Run .default
    [.recv 7 (oneRequest "GET"),
      .send 7 (settingsOctets ++
        headers 1 true [field ":status" "204", field "content-length" "0"])]).getLast? =
  some (.junk ⟨7, 0⟩)

/-- The client's preface, its SETTINGS frame, and two requests, on the streams 1 and 3. -/
def twoRequests : Bytes :=
  clientPreface ++ settingsOctets ++ headers 1 true (asks "GET" "/a" (some "example.org") []) ++
    headers 3 true (asks "GET" "/b" (some "example.org") [])

-- 5: the streams of a connection are independent. The server answers the second request first,
-- which HTTP/1.1 does not allow (`InOrder`). The history is well-formed.
#guard h2Run .default
    [.recv 7 twoRequests,
      .send 7 (settingsOctets ++ headers 3 false (ok "b") ++
        (Frame.data 3 true (ascii "b") none).encode ++ headers 1 true (ok ""))] =
  [.req ⟨7, 1⟩ ⟨ascii "GET", ascii "/a", [field "host" "example.org"], [], ascii "HTTP/2.0"⟩,
    .req ⟨7, 3⟩ ⟨ascii "GET", ascii "/b", [field "host" "example.org"], [], ascii "HTTP/2.0"⟩,
    .resp ⟨7, 3⟩ ⟨200, [defaultType], ascii "b"⟩, .resp ⟨7, 1⟩ ⟨200, [defaultType], []⟩]

-- What the server may not send is junk: a response before its SETTINGS frame, a response on a
-- stream without a request, a second response on a stream, and octets that are no frame that a
-- sender writes.
#guard h2Run .default [.recv 7 twoRequests, .send 7 (headers 1 true (ok ""))] =
  [.req ⟨7, 1⟩ ⟨ascii "GET", ascii "/a", [field "host" "example.org"], [], ascii "HTTP/2.0"⟩,
    .req ⟨7, 3⟩ ⟨ascii "GET", ascii "/b", [field "host" "example.org"], [], ascii "HTTP/2.0"⟩,
    .junk ⟨7, 0⟩]
#guard h2Run .default [.recv 7 (clientPreface ++ settingsOctets),
    .send 7 (settingsOctets ++ headers 1 true (ok ""))] = [.junk ⟨7, 0⟩]
#guard (h2Run .default [.recv 7 twoRequests,
    .send 7 (settingsOctets ++ headers 1 true (ok "") ++ headers 1 true (ok ""))]).getLast? =
  some (.junk ⟨7, 0⟩)
#guard (h2Run .default
    [.recv 7 twoRequests, .send 7 (settingsOctets ++ hex "000000 04 00 80000000")]
    ).getLast? = some (.junk ⟨7, 0⟩)

-- 6.4: the client resets a stream whose request has arrived. The server may still answer it: it
-- may not have read the RST_STREAM frame yet ("Where the rules are lenient" in `Connection.lean`).
#guard (h2Run .default [.recv 7 (twoRequests ++ (Frame.rstStream 1 8).encode),
    .send 7 (settingsOctets ++ headers 1 true (ok ""))]).getLast? =
  some (.resp ⟨7, 1⟩ ⟨200, [defaultType], []⟩)
-- A stream that the client resets before its request is complete has no request. A response on
-- it is junk.
#guard h2Run .default
    [.recv 7 (clientPreface ++ settingsOctets ++ headers 1 false post ++
      (Frame.rstStream 1 8).encode ++ (Frame.data 1 true (ascii "hi") none).encode),
      .send 7 (settingsOctets ++ headers 1 true (ok ""))] =
  [.junk ⟨7, 0⟩]
-- A stream that the server has reset: a request that is complete after that does not arrive.
#guard h2Run .default
    [.recv 7 (clientPreface ++ settingsOctets ++ headers 1 false post),
      .send 7 (settingsOctets ++ (Frame.rstStream 1 7).encode),
      .recv 7 (Frame.data 1 true (ascii "hi") none).encode] = []

/-- A SETTINGS frame of the client with SETTINGS_INITIAL_WINDOW_SIZE = 0: the server may send no
content. -/
def noWindow : Bytes := (Frame.settings [(4, 0)]).encode

-- 6.5.3: the settings of the client bind the server when it has acknowledged them. Before that,
-- it may send content as before.
#guard (h2Run .default
    [.recv 7 (oneRequest "GET" ++ noWindow),
      .send 7 (settingsOctets ++ headers 1 false (ok "b") ++
        (Frame.data 1 true (ascii "b") none).encode)]).getLast? =
  some (.resp ⟨7, 1⟩ ⟨200, [defaultType], ascii "b"⟩)
-- After the acknowledgement of both SETTINGS frames of the client, content is junk.
#guard (h2Run .default
    [.recv 7 (oneRequest "GET" ++ noWindow),
      .send 7 (settingsOctets ++ Frame.settingsAck.encode ++ Frame.settingsAck.encode ++
        headers 1 false (ok "b") ++ (Frame.data 1 true (ascii "b") none).encode)]).getLast? =
  some (.junk ⟨7, 0⟩)
-- An acknowledgement of settings that have not arrived is junk.
#guard (h2Run .default
    [.recv 7 (oneRequest "GET"),
      .send 7 (settingsOctets ++ Frame.settingsAck.encode ++ Frame.settingsAck.encode)]
    ).getLast? = some (.junk ⟨7, 0⟩)
-- 3.4: the server may announce SETTINGS_MAX_CONCURRENT_STREAMS, and no setting that changes what
-- a frame of the client means.
#guard h2Run .default [.recv 7 (oneRequest "GET"), .send 7 (Frame.settings [(3, 100)]).encode] =
  [.req ⟨7, 1⟩ ⟨ascii "GET", ascii "/", [field "host" "example.org"], [], ascii "HTTP/2.0"⟩]
#guard (h2Run .default [.recv 7 (oneRequest "GET"), .send 7 (Frame.settings [(5, 32768)]).encode]
    ).getLast? = some (.junk ⟨7, 0⟩)

-- Two connections do not see each other.
#guard h2Run .default
    [.recv 7 (clientPreface ++ settingsOctets), .recv 8 (clientPreface ++ settingsOctets),
      .recv 8 (headers 1 true (asks "GET" "/b" (some "example.org") [])),
      .recv 7 (headers 1 true (asks "GET" "/a" (some "example.org") []))] =
  [.req ⟨8, 1⟩ ⟨ascii "GET", ascii "/b", [field "host" "example.org"], [], ascii "HTTP/2.0"⟩,
    .req ⟨7, 1⟩ ⟨ascii "GET", ascii "/a", [field "host" "example.org"], [], ascii "HTTP/2.0"⟩]

end Wandler.H2.Tests
