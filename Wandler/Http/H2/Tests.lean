/-
Examples of HTTP/2 frames, checked when this file is compiled.
-/
import Wandler.Http.FieldAgree
import Wandler.Http.H2.Read
import Wandler.Http.H2.Connection
import Wandler.Http.H2.History
import Wandler.Http.H2.ReadMessage

namespace Wandler.H2.Tests

/-- Octets, written in hexadecimal. -/
def hex (s : String) : Bytes :=
  let digits := s.toList.filter (· ≠ ' ') |>.map fun c =>
    if c.isDigit then c.toNat - 48 else c.toLower.toNat - 87
  let rec pairs : List Nat → Bytes
    | high :: low :: rest => BitVec.ofNat 8 (high * 16 + low) :: pairs rest
    | _ => []
  pairs digits

#guard hex "00 0a ff" = [0x00, 0x0a, 0xff]

/-! What a client sends first: its preface, and a SETTINGS frame (3.4). -/

#guard clientPreface = hex "505249202a20485454502f322e300d0a0d0a534d0d0a0d0a"

-- An empty SETTINGS frame, and what follows it.
#guard read (hex "000000 04 00 00000000" ++ hex "ff") = some (.ok (.settings []), hex "ff")
-- MAX_CONCURRENT_STREAMS = 100 and INITIAL_WINDOW_SIZE = 65536.
#guard read (hex "00000c 04 00 00000000 0003 00000064 0004 00010000") =
  some (.ok (.settings [(3, 100), (4, 65536)]), [])
#guard read (hex "000000 04 01 00000000") = some (.ok .settingsAck, [])

-- A frame is not read before its last octet.
#guard read (hex "000000 04 00 000000") = none
#guard read (hex "000008 06 00 00000000 01020304050607") = none

/-! A request without content: one HEADERS frame with END_STREAM and END_HEADERS (8.8.1). The
fragment is `:method: GET`, `:scheme: http`, `:path: /` from the static table of HPACK. -/

#guard read (hex "000003 01 05 00000001 828684") =
  some (.ok (.headers 1 true true none (hex "828684") none), [])

-- The reserved bit and an unused flag are ignored (4.1).
#guard read (hex "000003 01 45 80000001 828684") =
  some (.ok (.headers 1 true true none (hex "828684") none), [])

-- With padding and a priority: Pad Length 2, exclusive dependency on stream 3, weight 16.
#guard read (hex "00000b 01 2c 00000005 02 80000003 0f 828684 0000") =
  some (.ok (.headers 5 false true (some ⟨true, 3, 0x0f⟩) (hex "828684") (some (hex "0000"))), [])

/-! DATA (6.1). -/

#guard read (hex "000005 00 01 00000001 68656c6c6f") =
  some (.ok (.data 1 true (ascii "hello") none), [])
-- Padding counts for the length of the payload, and for flow control.
#guard read (hex "000009 00 08 00000001 03 68656c6c6f 000000") =
  some (.ok (.data 1 false (ascii "hello") (some (hex "000000"))), [])
#guard (Frame.data 1 false (ascii "hello") (some (hex "000000"))).payloadLength = 9

/-! The other frames. -/

#guard read (hex "000005 02 00 00000003 00000001 ff") =
  some (.ok (.priority 3 ⟨false, 1, 0xff⟩), [])
#guard read (hex "000004 03 00 00000001 00000008") = some (.ok (.rstStream 1 8), [])
#guard read (hex "000008 06 01 00000000 0102030405060708") =
  some (.ok (.ping true (hex "0102030405060708")), [])
#guard read (hex "00000a 07 00 00000000 00000005 00000001 6f6b") =
  some (.ok (.goaway 5 1 (ascii "ok")), [])
#guard read (hex "000004 08 00 00000000 00010000") = some (.ok (.windowUpdate 0 65536), [])
#guard read (hex "000002 09 04 00000001 8284") = some (.ok (.continuation 1 true (hex "8284")), [])
#guard read (hex "000001 f0 00 00000001 00") = some (.ok (.unknown 0xf0 1 (hex "00")), [])

/-! Frames that a receiver refuses (6, 4.2). -/

-- DATA on stream 0, and padding that is longer than the rest of the payload.
#guard read (hex "000000 00 00 00000000") = some (.error (.connection .protocolError), [])
#guard read (hex "000002 00 08 00000001 02 00") = some (.error (.connection .protocolError), [])
-- PRIORITY of a wrong size is an error of its stream only.
#guard read (hex "000004 02 00 00000003 00000001") = some (.error (.stream 3 .frameSizeError), [])
#guard read (hex "000003 03 00 00000001 000000") = some (.error (.connection .frameSizeError), [])
#guard read (hex "000000 04 00 00000001") = some (.error (.connection .protocolError), [])
#guard read (hex "000005 04 00 00000000 0003000000") =
  some (.error (.connection .frameSizeError), [])
#guard read (hex "000006 04 01 00000000 000300000064") =
  some (.error (.connection .frameSizeError), [])
#guard read (hex "000007 06 00 00000000 01020304050607") =
  some (.error (.connection .frameSizeError), [])
-- A window increment of 0: an error of the stream, or of the connection for stream 0.
#guard read (hex "000004 08 00 00000003 00000000") = some (.error (.stream 3 .protocolError), [])
#guard read (hex "000004 08 00 00000000 80000000") =
  some (.error (.connection .protocolError), [])
#guard read (hex "000000 09 04 00000000") = some (.error (.connection .protocolError), [])

/-! What a sender writes is read back. -/

def sample : List Frame :=
  [.data 1 true (ascii "hello") none,
   .data 3 false (ascii "hello") (some (hex "0000")),
   .headers 1 true true none (hex "828684") none,
   .headers 5 false false (some ⟨true, 3, 0x0f⟩) (hex "828684") (some (hex "00")),
   .priority 3 ⟨false, 1, 0xff⟩,
   .rstStream 1 8,
   .settings [(3, 100), (4, 65536)],
   .settingsAck,
   .pushPromise 1 true 2 (hex "828684") none,
   .ping false (hex "0102030405060708"),
   .goaway 5 0 [],
   .windowUpdate 0 1,
   .windowUpdate 7 (2 ^ 31 - 1),
   .continuation 1 true (hex "8284")]

#guard sample.all fun frame => read frame.encode = some (.ok frame, [])
#guard (Frame.settings []).encode = hex "000000 04 00 00000000"
#guard (Frame.headers 1 true true none (hex "828684") none).encode =
  hex "000003 01 05 00000001 828684"

/-! ## Messages (section 8) -/

def field (name value : String) : Field := ⟨ascii name, ascii value⟩

/-- 8.8.1: the request `GET /resource` with `Host: example.org` and `Accept: image/jpeg`. -/
def requestFields : List Field :=
  [field ":method" "GET", field ":scheme" "https", field ":authority" "example.org",
    field ":path" "/resource", field "host" "example.org", field "accept" "image/jpeg"]

def request : Request :=
  { method := ascii "GET", target := ascii "/resource"
    fields := [field "host" "example.org", field "accept" "image/jpeg"]
    body := [], proto := ascii "HTTP/2.0" }

theorem requestFields_isRequest : IsRequest requestFields [] request := by
  have h := @IsRequest.request requestFields
    [field "host" "example.org", field "accept" "image/jpeg"]
    (ascii "GET") (ascii "/resource") [] (some (ascii "example.org"))
    ⟨[field ":method" "GET", field ":scheme" "https", field ":authority" "example.org",
        field ":path" "/resource"], ascii "https", rfl, by decide,
      .cons _ (.cons _ (.swap _ _ _)), (Rfc9110.token_iff _).2 (by decide),
      (Rfc3986.scheme_iff _).2 (by decide),
      .origin (.origin (by decide) ((Rfc3986.absolutePath_iff _).2 (by decide))),
      fun value isAuthority => by
        cases isAuthority
        exact (isHostPort_iff _).1 (by decide)⟩
    (by decide) (by decide) (by decide) (by decide)
  exact h

theorem request_supported : Supported .default requestFields request where
  head := by decide
  scheme := fun scheme sent => (isHttpScheme_iff scheme).1 <|
    (by decide : ∀ f ∈ requestFields, f.name = ascii ":scheme" → isHttpScheme f.value = true) _ sent rfl
  host := ⟨ascii "example.org", by decide, (hasHost_iff _).1 (by decide)⟩
  length := by decide
  body := by decide

-- With a field of HTTP/1.1, with a name in upper case, with a wrong length, or with a `host` that
-- is not the authority, a message is no request.
#guard ¬ HostAgrees (some (ascii "example.org")) [field "host" "example.com"]
#guard HostAgrees (some (ascii "example.org")) [field "host" "EXAMPLE.org"]
#guard ¬ NoConnectionFields [field "connection" "close"]
#guard ¬ NoConnectionFields [field "te" "gzip"]
#guard NoConnectionFields [field "te" "trailers"]
#guard ¬ ValidField (field "Accept" "image/jpeg")
#guard ¬ ContentLengthIs [field "content-length" "3"] 2

-- Cookies arrive in pieces, and a handler gets one field (8.2.3).
#guard joinCookies [field "cookie" "a=b", field "accept" "x", field "cookie" "c=d"] =
  [field "cookie" "a=b; c=d", field "accept" "x"]

/-- A response without content. -/
def responseFields : List Field := [field ":status" "200", field "content-length" "0"]

theorem responseFields_isResponse :
    IsResponse (ascii "GET") responseFields [] ⟨200, [], []⟩ := by
  have h := @IsResponse.response (ascii "GET") responseFields [field "content-length" "0"] 200 []
    ⟨ascii "200", rfl, rfl, by decide, by decide⟩ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  exact h

/-! The functions `readRequest` and `readResponse` compute the relations (`readRequest_iff`,
`readResponse_iff`), so these lines are about `IsRequest`, `Supported` and `IsResponse`. -/

#guard readRequest .default requestFields [] = .ok request
#guard readResponse (ascii "GET") responseFields [] = some ⟨200, [], []⟩

/-- The fields of a request for `path`, with an authority and other fields. -/
def asks (method path : String) (authority : Option String) (regular : List Field) :
    List Field :=
  [field ":method" method, field ":scheme" "https"] ++
    (authority.toList.map (field ":authority")) ++ [field ":path" path] ++ regular

#guard readRequest .default (asks "GET" "/a?b=c" (some "example.org:8080") []) [] =
  .ok ⟨ascii "GET", ascii "/a?b=c", [field "host" "example.org:8080"], [], ascii "HTTP/2.0"⟩
-- 8.3.1: without ":authority", the `Host` of the client is the host.
#guard readRequest .default (asks "GET" "/" none [field "host" "example.org"]) [] =
  .ok ⟨ascii "GET", ascii "/", [field "host" "example.org"], [], ascii "HTTP/2.0"⟩
#guard readRequest .default (asks "OPTIONS" "*" (some "example.org") []) [] =
  .ok ⟨ascii "OPTIONS", ascii "*", [field "host" "example.org"], [], ascii "HTTP/2.0"⟩
-- 8.1.1: content, with the length that `content-length` says.
#guard readRequest .default (asks "POST" "/" (some "example.org") [field "content-length" "2"])
    (ascii "hi") =
  .ok ⟨ascii "POST", ascii "/",
    [field "host" "example.org", field "content-length" "2"], ascii "hi", ascii "HTTP/2.0"⟩

-- 8.3.1: a path that is no absolute path, `*` for another method than OPTIONS, and an authority
-- with a character that no host has.
#guard readRequest .default (asks "GET" "foo" (some "example.org") []) [] = .error .malformed
#guard readRequest .default (asks "GET" "*" (some "example.org") []) [] = .error .malformed
-- An empty host is refused, in ":authority" and in `host`. So is another scheme than `http` and `https`.
#guard readRequest .default (asks "GET" "/" (some "") []) [] = .error .malformed
#guard readRequest .default (asks "GET" "/" (some ":80") []) [] = .error .malformed
#guard readRequest .default (asks "GET" "/" none [field "host" ""]) [] = .error .malformed
#guard ["http", "https", "HTTP", "Https"].all fun scheme => isHttpScheme (ascii scheme)
#guard ["", "ftp", "httpx", "http:", "h"].all fun scheme => !isHttpScheme (ascii scheme)
#guard readRequest .default (asks "GET" "/" (some "example.org\r") []) [] = .error .malformed
-- 8.3.1: a `Host` that is not the authority.
#guard readRequest .default (asks "GET" "/" (some "example.org") [field "host" "example.com"]) [] =
  .error .malformed
-- 8.3: a pseudo-header field twice, after a regular field, and one that is not defined.
#guard readRequest .default (field ":method" "GET" :: asks "GET" "/" (some "example.org") []) [] =
  .error .malformed
#guard readRequest .default (asks "GET" "/" (some "example.org") [field ":path" "/"]) [] =
  .error .malformed
#guard readRequest .default (asks "GET" "/" (some "example.org") [] ++ [field ":status" "200"]) [] =
  .error .malformed
-- 8.2.1, 8.2.2: a name in upper case, and a field of a connection.
#guard readRequest .default (asks "GET" "/" (some "example.org") [field "Accept" "x"]) [] =
  .error .malformed
#guard readRequest .default (asks "GET" "/" (some "example.org") [field "connection" "close"]) [] =
  .error .malformed
-- 8.1.1: a wrong `content-length`.
#guard readRequest .default (asks "POST" "/" (some "example.org") [field "content-length" "3"])
  (ascii "hi") = .error .malformed
-- What HTTP/2 allows and Wandler refuses (`Supported`): no host, and one that is no host.
#guard readRequest .default (asks "GET" "/" none []) [] = .error .malformed
#guard readRequest .default (asks "GET" "/" (some "[::1") []) [] = .error .malformed
-- And two `content-length` fields, each with the right length.
#guard readRequest .default
  (asks "POST" "/" (some "example.org") [field "content-length" "2", field "content-length" "2"])
  (ascii "hi") = .error .malformed
-- A host in brackets is a host as any other.
#guard readRequest .default (asks "GET" "/" (some "[::1]:8080") []) [] =
  .ok ⟨ascii "GET", ascii "/", [field "host" "[::1]:8080"], [], ascii "HTTP/2.0"⟩
-- HEAD is a request as any other.
#guard readRequest .default (asks "HEAD" "/" (some "example.org") []) [] =
  .ok ⟨ascii "HEAD", ascii "/", [field "host" "example.org"], [], ascii "HTTP/2.0"⟩

-- 8.3.2: a response without ":status", with a status that is not final, and with ":status" after
-- a regular field.
#guard readResponse (ascii "GET") [field "content-length" "0"] [] = none
#guard readResponse (ascii "GET") [field ":status" "100"] [] = none
#guard readResponse (ascii "GET") [field ":status" "200", field ":status" "200"] [] = none
#guard readResponse (ascii "GET") [field ":status" "200", field "content-length" "2"]
    (ascii "hi") =
  some ⟨200, [], ascii "hi"⟩
-- 8.1.1: content of another length than `content-length` says.
#guard readResponse (ascii "GET") [field ":status" "200", field "content-length" "2"] [] = none

-- 8.1.1: a response that is defined to have no content has none: the statuses 204 and 304, and
-- the response to HEAD. RFC 9110, 8.6: a 204 has no `content-length`.
#guard readResponse (ascii "GET") [field ":status" "204"] [] = some ⟨204, [], []⟩
#guard readResponse (ascii "GET") [field ":status" "204"] (ascii "x") = none
#guard readResponse (ascii "GET") [field ":status" "204", field "content-length" "0"] [] = none
#guard readResponse (ascii "GET") [field ":status" "304", field "etag" "x"] [] =
  some ⟨304, [field "etag" "x"], []⟩
#guard readResponse (ascii "GET") [field ":status" "304"] (ascii "x") = none
-- The response to HEAD is the response to GET without its content: `content-length` is the
-- length of the content that is not sent.
#guard readResponse (ascii "HEAD") [field ":status" "200", field "content-length" "2"] [] =
  some ⟨200, [], []⟩
#guard readResponse (ascii "HEAD") [field ":status" "200", field "content-length" "2"]
  (ascii "hi") = none

-- What Wandler writes for a response with the status 204 or 304 has no `content-length`.
#guard responseSection ⟨204, [], []⟩ = [field ":status" "204"]
#guard responseSection ⟨304, [field "ETag" "x"], []⟩ = [field ":status" "304", field "etag" "x"]
-- Nor has the answer to HEAD if the handler gave no content, and the client reads the same.
#guard responseSection ⟨200, [], []⟩ false = [field ":status" "200", defaultType]
#guard readResponse (ascii "HEAD") (responseSection ⟨200, [], []⟩ false) [] =
  some ⟨200, [defaultType], []⟩
-- What Wandler writes is read as what a client gets of the response
-- (`isResponse_responseSection`): with its type, and for HEAD without its content.
#guard readResponse (ascii "HEAD") (responseSection ⟨200, [field "etag" "x"], ascii "hello"⟩) [] =
  some ⟨200, [field "etag" "x", defaultType], []⟩
#guard readResponse (ascii "GET") (responseSection ⟨200, [field "etag" "x"], ascii "hello"⟩)
    (ascii "hello") =
  some ⟨200, [field "etag" "x", defaultType], ascii "hello"⟩
-- The date is the framework's to write, so it is not among the fields of the response.
#guard readResponse (ascii "GET")
    [field ":status" "200", field "date" "Sun, 06 Nov 1994 08:49:37 GMT", field "etag" "x"] [] =
  some ⟨200, [field "etag" "x"], []⟩

#guard responseSection ⟨200, [field "Set-Cookie" "a=1"], ascii "hi"⟩ =
  [field ":status" "200", field "content-length" "2", field "set-cookie" "a=1", defaultType]
#guard responseSection ⟨200, [field "Content-Type" "text/html"], ascii "hi"⟩ =
  [field ":status" "200", field "content-length" "2", field "content-type" "text/html"]

/-! ## A connection (sections 5 and 8.1)

The rules take the header compression as an argument. Here it compresses nothing. -/

def block (fields : List Field) : Bytes :=
  fields.flatMap fun field => field.name ++ [0] ++ field.value ++ [0]

def plain : Compression where
  Table := Unit
  initial := ()
  IsFieldBlock _ _ octets fields _ := octets = block fields
  Signals _ _ _ := True

/-- The client's SETTINGS frame, the request of 8.8.1 in one HEADERS frame on stream 1, the
server's SETTINGS frame, and a response in one HEADERS frame: the request arrives, and the response
leaves. A piece of the client gives the next client's side, and a piece of the server the next
server's side. -/
example :
    ∃ started, Receives .default plain (State.initial plain) (.frame (.settings []))
      (.next started none) ∧
    ∃ asked, Receives .default plain ⟨started, (State.initial plain).server⟩
      (.block 1 true (block requestFields)) (.next asked (some (1, .ok request))) ∧
    ∃ served, Sends plain ⟨asked, (State.initial plain).server⟩ (.frame (.settings [])) served [] ∧
    ∃ answered, Sends plain ⟨asked, served⟩ (.block 1 true (block responseFields)) answered
      [(1, .head 200 []), (1, .ended ⟨200, [], []⟩)] ∧
    answered.responses 1 = .ended := by
  refine ⟨_, Receives.settings (next := {}) rfl, ?_⟩
  refine ⟨_, Receives.opensAndEnds (fields := requestFields) (decoder := ())
    (request := .ok request) rfl rfl (by decide) (by decide)
    ⟨requestFields_isRequest, request_supported⟩, ?_⟩
  refine ⟨_, Sends.settings (fun _ h => nomatch h), ?_⟩
  refine ⟨_, Sends.responseWithoutContent (method := ascii "GET") (fields := responseFields)
    (encoder := ()) rfl ⟨by decide, ⟨.ended (ascii "GET"), rfl, trivial, rfl⟩, by decide⟩ rfl rfl trivial
    responseFields_isResponse, ?_⟩
  rfl

/-! ## Octets as a history -/

-- Octets are cut into whole frames, each with its octets. What is left is no whole frame yet.
#guard rawFrames (hex "000000 04 00 00000000" ++ hex "000001 01 05 00000001 01" ++ hex "0000") =
  ([(⟨4, 0x00, false, 0, []⟩, hex "000000 04 00 00000000"),
    (⟨1, 0x05, false, 1, hex "01"⟩, hex "000001 01 05 00000001 01")], hex "0000")

-- 3.4: the client's preface is read off the octets. While it may still come, nothing is read.
-- Octets that do not begin with it are a connection error.
#guard
  ({ Reading.initial plain with received := clientPreface ++ hex "00" }.afterPreface).received =
    hex "00"
#guard !({ Reading.initial plain with received := clientPreface.take 10 }.afterPreface).prefaced
#guard !({ Reading.initial plain with received := clientPreface.take 10 }.afterPreface).failed
#guard ({ Reading.initial plain with received := ascii "GET / HTTP/1.1\r\n" }.afterPreface).failed

/-- A header compression for one request and one response: the block `01` is the request of
8.8.1, and the block `02` is a response. -/
def toy : Compression where
  Table := Unit
  initial := ()
  IsFieldBlock _ _ octets fields _ :=
    (octets = [1] ∧ fields = requestFields) ∨ (octets = [2] ∧ fields = responseFields)
  Signals _ _ _ := True

theorem toy_unique : toy.Unique := by
  intro limit before after after' octets fields fields' h h'
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h' with ⟨same, rfl⟩ | ⟨same, rfl⟩ <;>
    first | exact ⟨rfl, rfl⟩ | cases same

/-- Four frames, read with the functions of `History.lean`: the client's SETTINGS frame and its
request in a HEADERS frame, then the server's SETTINGS frame and its response in a HEADERS frame.
The request arrives with the second, and the response leaves with the fourth. -/
example :
    ∃ started, receiveRaw .default toy (Reading.initial toy) ⟨4, 0x00, false, 0, []⟩ =
      (started, none) ∧
    ∃ asked, receiveRaw .default toy started ⟨1, 0x05, false, 1, [1]⟩ =
      (asked, some (1, .ok request)) ∧
    ∃ served,
      sendRaw toy asked ⟨4, 0x00, false, 0, []⟩ (Frame.settings []).encode = (served, []) ∧
    ∃ answered,
      sendRaw toy served ⟨1, 0x05, false, 1, [2]⟩ (Frame.headers 1 true true none [2] none).encode =
        (answered, [(1, .head 200 []), (1, .ended ⟨200, [], []⟩)]) := by
  have settingsFrame : IsFrame ⟨4, 0x00, false, 0, []⟩ (.settings []) :=
    isFrame_iff.2 (by decide)
  have requestFrame : IsFrame ⟨1, 0x05, false, 1, [1]⟩ (.headers 1 true true none [1] none) :=
    isFrame_iff.2 (by decide)
  have responseFrame : IsFrame ⟨1, 0x05, false, 1, [2]⟩ (.headers 1 true true none [2] none) :=
    isFrame_iff.2 (by decide)
  refine ⟨_, receiveRaw_of_receives toy_unique (reading := Reading.initial toy)
    (receiving := none) (by decide) settingsFrame rfl (Receives.settings (next := {}) rfl), ?_⟩
  refine ⟨_, receiveRaw_of_receives toy_unique (receiving := none) (by decide) requestFrame rfl
    (Receives.opensAndEnds (fields := requestFields) (decoder := ()) (request := .ok request)
      rfl (.inl ⟨rfl, rfl⟩) (by decide) (by decide)
      ⟨requestFields_isRequest, request_supported⟩), ?_⟩
  refine ⟨_, sendRaw_of_sends toy_unique (sending := none) settingsFrame
    ⟨(fun _ h => nomatch h), by decide⟩ rfl (Sends.settings (fun _ h => nomatch h)), ?_⟩
  exact ⟨_, sendRaw_of_sends toy_unique (sending := none) responseFrame
    ⟨⟨by decide, by decide, trivial, fun _ h => nomatch h⟩, by decide⟩ rfl
    (Sends.responseWithoutContent (hpack := toy) (method := ascii "GET")
      (fields := responseFields) (encoder := ()) rfl
      ⟨by decide, ⟨.ended (ascii "GET"), rfl, trivial, rfl⟩, by decide⟩ rfl (.inr ⟨rfl, rfl⟩)
      trivial responseFields_isResponse)⟩

end Wandler.H2.Tests
