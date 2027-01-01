/-
Checked examples: what the definitions of `Wandler/Http` say about concrete bytes. The Go
parser's tests (`message_test.go`) use the same cases.
-/
import Wandler.Http.History
import Wandler.Http.Render
import Wandler.Http.Agree

namespace Wandler.Tests

def get : Bytes := ascii "GET /a HTTP/1.1\r\nHost: x\r\n\r\n"
def getReq : Request :=
  { method := ascii "GET", target := ascii "/a", fields := [⟨ascii "Host", ascii "x"⟩], body := [] }
def ok : Response := { status := 200, body := ascii "hi" }

/-! Requests: read, incomplete, refused. -/

#guard parseRequest .default get = .done getReq []
#guard parseRequest .default (get ++ ascii "GET") = .done getReq (ascii "GET")
#guard parseRequest .default (ascii "GET /a HTTP/1.1\r\nHost: x\r\n") = .more
#guard parseRequest .default (ascii "POST / HTTP/1.1\r\nHost: x\r\nContent-Length: 3\r\n\r\nab") =
  .more

/-- These bytes are not a request. -/
def refused (s : String) : Bool := parseRequest .default (ascii s) = .bad .malformed

-- request smuggling: two readings of where the body ends
#guard refused "POST / HTTP/1.1\r\nHost: x\r\nContent-Length: 3\r\nContent-Length: 4\r\n\r\n"
#guard refused "POST / HTTP/1.1\r\nHost: x\r\nContent-Length: 3\r\nTransfer-Encoding: chunked\r\n\r\n"
#guard refused "POST / HTTP/1.1\r\nHost: x\r\nContent-Length: +3\r\n\r\n"
#guard refused "GET / HTTP/1.1\r\nHost: x\nX: y\r\n\r\n"
#guard refused "GET / HTTP/1.1\r\nHost : x\r\n\r\n"
-- no or two hosts, another version, no target, methods with other framing
#guard refused "GET / HTTP/1.1\r\n\r\n"
#guard refused "GET / HTTP/1.1\r\nHost: x\r\nhost: y\r\n\r\n"
#guard refused "GET / HTTP/1.2\r\nHost: x\r\n\r\n"
#guard refused "GET / HTTP/2.0\r\nHost: x\r\n\r\n"
#guard refused "GET  HTTP/1.1\r\nHost: x\r\n\r\n"
#guard refused "CONNECT x:443 HTTP/1.1\r\nHost: x\r\n\r\n"

-- an invalid Host, and targets that are no targets (RFC 9112, 3.2)
#guard refused "GET / HTTP/1.1\r\nHost: a b/c@@\r\n\r\n"
#guard refused "GET / HTTP/1.1\r\nHost: x:port\r\n\r\n"
#guard refused "GET foo HTTP/1.1\r\nHost: x\r\n\r\n"
#guard refused "GET /%zz HTTP/1.1\r\nHost: x\r\n\r\n"
#guard refused "GET * HTTP/1.1\r\nHost: x\r\n\r\n"
-- hosts in brackets that are no addresses, and brackets that are not around a host
#guard refused "GET / HTTP/1.1\r\nHost: [::1\r\n\r\n"
#guard refused "GET / HTTP/1.1\r\nHost: [1::2::3]\r\n\r\n"
#guard refused "GET http://[::1]x/ HTTP/1.1\r\nHost: x\r\n\r\n"
#guard refused "GET /[::1] HTTP/1.1\r\nHost: x\r\n\r\n"

/-! The limits. Each is the length that is still accepted. A head that has not ended is refused when
it is longer than the limit, and a body when its `Content-Length` says so, before it arrives. -/

def post : Bytes := ascii "POST / HTTP/1.1\r\nHost: x\r\nContent-Length: 3\r\n\r\n"

#guard parseRequest { head := 28 } get = .done getReq []
#guard parseRequest { head := 27 } get = .bad .headTooLong
#guard parseRequest { head := 28 } (ascii "GET /a HTTP/1.1\r\nHost: xxxx\r\n") = .bad .headTooLong
#guard parseRequest { head := 29 } (ascii "GET /a HTTP/1.1\r\nHost: xxxx\r\n") = .more
#guard parseRequest { body := 3 } post = .more
#guard parseRequest { body := 2 } post = .bad .bodyTooLong
-- a head that is too long is not read, so it may be malformed too
#guard parseRequest { head := 12 } (ascii "nonsense\r\n\r\n") = .bad .malformed
#guard parseRequest { head := 11 } (ascii "nonsense\r\n\r\n") = .bad .headTooLong

def accepted (s : String) : Bool :=
  match parseRequest .default (ascii s) with
  | .done _ rest => rest = []
  | _ => false

-- the forms of a target, and of Host
#guard accepted "OPTIONS * HTTP/1.1\r\nHost: x\r\n\r\n"
#guard accepted "GET /a/b;c=1?d=%20e&f HTTP/1.1\r\nHost: example.com:8080\r\n\r\n"
#guard accepted "GET / HTTP/1.1\r\nHost:\r\n\r\n"
#guard accepted "GET / HTTP/1.1\r\nHost: 127.0.0.1\r\n\r\n"
#guard accepted "GET / HTTP/1.1\r\nHost: [::1]:8080\r\n\r\n"
#guard accepted "GET http://[2001:db8::1]:80/a HTTP/1.1\r\nHost: [2001:db8::1]:80\r\n\r\n"

/-! A target in absolute-form (RFC 9112, 3.2.2). The handler gets what it gets in HTTP/2. -/

/-- The target that the handler gets, and the values of `host`. -/
def handled (method target : String) : Option (Bytes × List Bytes) :=
  match parseRequest .default
      (ascii method ++ ascii " " ++ ascii target ++ ascii " HTTP/1.1\r\nHOST: other\r\n\r\n") with
  | .done request _ => some (request.target, Fields.values request.fields (ascii "host"))
  | _ => none

def handledAs (method target path host : String) : Bool :=
  handled method target = some (ascii path, [ascii host])

#guard handledAs "GET" "/a?b" "/a?b" "other"
#guard handledAs "GET" "http://x:80/a?b" "/a?b" "x:80"
#guard handledAs "GET" "HTTPS://X/a//b" "/a//b" "X"
#guard handledAs "GET" "http://[::1]:/?" "/?" "[::1]:"
-- without a path
#guard handledAs "GET" "http://x" "/" "x"
#guard handledAs "GET" "http://x?b/c" "/?b/c" "x"
#guard handledAs "OPTIONS" "http://x" "*" "x"
#guard handledAs "OPTIONS" "http://x/" "/" "x"
#guard handledAs "OPTIONS" "http://x?" "/?" "x"
-- no host, userinfo, other schemes, and an authority that is none
#guard ["http:///a", "http://", "http://:80/a", "http://?a", "http://u@x/", "http://@x/", "ftp://x/a",
  "http:/a", "http:", "a:b", "urn:a:b", "http://x:y/", "http://x#a"].all
    fun target => handled "GET" target = none
-- the Host of the client is ignored, but not if the RFC refuses it
#guard refused "GET http://x/ HTTP/1.1\r\n\r\n"
#guard refused "GET http://x/ HTTP/1.1\r\nHost: a b\r\n\r\n"
#guard refused "GET http://x/ HTTP/1.1\r\nHost: x\r\nHost: x\r\n\r\n"
#guard parseRequest .default (ascii "GET http://x/a HTTP/1.0\r\n\r\n") =
  .done ⟨ascii "GET", ascii "/a", [⟨ascii "host", ascii "x"⟩], [], ascii "HTTP/1.0"⟩ []

/-! Addresses in brackets (RFC 3986, 3.2.2). -/

#guard ["::", "::1", "1::", "1:2:3:4:5:6:7:8", "1:2:3:4:5:6:1.2.3.4", "::ffff:127.0.0.1",
  "1:2:3:4:5:6:7::", "::2:3:4:5:6:7:8", "ABCD::ef01"].all fun s => isIPv6 (ascii s)
#guard ["", ":", ":::", "1::2::3", "1:2:3:4:5:6:7", "1:2:3:4:5:6:7:8:9", "1:2:3:4::5:6:7:8",
  "1.2.3.4", "1.2.3.4::", "::1.2.3.256", "::01.2.3.4", "::1.2.3", "::12345", "::g",
  "fe80::1%25en0"].all fun s => !isIPv6 (ascii s)
#guard ["v1.a:b", "VF.x"].all fun s => isIPvFuture (ascii s)
#guard ["v.a", "v1.", "v1", "v1.%41", "::1"].all fun s => !isIPvFuture (ascii s)

/-- The theorem turns a run of the parser into a fact about the relation of the RFC. -/
example : ∃ tree, Rfc9112.IsRequest get tree ∧ Supported .default get tree ∧
    tree.toRequest = getReq := by
  obtain ⟨message, tree, e, h⟩ :=
    parseRequest_done.1 (show parseRequest .default get = .done getReq [] by decide)
  rw [List.append_nil] at e
  exact ⟨tree, e ▸ h⟩

/-! HTTP/1.0: `Host` is not required, and the connection is closed after the response. -/

def old : Bytes := ascii "GET /a HTTP/1.0\r\n\r\n"
def oldReq : Request :=
  { method := ascii "GET", target := ascii "/a", fields := [], body := [], proto := ascii "HTTP/1.0" }

#guard parseRequest .default old = .done oldReq []
#guard oldReq.wantsClose
#guard ¬ getReq.wantsClose
#guard accepted "GET /a HTTP/1.0\r\nHost: x\r\n\r\n"
-- two Hosts, or an invalid one, are refused in every version
#guard refused "GET /a HTTP/1.0\r\nHost: x\r\nHost: x\r\n\r\n"
#guard refused "GET /a HTTP/1.0\r\nHost: a b\r\n\r\n"

/-! Chunked bodies (RFC 9112, 7.1): the body is the data of the chunks. Chunk extensions and trailer
fields are dropped. Other transfer codings and HTTP/1.0 with a transfer coding are refused. -/

def chunked : String := "POST / HTTP/1.1\r\nHost: x\r\nTransfer-Encoding: Chunked\r\n\r\n"

/-- The body of the request at the start of `s`, and the bytes after the request. -/
def bodyOf (s : String) : Option (Bytes × Bytes) :=
  match parseRequest .default (ascii s) with
  | .done r rest => some (r.body, rest)
  | _ => none

#guard bodyOf (chunked ++ "3\r\nabc\r\nA\r\n0123456789\r\n0\r\n\r\nrest") =
  some (ascii "abc0123456789", ascii "rest")
#guard bodyOf (chunked ++ "0\r\n\r\n") = some ([], [])
#guard parseRequest .default (ascii (chunked ++ "3\r\nabc\r\n0\r\n")) = .more
#guard parseRequest .default (ascii (chunked ++ "3\r\nab")) = .more
#guard refused (chunked ++ "3\r\nabcd\r\n0\r\n\r\n")
#guard bodyOf (chunked ++ "3;a=b\r\nabc\r\n0\r\n\r\n") = some (ascii "abc", [])
#guard bodyOf (chunked ++ "3 ;\ta = \"b;\\\"\" ;c\r\nabc\r\n0;d\r\n\r\nrest") =
  some (ascii "abc", ascii "rest")
#guard refused (chunked ++ "3;\r\nabc\r\n0\r\n\r\n")
#guard refused (chunked ++ "3 \r\nabc\r\n0\r\n\r\n")
#guard refused (chunked ++ "3;a=\"b\r\nabc\r\n0\r\n\r\n")
#guard parseRequest .default (ascii (chunked ++ "3;a=b")) = .more
#guard bodyOf (chunked ++ "00000000000000003\r\nabc\r\n0\r\n\r\n") = some (ascii "abc", [])
#guard bodyOf (chunked ++ "0\r\nX: y\r\nContent-Length: 9\r\n\r\nrest") = some ([], ascii "rest")
#guard parseRequest .default (ascii (chunked ++ "0\r\nX: y\r\n")) = .more
#guard refused (chunked ++ "0\r\nX y\r\n\r\n")
-- the limits: 3 bytes of this body are its data, and 10 are not
def threeBytes : Bytes := ascii (chunked ++ "3\r\nabc\r\n0\r\n\r\n")
#guard match parseRequest { body := 3, overhead := 10 } threeBytes with
  | .done r _ => r.body = ascii "abc"
  | _ => false
#guard parseRequest { body := 2, overhead := 10 } threeBytes = .bad .bodyTooLong
#guard parseRequest { body := 3, overhead := 9 } threeBytes = .bad .bodyTooLong
-- a trailer field is not a field of the request
#guard match parseRequest .default (ascii (chunked ++ "0\r\nX: y\r\n\r\n")) with
  | .done r _ => r.fields.map (·.name) = [ascii "Host", ascii "Transfer-Encoding"]
  | _ => false
#guard refused "POST / HTTP/1.1\r\nHost: x\r\nTransfer-Encoding: gzip, chunked\r\n\r\n0\r\n\r\n"
#guard refused "POST / HTTP/1.0\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n"

/-! Dates: `now` is the example of RFC 9110, 5.6.7. -/

def now : Nat := 784111777

#guard httpDate now = ascii "Sun, 06 Nov 1994 08:49:37 GMT"
#guard httpDate 0 = ascii "Thu, 01 Jan 1970 00:00:00 GMT"
-- 2000 is a leap year, 2100 is not
#guard httpDate 951782400 = ascii "Tue, 29 Feb 2000 00:00:00 GMT"
#guard httpDate 4107542400 = ascii "Mon, 01 Mar 2100 00:00:00 GMT"
#guard httpDate (endOfDates - 1) = ascii "Fri, 31 Dec 9999 23:59:59 GMT"

/-! Responses: a handler's fields are read back, the framework's are not among them. -/

def cookie : Response where
  status := 200
  fields := [⟨ascii "set-cookie", ascii "a=1"⟩, ⟨ascii "set-cookie", ascii "b=2; Path=/"⟩]
  body := ascii "hi"

#guard cookie.Valid
#guard cookie.render now true = ascii ("HTTP/1.1 200 \r\nContent-Length: 2\r\n" ++
  "Date: Sun, 06 Nov 1994 08:49:37 GMT\r\nset-cookie: a=1\r\nset-cookie: b=2; Path=/\r\n" ++
  "content-type: text/plain; charset=utf-8\r\nConnection: close\r\n\r\nhi")
#guard parseResponse { method := ascii "GET" } (cookie.render now true ++ ascii "rest") =
  .done { cookie with fields := cookie.fields ++ [defaultType] } (ascii "rest")
-- a clock that shows no time that a date can say: no `Date`
#guard cookie.render endOfDates true = ascii ("HTTP/1.1 200 \r\nContent-Length: 2\r\n" ++
  "set-cookie: a=1\r\nset-cookie: b=2; Path=/\r\n" ++
  "content-type: text/plain; charset=utf-8\r\nConnection: close\r\n\r\nhi")

/-- A response whose handler says the type. -/
def page : Response where
  status := 200
  fields := [⟨ascii "Content-Type", ascii "text/html"⟩]
  body := ascii "<p>"

#guard page.onWire (ascii "GET") = page
#guard page.onWire (ascii "HEAD") = { page with body := [] }
#guard ∀ why ∈ [Refusal.malformed, .headTooLong, .bodyTooLong],
  (Response.refusal why).onWire [] = .refusal why

/-! Responses, as RFC 9112 delimits them. -/

def response (s : String) : Parse Response := parseResponse { method := ascii "GET" } (ascii s)

#guard response "HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nhi" = .done ⟨200, [], ascii "hi"⟩ []
-- 6.3, rule 1: a 204 has no body, whatever its fields say
#guard response "HTTP/1.1 204 \r\nContent-Length: 5\r\n\r\nhello" = .done ⟨204, [], []⟩ (ascii "hello")
-- 6.3, rule 8: without a length the body lasts until the connection is closed; not read
#guard response "HTTP/1.1 200 OK\r\n\r\n" = .bad .malformed
-- 4: the space after the status code is required
#guard response "HTTP/1.1 200\r\nContent-Length: 0\r\n\r\n" = .bad .malformed
-- an interim response is not the answer to a request
#guard response "HTTP/1.1 100 Continue\r\n\r\n" = .bad .malformed

/-! Chunked responses, to a client that speaks HTTP/1.1. -/

def chunkedHead : String := "HTTP/1.1 200 \r\nTransfer-Encoding: chunked\r\n\r\n"

#guard response (chunkedHead ++ "5\r\nhello\r\nb\r\n, chunks!\r\n\r\n0\r\n\r\nHTTP/1.1") =
  .done ⟨200, [], ascii "hello, chunks!\r\n"⟩ (ascii "HTTP/1.1")
#guard response (chunkedHead ++ "0\r\n\r\n") = .done ⟨200, [], []⟩ []
-- the last chunk or the empty line after it is missing
#guard response (chunkedHead ++ "5\r\nhello\r\n") = .more
#guard response (chunkedHead ++ "5\r\nhello\r\n0\r\n") = .more
-- a chunk that is longer than its size says, and a size that is not one
#guard response (chunkedHead ++ "4\r\nhello\r\n") = .bad .malformed
#guard response (chunkedHead ++ "hello\r\n") = .bad .malformed
-- chunk extensions and trailer fields, which Wandler does not send, are not read
#guard response (chunkedHead ++ "5;a=b\r\nhello\r\n0\r\n\r\n") = .bad .malformed
#guard response (chunkedHead ++ "5\r\nhello\r\n0\r\nA: b\r\n\r\n") = .bad .malformed
-- 6.3: not with a length, not in a response without a body, and not to a client of HTTP/1.0
#guard response ("HTTP/1.1 200 \r\nContent-Length: 5\r\nTransfer-Encoding: chunked\r\n\r\n" ++
  "0\r\n\r\n") = .bad .malformed
#guard response "HTTP/1.1 204 \r\nTransfer-Encoding: chunked\r\n\r\n" = .bad .malformed
#guard parseResponse { method := ascii "GET", version := ascii "HTTP/1.0" }
  (ascii (chunkedHead ++ "0\r\n\r\n")) = .bad .malformed

/-! What the framework answers to what it refuses. -/

#guard (Response.refusal .malformed).render endOfDates true =
  ascii ("HTTP/1.1 400 \r\nContent-Length: 12\r\ncontent-type: text/plain; charset=utf-8\r\n" ++
    "Connection: close\r\n\r\nBad Request\n")
#guard (Response.refusal .headTooLong).status = 431
#guard (Response.refusal .bodyTooLong).status = 413

/-! Responses without a body: the statuses 204 and 304. -/

def notModified : Response := { status := 304, fields := [⟨ascii "etag", ascii "\"1\""⟩], body := [] }

#guard notModified.Valid
#guard notModified.render endOfDates false = ascii "HTTP/1.1 304 \r\netag: \"1\"\r\n\r\n"
#guard parseResponse { method := ascii "GET" } (notModified.render now true ++ ascii "rest") =
  .done notModified (ascii "rest")
-- a handler may not give them a body
#guard ¬ ({ status := 204, body := ascii "x" } : Response).Valid
#guard ({ status := 204, body := [] } : Response).Valid

/-! `HEAD`: the response is sent without its body, with the `Content-Length` of the body. -/

def head : Bytes := ascii "HEAD /a HTTP/1.1\r\nHost: x\r\n\r\n"
def headReq : Request := { getReq with method := ascii "HEAD" }

#guard parseRequest .default head = .done headReq []
#guard ok.render endOfDates false true =
  ascii "HTTP/1.1 200 \r\nContent-Length: 2\r\ncontent-type: text/plain; charset=utf-8\r\n\r\n"
#guard ok.onWire (ascii "HEAD") = ⟨200, [defaultType], []⟩
#guard ok.onWire (ascii "GET") = ⟨200, [defaultType], ok.body⟩
-- the same bytes are a whole response to HEAD, and the start of a response to GET
#guard parseResponse { method := ascii "HEAD" } (ok.render now false true) =
  .done (ok.onWire (ascii "HEAD")) []
#guard parseResponse { method := ascii "GET" } (ok.render now false true) = .more

-- without a body, the response to HEAD does not say that the one to GET has none
#guard ({ ok with body := [] } : Response).render endOfDates false true =
  ascii "HTTP/1.1 200 \r\ncontent-type: text/plain; charset=utf-8\r\n\r\n"
#guard ({ ok with body := [] } : Response).render endOfDates false =
  ascii "HTTP/1.1 200 \r\nContent-Length: 0\r\ncontent-type: text/plain; charset=utf-8\r\n\r\n"

def addable (name value : String) : Bool := (⟨ascii name, ascii value⟩ : Field).Addable

#guard addable "WWW-Authenticate" "Basic realm=\"x\""
#guard addable "X-Empty" ""
-- response splitting, a name that is no token, a value that would be trimmed, and the framework's own
#guard !addable "X" "a\r\nSet-Cookie: b"
#guard !addable "X Y" "a"
#guard !addable "" "a"
#guard !addable "X" " a"
#guard !addable "CONTENT-LENGTH" "3"
#guard !addable "Transfer-Encoding" "chunked"
#guard !addable "connection" "close"
#guard !addable "Date" "Sun, 06 Nov 1994 08:49:37 GMT"
-- fields about the connection, which HTTP/2 does not allow
#guard !addable "Keep-Alive" "timeout=5"
#guard !addable "proxy-connection" "close"
#guard !addable "TE" "trailers"
#guard !addable "Upgrade" "h2c"

/-! Histories. -/

/-- What a client gets of `ok`. -/
def sent : Response := ok.onWire (ascii "GET")

/-- In these tests a number is the connection of that number in the first run of the first
node. -/
instance (n : Nat) : OfNat Conn n := ⟨⟨⟨0, 0⟩, BitVec.ofNat 64 n⟩⟩

/-- One request cut into two reads, and its response. -/
def simple : List NetEvent :=
  [.accept 1, .recv 1 (get.take 9), .recv 1 (get.drop 9), .send 1 (ok.render now false), .close 1]

#guard httpOf .default simple = [.req ⟨1, 0⟩ getReq, .resp ⟨1, 0⟩ sent]
#guard Wf (httpOf .default simple)
#guard InOrder (httpOf .default simple)

/-- Two requests in one read are two events, and are answered in order. -/
def pipelined : List NetEvent :=
  [.accept 1, .recv 1 (get ++ get), .send 1 (ok.render now false), .send 1 (ok.render now false)]

#guard httpOf .default pipelined =
  [.req ⟨1, 0⟩ getReq, .req ⟨1, 1⟩ getReq, .resp ⟨1, 0⟩ sent, .resp ⟨1, 1⟩ sent]
#guard Wf (httpOf .default pipelined)
#guard InOrder (httpOf .default pipelined)

-- The turn of the second request comes when the first response has left, and not before.
#guard InTurn (httpOf .default (pipelined.take 2)) ⟨1, 0⟩
#guard ¬ InTurn (httpOf .default (pipelined.take 2)) ⟨1, 1⟩
#guard InTurn (httpOf .default (pipelined.take 3)) ⟨1, 1⟩
#guard ¬ InTurn (httpOf .default (pipelined.take 3)) ⟨1, 0⟩

-- A server that answers before the request is complete, or twice, or with junk, is caught.
#guard ¬ Wf (httpOf .default [.accept 1, .recv 1 (get.take 9), .send 1 (ok.render now false)])
#guard ¬ Wf (httpOf .default [.accept 1, .recv 1 get, .send 1 (ok.render now false),
  .send 1 (ok.render now false)])
#guard ¬ Wf (httpOf .default [.accept 1, .recv 1 get, .send 1 (ascii "hello\r\n\r\n")])

-- What is read is in order also then: the order is how HTTP/1.1 names messages.
#guard InOrder (httpOf .default [.accept 1, .recv 1 (get.take 9), .send 1 (ok.render now false)])
#guard InOrder (httpOf .default [.accept 1, .recv 1 get, .send 1 (ascii "hello\r\n\r\n")])

/-- A history that HTTP/1.1 cannot have, and HTTP/2 can: the requests are named by stream
identifiers, and the second is answered first. -/
def interleaved : List Event :=
  [.req ⟨1, 1⟩ getReq, .req ⟨1, 3⟩ getReq, .resp ⟨1, 3⟩ sent, .resp ⟨1, 1⟩ sent]

#guard Wf interleaved
#guard ¬ InOrder interleaved

-- A name is used once, and a request gets one response.
#guard ¬ Wf (interleaved ++ [.req ⟨1, 3⟩ getReq])
#guard ¬ Wf (interleaved ++ [.resp ⟨1, 1⟩ sent])
-- A response without a body is a response: the next one answers the next request.
#guard httpOf .default [.accept 1, .recv 1 (get ++ get),
    .send 1 (notModified.render now false ++ ok.render now false)] =
  [.req ⟨1, 0⟩ getReq, .req ⟨1, 1⟩ getReq, .resp ⟨1, 0⟩ notModified, .resp ⟨1, 1⟩ sent]

-- The response to a HEAD request ends with its head, so the bytes after it answer the next request.
#guard httpOf .default [.accept 1, .recv 1 (head ++ get),
    .send 1 (ok.render now false true ++ ok.render now false)] =
  [.req ⟨1, 0⟩ headReq, .req ⟨1, 1⟩ getReq, .resp ⟨1, 0⟩ (ok.onWire (ascii "HEAD")), .resp ⟨1, 1⟩ sent]
-- Bytes that are sent when every request has its response are not a response.
#guard ¬ Wf (httpOf .default
  [.accept 1, .recv 1 get, .send 1 (ok.render now false ++ ascii "HTTP")])

-- Nothing is read of what the server sends after it has sent what it may not send. So a response
-- that it began before the request arrived is not read again as the answer to that request.
#guard httpOf .default [.accept 1, .send 1 ((ok.render now false).take 9), .recv 1 get,
    .send 1 ((ok.render now false).drop 9)] = [.junk ⟨1, 0⟩, .req ⟨1, 0⟩ getReq]
#guard httpOf .default [.accept 1, .recv 1 (get ++ get), .send 1 (ascii "hello\r\n\r\n"),
    .send 1 (ok.render now false)] = [.req ⟨1, 0⟩ getReq, .req ⟨1, 1⟩ getReq, .junk ⟨1, 0⟩]

-- The order between connections is kept: the response on 1 precedes the request on 2.
#guard httpOf .default
    [.accept 1, .accept 2, .recv 1 get, .send 1 (ok.render now true), .recv 2 get] =
  [.req ⟨1, 0⟩ getReq, .resp ⟨1, 0⟩ sent, .req ⟨2, 0⟩ getReq]

/-! `Expect: 100-continue`. `expecting` is a head whose client may wait before it sends the body
`abc`, and `posted` is the request. -/

def expectingHead (version expect : String) : Bytes :=
  ascii ("POST /a " ++ version ++ "\r\nHost: x\r\n" ++ expect ++ "Content-Length: 3\r\n\r\n")
def expecting : Bytes := expectingHead "HTTP/1.1" "Expect: 100-Continue\r\n"
def posted : Request :=
  ⟨ascii "POST", ascii "/a", [⟨ascii "Host", ascii "x"⟩, ⟨ascii "Expect", ascii "100-Continue"⟩,
    ⟨ascii "Content-Length", ascii "3"⟩], ascii "abc", ascii "HTTP/1.1"⟩

-- `100 Continue` is no event. The response after it is the answer to the request.
#guard httpOf .default [.accept 1, .recv 1 expecting, .send 1 continueResponse,
    .recv 1 (ascii "abc"), .send 1 (ok.render now false)] =
  [.req ⟨1, 0⟩ posted, .resp ⟨1, 0⟩ sent]
-- It may be sent in pieces, and the body may arrive in between.
#guard httpOf .default [.accept 1, .recv 1 expecting, .send 1 (continueResponse.take 9),
    .recv 1 (ascii "abc"), .send 1 (continueResponse.drop 9 ++ ok.render now false)] =
  [.req ⟨1, 0⟩ posted, .resp ⟨1, 0⟩ sent]
-- The server need not send it.
#guard httpOf .default [.accept 1, .recv 1 (expecting ++ ascii "abc"),
    .send 1 (ok.render now false)] =
  [.req ⟨1, 0⟩ posted, .resp ⟨1, 0⟩ sent]
-- If the body is refused after it, the refusal is the answer.
#guard httpOf .default [.accept 1,
    .recv 1 (ascii ("POST / HTTP/1.1\r\nHost: x\r\nExpect: 100-continue\r\n" ++
      "Transfer-Encoding: chunked\r\n\r\n")),
    .send 1 continueResponse, .recv 1 (ascii "x\r\n"),
    .send 1 ((Response.refusal .malformed).render now true)] =
  [.bad ⟨1, 0⟩ .malformed, .resp ⟨1, 0⟩ (.refusal .malformed)]

/-- What the server sends in answer to the bytes `received` is not allowed. -/
def notAllowed (received sent : Bytes) : Bool :=
  httpOf .default [.accept 1, .recv 1 received, .send 1 sent] =
    httpOf .default [.accept 1, .recv 1 received] ++ [.junk ⟨1, 0⟩]

#guard ¬ notAllowed expecting continueResponse
-- twice, or with the response before the body has arrived
#guard notAllowed expecting (continueResponse ++ continueResponse)
#guard notAllowed expecting (continueResponse ++ ok.render now false)
#guard notAllowed expecting (ok.render now false)
-- before the head is whole, and for a request that does not expect it
#guard notAllowed [] continueResponse
#guard notAllowed (expecting.take 30) continueResponse
#guard notAllowed (expectingHead "HTTP/1.1" "") continueResponse
#guard notAllowed (expectingHead "HTTP/1.1" "Expect: 200-ok\r\n") continueResponse
#guard notAllowed (expectingHead "HTTP/1.0" "Expect: 100-continue\r\n") continueResponse
#guard notAllowed get continueResponse
-- and after the response
#guard httpOf .default [.accept 1, .recv 1 (expecting ++ ascii "abc"),
    .send 1 (ok.render now false ++ continueResponse)] =
  [.req ⟨1, 0⟩ posted, .resp ⟨1, 0⟩ sent, .junk ⟨1, 1⟩]

end Wandler.Tests
