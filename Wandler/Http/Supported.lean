/-
What Wandler makes of the messages of RFC 9112 (`Wandler/Http/Rfc9112.lean`).

* `Rfc9112.Request.toRequest` and `Rfc9112.Response.toResponse`: what a syntax tree means, as the
  `Request` that a handler gets and the `Response` that it gives.
* `Supported`: the requests that Wandler serves. Every other request of the RFC is refused, with
  a `400 Bad Request`. Each condition is one kind of request that is valid and refused. To support
  that kind is to remove the condition.
* `Understood`: the responses that the specification reads in the bytes that a server sends. A
  server that sends any other response has a history that is not well-formed (`Wf`), so this
  list limits what a server may send, not what is proved of it.

This file has no theorems. `Wandler/Http/Agree.lean` proves that `parseRequest` and
`parseResponse` read exactly the supported requests and the understood responses.
-/
module

public import Wandler.Http.Rfc9112

@[expose] public section

namespace Wandler

open Rfc9112

/-! ## Requests -/

/-- The bytes of a request target. -/
def Rfc9112.Target.bytes : Target → Bytes
  | .origin path none => path
  | .origin path (some query) => path ++ ascii "?" ++ query
  | .absolute uri => uri
  | .authority host port => host ++ ascii ":" ++ port
  | .asterisk => ascii "*"

/-- The bytes of a version. -/
def Rfc9112.Version.bytes (version : Version) : Bytes :=
  ascii "HTTP/" ++ version.major ++ ascii "." ++ version.minor

/-- The request that a tree stands for. The target and the version stay as they were sent, and the
body is without its transfer coding. -/
def Rfc9112.Request.toRequest (tree : Rfc9112.Request) : Wandler.Request where
  method := tree.line.method
  target := tree.line.target.bytes
  fields := tree.fields
  body := tree.body.data
  proto := tree.line.version.bytes

/-- Wandler serves the request with the tree `tree`, which was sent as the bytes `message`. -/
structure Supported (message : Bytes) (tree : Rfc9112.Request) : Prop where
  /-- The start line, the fields and the empty line after them have at most `maxHead` bytes.
  `crlf2` is the CRLF that ends a line and the empty line after it (4 bytes). The first one in a
  request ends its fields, so the request has one that ends in its first `maxHead` bytes. (The
  bytes of a chunked body are more than its data, so the length of `message` does not say this.) -/
  head : ∃ head rest : Bytes, message = head ++ crlf2 ++ rest ∧ head.length + 4 ≤ maxHead
  /-- The body, without its transfer coding, has at most `maxBody` bytes. -/
  body : tree.body.data.length ≤ maxBody
  /-- The version is HTTP/1.1 or HTTP/1.0. -/
  version : tree.line.version = .http11 ∨ tree.line.version = .http10
  /-- Not `CONNECT`: after its response the connection is a tunnel. -/
  notConnect : tree.line.method ≠ ascii "CONNECT"
  /-- No transfer coding but `chunked`: there is no `Transfer-Encoding`, or one whose value is
  `chunked`, and then there is no `Content-Length`. A request with both may be an attempt to let two
  servers see different requests (RFC 9112, 6.3, rule 3). -/
  coding : Fields.values tree.fields (ascii "transfer-encoding") = [] ∨
    ((∃ value, Fields.values tree.fields (ascii "transfer-encoding") = [value] ∧
        Bytes.toLower value = ascii "chunked") ∧
      Fields.values tree.fields (ascii "content-length") = [])
  /-- In a chunked body: no chunk extensions, sizes of at most 16 digits, and no trailer fields. -/
  chunks : ∀ chunks last trailers, tree.body = .chunked chunks last trailers →
    (∀ chunk ∈ chunks, chunk.ext = [] ∧ chunk.size.length ≤ 16) ∧
      last.ext = [] ∧ last.zeros.length ≤ 16 ∧ trailers = []
  /-- No host in brackets (`IP-literal`, RFC 3986, 3.2.2: an IPv6 address), neither in the target
  nor in `Host`. A bracket can be nowhere else in them. -/
  noBracket : ¬ ascii "[" ⊆ tree.line.target.bytes ∧
    ∀ value ∈ Fields.values tree.fields (ascii "host"), ¬ ascii "[" ⊆ value

/-! ## Responses -/

/-- The response that a tree stands for. The fields that delimit the message or manage the
connection are dropped: a handler does not choose them. So are the version and the reason phrase. -/
def Rfc9112.Response.toResponse (tree : Rfc9112.Response) : Wandler.Response where
  status := decimal tree.line.status
  fields := tree.fields.filter (!·.isFraming)
  body := tree.body.data

/-- The specification reads the response with the tree `tree`, sent in answer to a request with the
method `method`. -/
structure Understood (method : Bytes) (tree : Rfc9112.Response) : Prop where
  /-- The version is HTTP/1.1. -/
  http11 : tree.line.version = .http11
  /-- Not an interim response (1xx): one is not the answer to its request, but comes before the
  answer (RFC 9110, 15.2). -/
  final : ¬ (100 ≤ decimal tree.line.status ∧ decimal tree.line.status ≤ 199)
  /-- No `Transfer-Encoding`, so no chunked body. -/
  notCoded : Fields.values tree.fields (ascii "transfer-encoding") = []
  /-- The body does not last until the connection is closed (RFC 9112, 6.3, rule 8): the response
  says how long it is. -/
  delimited :
    ¬ ResponseFraming method tree.line.version (decimal tree.line.status) tree.fields .close

end Wandler
