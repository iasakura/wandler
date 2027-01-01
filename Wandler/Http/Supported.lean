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

/-- A path, and a query if there is one. -/
def withQuery (path : Bytes) : (query : Option Bytes) → Bytes
  | none => path
  | some query => path ++ ascii "?" ++ query

/-- The bytes of a request target. -/
def Rfc9112.Target.bytes : Target → Bytes
  | .origin path query => withQuery path query
  | .absolute scheme none path query => withQuery (scheme ++ ascii ":" ++ path) query
  | .absolute scheme (some name) path query =>
    withQuery (scheme ++ ascii "://" ++ name ++ path) query
  | .authority host port => host ++ ascii ":" ++ port
  | .asterisk => ascii "*"

/-- The bytes of a version. -/
def Rfc9112.Version.bytes (version : Version) : Bytes :=
  ascii "HTTP/" ++ version.major ++ ascii "." ++ version.minor

/-- The target that a handler gets, for a request with the method `method`. It is a path with or
without a query, or `*`, in every form of the target. It is what HTTP/2 has in ":path" (`H2.IsPath`).

A target in absolute-form stands for the one that a client sends "directly to an origin server":

* 3.2.1: "a client MUST send only the absolute path and query components of the target URI as the
  request-target. If the target URI's path component is empty, the client MUST send "/" as the path".
* 3.2.4: for "an OPTIONS request with an absolute-form of request-target in which the URI has an
  empty path and no query component", it is "*".

The other forms stay as they were sent. -/
def Rfc9112.Target.forHandler (method : Bytes) : Target → Bytes
  | .absolute _ _ path query =>
    if method = ascii "OPTIONS" ∧ path = [] ∧ query = none then ascii "*"
    else withQuery (if path = [] then ascii "/" else path) query
  | target => target.bytes

/-- The fields that a handler gets, for a request with the fields `fields`. 3.2.2: "When an origin
server receives a request with an absolute-form of request-target, the origin server MUST ignore the
received Host header field (if any) and instead use the host information of the request-target." So
the field `host` has the authority of the target, in place of what the client sent there. In HTTP/2
it has the ":authority" in the same way (`H2.handlerFields`). -/
def Rfc9112.Target.fieldsForHandler (fields : List Field) : Target → List Field
  | .absolute _ (some name) _ _ => Fields.withHost name fields
  | _ => fields

/-- The request that a tree stands for. The version stays as it was sent, and the body is without its
transfer coding. -/
def Rfc9112.Request.toRequest (tree : Rfc9112.Request) : Wandler.Request where
  method := tree.line.method
  target := tree.line.target.forHandler tree.line.method
  fields := tree.line.target.fieldsForHandler tree.fields
  body := tree.body.data
  proto := tree.line.version.bytes

/-- The scheme of a URI that Wandler serves: `http` or `https`, in upper or lower case (RFC 3986, 3.1).
A URI with another scheme need not have a host, or a path that starts with a slash.

The server does not compare the scheme with the connection. A request for an `https` URI comes inside TLS
(`tcp.ListenTLS`) or from a gateway that has it, and the server takes the word of the client or of the
gateway (RFC 9110, 7.4). -/
def IsHttpScheme (scheme : Bytes) : Prop :=
  Bytes.toLower scheme = ascii "http" ∨ Bytes.toLower scheme = ascii "https"

/-- The authority of a URI that Wandler serves: `uri-host [ ":" port ]`, with a host that is not empty.

* RFC 9110, 4.2.1, of an `http` URI "with an empty host identifier": "A recipient that processes such a
  URI reference MUST reject it as invalid." 4.2.2 says the same for `https`.
* There is no userinfo. RFC 9110, 4.2.4: "a recipient SHOULD parse for userinfo and treat its presence
  as an error". -/
def IsHttpAuthority (authority : Bytes) : Prop :=
  ∃ host port : Bytes, authority = host ++ port ∧ Rfc9110.uriHost host ∧ host ≠ [] ∧
    Rule.opt (":" ++ Rfc3986.port) port

/-- A URI that Wandler serves, as far as its scheme and its authority say. In HTTP/2 the two are the
":scheme" and the ":authority", with the same conditions (`H2.Supported`). -/
def IsHttpUri (scheme : Bytes) (authority : Option Bytes) : Prop :=
  IsHttpScheme scheme ∧ ∃ name, authority = some name ∧ IsHttpAuthority name

/-- A server with the limits `limits` serves the request with the tree `tree`, which was sent as the
bytes `message`. -/
structure Supported (limits : Limits) (message : Bytes) (tree : Rfc9112.Request) : Prop where
  /-- The start line, the fields and the empty line after them have at most `limits.head` bytes.
  `crlf2` is the CRLF that ends a line and the empty line after it (4 bytes). The first one in a
  request ends its fields, so the request has one that ends in its first `limits.head` bytes. (The
  bytes of a chunked body are more than its data, so the length of `message` does not say this.) -/
  head : ∃ head rest : Bytes, message = head ++ crlf2 ++ rest ∧ head.length + 4 ≤ limits.head
  /-- The body, without its transfer coding, has at most `limits.body` bytes. -/
  body : tree.body.data.length ≤ limits.body
  /-- The version is HTTP/1.1 or HTTP/1.0. -/
  version : tree.line.version = .http11 ∨ tree.line.version = .http10
  /-- Not `CONNECT`: after its response the connection is a tunnel. -/
  notConnect : tree.line.method ≠ ascii "CONNECT"
  /-- A target in absolute-form is an `http` or `https` URI with a host and without userinfo. -/
  target : ∀ scheme authority path query,
    tree.line.target = .absolute scheme authority path query → IsHttpUri scheme authority
  /-- No transfer coding but `chunked`: there is no `Transfer-Encoding`, or one whose value is
  `chunked`, and then there is no `Content-Length`. A request with both may be an attempt to let two
  servers see different requests (RFC 9112, 6.3, rule 3). -/
  coding : Fields.values tree.fields (ascii "transfer-encoding") = [] ∨
    ((∃ value, Fields.values tree.fields (ascii "transfer-encoding") = [value] ∧
        Bytes.toLower value = ascii "chunked") ∧
      Fields.values tree.fields (ascii "content-length") = [])
  /-- A chunked body has at most `limits.overhead` bytes that are not its data: the sizes of the
  chunks, their extensions, the trailer fields and the CRLFs. Any other body is its data, and has no
  such bytes. The body is what follows the first empty line. Where there are more empty lines, the
  first leaves the most bytes, so this is a condition on all of them. -/
  overhead : ∀ head body : Bytes, message = head ++ crlf2 ++ body →
    body.length ≤ tree.body.data.length + limits.overhead

/-- A server with the limits `larger` does not have the reason `why` of one with the limits `limits`
to refuse something: the reason is a limit, and `larger` has a larger one. -/
def Refusal.LiftedBy (limits larger : Limits) : Refusal → Prop
  | .malformed => False
  | .headTooLong => limits.head < larger.head
  | .bodyTooLong => limits.body < larger.body ∨ limits.overhead < larger.overhead

/-! ## Responses -/

/-- The response that a tree stands for. The fields that delimit the message or manage the
connection are dropped: a handler does not choose them. So are the version and the reason phrase. -/
def Rfc9112.Response.toResponse (tree : Rfc9112.Response) : Wandler.Response where
  status := decimal tree.line.status
  fields := tree.fields.filter (!·.isReserved)
  body := tree.body.data

/-- The specification reads the response with the tree `tree`, sent in answer to a request with
`question`. -/
structure Understood (question : Question) (tree : Rfc9112.Response) : Prop where
  /-- The version is HTTP/1.1. -/
  http11 : tree.line.version = .http11
  /-- Not an interim response (1xx): one is not the answer to its request, but comes before the
  answer (RFC 9110, 15.2). -/
  final : ¬ (100 ≤ decimal tree.line.status ∧ decimal tree.line.status ≤ 199)
  /-- No transfer coding but `chunked`: there is no `Transfer-Encoding`, or one whose value is
  `chunked`, and then there is no `Content-Length`. There is none in a response without a body, and
  none in one to a client of HTTP/1.0, which may not know of it: "A server MUST NOT send a response
  containing Transfer-Encoding unless the corresponding request indicates HTTP/1.1 (or later minor
  revisions)" (RFC 9112, 6.1). -/
  coding : Fields.values tree.fields (ascii "transfer-encoding") = [] ∨
    ((∃ value, Fields.values tree.fields (ascii "transfer-encoding") = [value] ∧
        Bytes.toLower value = ascii "chunked") ∧
      Fields.values tree.fields (ascii "content-length") = [] ∧
      ¬ NoBody question.method (decimal tree.line.status) ∧
      question.version = ascii "HTTP/1.1")
  /-- A chunked body has no chunk extensions and no trailer fields. -/
  plainChunks : ∀ chunks last trailers, tree.body = .chunked chunks last trailers →
    (∀ chunk ∈ chunks, chunk.ext = []) ∧ last.ext = [] ∧ trailers = []
  /-- The body does not last until the connection is closed (RFC 9112, 6.3, rule 8): the response
  says how long it is. -/
  delimited : ¬ ResponseFraming question.method tree.line.version (decimal tree.line.status)
    tree.fields .close

end Wandler
