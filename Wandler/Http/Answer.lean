/-
What a program sends to another HTTP server, and what it makes of the answer.

* `Request.asSent` is the request that the other server gets when a program asks with a `Request`, and
  `Request.bytes` are its bytes. `Request.Askable` says which requests can be sent.
* `IsAnswer method received tree` says that the bytes `received`, which are all that came back on the
  connection, have the response with the syntax tree `tree` in them. It is made of the relation
  `IsResponse` of `Wandler/Http/Rfc9112.lean`. `Readable` lists what is not read.
* `readAnswer` finds that response. It is what a model computes from an answer
  (`Procedure.askHttp` in `Wandler/App/AskHttp.lean`).

`Wandler/Http/AnswerAgree.lean` proves that the bytes of a request read back as that request, and that
`readAnswer` computes `IsAnswer`. So `readAnswer` and the functions before it need no review.

`parseResponse` in `Wandler/Http/Message.lean` is another reader, for what a server of Wandler sends.
That server never sends an interim response, a chunked body, or a body that ends with the connection.
-/
module

public import Wandler.Http.Supported

@[expose] public section

namespace Wandler

open Rfc9112

/-! ## The request -/

/-- The host that `request` is for, when it is sent to the server at `address`: the value of its field
`host`, if it has one. -/
def Request.hostAt (address : Bytes) (request : Request) : Bytes :=
  (Fields.values request.fields (ascii "host")).headD address

/-- The request says how long its body is. "A user agent SHOULD send Content-Length in a request when the
method defines a meaning for enclosed content and it is not sending Transfer-Encoding. [...] A user
agent SHOULD NOT send a Content-Length header field when the request message does not contain content
and the method semantics do not anticipate such data" (RFC 9110, 8.6). -/
def Request.saysLength (request : Request) : Bool :=
  request.body ≠ [] || request.method = ascii "POST" || request.method = ascii "PUT" ||
    request.method = ascii "PATCH"

/-- The request that the server at `address` gets when a program asks with `request`. It has two fields
more: `host`, unless the program has chosen one, and the length of the body. It does not say
`connection: close`, so the server may go on with the TCP connection after the response
(`Wandler/Http/KeepAlive.lean`). -/
def Request.asSent (address : Bytes) (request : Request) : Request where
  method := request.method
  target := request.target
  fields :=
    (if Fields.values request.fields (ascii "host") = [] then [⟨ascii "host", address⟩] else []) ++
    request.fields ++
    (if request.saysLength then
      [⟨ascii "content-length", Bytes.ofNat request.body.length⟩] else [])
  body := request.body
  proto := ascii "HTTP/1.1"

/-- The bytes of a request. -/
def Request.bytes (request : Request) : Bytes :=
  request.method ++ ascii " " ++ request.target ++ ascii " " ++ request.proto ++
    request.fields.flatMap (crlf ++ ·.render) ++ crlf2 ++ request.body

/-- A program can send `request` to the server at `address`. -/
structure Request.Askable (address : Bytes) (request : Request) : Prop where
  /-- The method is a `token`, and not `CONNECT`: after the response to that the connection is a tunnel. -/
  method : request.method ≠ [] ∧ request.method.all Byte.isToken ∧ request.method ≠ ascii "CONNECT"
  /-- The target is a path with or without a query, or `*` in an `OPTIONS` request. It is not a URI:
  the host is in the field `host`. -/
  target : isOriginForm request.target ∨
    (request.method = ascii "OPTIONS" ∧ request.target = ascii "*")
  /-- The fields are such as a handler may add to a response. So none of them says how long the body is,
  or is about the connection, and none has a line break in it. -/
  fields : ∀ field ∈ request.fields, field.Addable
  /-- There is one host, and it is valid. -/
  host : (Fields.values request.fields (ascii "host")).length ≤ 1 ∧
    isHostPort (request.hostAt address)

instance (address : Bytes) (request : Request) : Decidable (request.Askable address) :=
  decidable_of_iff
    ((request.method ≠ [] ∧ request.method.all Byte.isToken ∧ request.method ≠ ascii "CONNECT") ∧
      (isOriginForm request.target ∨
        (request.method = ascii "OPTIONS" ∧ request.target = ascii "*")) ∧
      (∀ field ∈ request.fields, field.Addable) ∧
      (Fields.values request.fields (ascii "host")).length ≤ 1 ∧ isHostPort (request.hostAt address))
    ⟨fun ⟨method, target, fields, host⟩ => ⟨method, target, fields, host⟩,
      fun ⟨method, target, fields, host⟩ => ⟨method, target, fields, host⟩⟩

/-! ## The answer -/

/-- An interim response: "A server can send a 1xx response [...] prior to sending the final response to
the request" (RFC 9110, 15.2). -/
def Rfc9112.Response.Interim (tree : Rfc9112.Response) : Prop :=
  100 ≤ decimal tree.line.status ∧ decimal tree.line.status ≤ 199

/-- The body of the response with the tree `tree`, to a request with the method `method`, ends when the
server closes the connection. -/
def Rfc9112.Response.EndsWithConnection (method : Bytes) (tree : Rfc9112.Response) : Prop :=
  ResponseFraming method tree.line.version (decimal tree.line.status) tree.fields .close

/-- A program reads the response with the tree `tree`, which answers a request with the method
`method`. Each condition is one kind of response that is valid and not read. -/
structure Readable (method : Bytes) (tree : Rfc9112.Response) : Prop where
  /-- The version is HTTP/1.1 or HTTP/1.0. -/
  version : tree.line.version = .http11 ∨ tree.line.version = .http10
  /-- A response that may have a body has no transfer coding but `chunked`, and then no
  `Content-Length`. A message with both "might indicate an attempt to perform request smuggling
  (Section 11.2) or response splitting (Section 11.1) and ought to be handled as an error"
  (RFC 9112, 6.3, rule 3). -/
  coding : NoBody method (decimal tree.line.status) ∨
    Fields.values tree.fields (ascii "transfer-encoding") = [] ∨
    ((∃ value, Fields.values tree.fields (ascii "transfer-encoding") = [value] ∧
        Bytes.toLower value = ascii "chunked") ∧
      Fields.values tree.fields (ascii "content-length") = [])

/-- `received` is all that a program got on a connection on which it had sent one request, with the
method `method`. The answer in it is the response with the tree `tree`. A connection is one of `DialEvent`
(`Wandler/Dial/History.lean`): if the TCP connection had been used before, what came then does not count. -/
inductive IsAnswer (method : Bytes) : (received : Bytes) → (tree : Rfc9112.Response) → Prop
  /-- "A client MUST be able to parse one or more 1xx responses received prior to a final response, even
  if the client does not expect one. A user agent MAY ignore unexpected 1xx responses"
  (RFC 9110, 15.2). -/
  | interim {message received : Bytes} {first tree : Rfc9112.Response} :
      IsResponse method message first → Readable method first → first.Interim →
      IsAnswer method received tree →
      IsAnswer method (message ++ received) tree
  /-- The response says where it ends. What the server sends after it is dropped: "If the final response
  to the last request on a connection has been completely received and there remains additional data to
  read, a user agent MAY discard the remaining data" (RFC 9112, 6.3). Then the TCP connection is not used
  again (`LeavesOpen` in `Wandler/Http/KeepAlive.lean`). -/
  | final {message rest : Bytes} {tree : Rfc9112.Response} :
      IsResponse method message tree → Readable method tree → ¬ tree.Interim →
      ¬ tree.EndsWithConnection method →
      IsAnswer method (message ++ rest) tree
  /-- The response ends with the connection. Then all that came is the response. -/
  | close {message : Bytes} {tree : Rfc9112.Response} :
      IsResponse method message tree → Readable method tree → ¬ tree.Interim →
      tree.EndsWithConnection method →
      IsAnswer method message tree

/-! ## The answer, as a function -/

/-- The version and the status of a status line. -/
def readVersionStatus (line : Bytes) : Option (Version × Nat) :=
  match cutByte 32 line with
  | none => none
  | some (version, rest) =>
    match cutByte 32 rest with
    | none => none
    | some (status, reason) =>
      if (version = ascii "HTTP/1.1" ∨ version = ascii "HTTP/1.0") ∧
          status.length = 3 ∧ status.all Byte.isDigit ∧ reason.all Byte.isFieldValue then
        some (if version = ascii "HTTP/1.1" then .http11 else .http10, decimal status)
      else none

/-- How the body of a response is delimited, which answers a request with the method `method`. -/
def answerFraming (method : Bytes) (version : Version) (status : Nat) (fields : List Field) :
    Option Framing :=
  if method = ascii "HEAD" ∨ (100 ≤ status ∧ status ≤ 199) ∨ status = 204 ∨ status = 304 then
    some .none
  else if Fields.values fields (ascii "transfer-encoding") = [] ∧
      Fields.values fields (ascii "content-length") = [] then
    some .close
  else match Fields.bodyKind fields with
    | some (.length n) => some (.length n)
    | some .chunked => if version = .http11 then some .chunked else none
    | none => none

/-- The body that is delimited so, at the start of `bs`, which is all that comes after the head. A
chunked body has fewer bytes than `bs`, so the limits of `readChunks` do not matter here. -/
def readAnswerBody : Framing → (bs : Bytes) → Option Bytes
  | .none, _ => some []
  | .length n, bs => if n ≤ bs.length then some (bs.take n) else none
  | .chunked, bs =>
    match readChunks bs.length bs.length [] bs with
    | .done data _ => some data
    | _ => none
  | .close, bs => some bs

/-- The response in `received`, which is all that a program got on a connection on which it had sent one
request, with the method `method`. -/
def readAnswer (method received : Bytes) : Option Response :=
  match _split : splitHead received with
  | none => none
  | some (head, after) =>
    match readLines head with
    | none => none
    | some (start, fields) =>
      match readVersionStatus start with
      | none => none
      | some (version, status) =>
        if 100 ≤ status ∧ status ≤ 199 then readAnswer method after
        else
          (answerFraming method version status fields).bind fun framing =>
            (readAnswerBody framing after).map fun body =>
              ⟨status, fields.filter (!·.isReserved), body⟩
termination_by received.length
decreasing_by have := splitHead_length _split; omega

end Wandler
