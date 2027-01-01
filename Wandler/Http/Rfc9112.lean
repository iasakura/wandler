/-
RFC 9112, "HTTP/1.1": what the bytes of a request and of a response are.

`IsRequest message tree` says that the bytes `message` are a request, and that `tree` is its
syntax tree. `IsResponse method message tree` says the same of a response to a request with the
method `method`. Both are at the end of this file, under "2.1. Message Format".

To review this file, put RFC 9112 beside it. Each definition is one rule of the RFC, under the
number of its section. Where the RFC gives a rule in ABNF, the definition quotes it, and is that
rule in the notation of `Wandler/Http/Abnf.lean`, or a relation with the same parts in the same
order. Where the RFC gives a rule in prose, the definition quotes the sentence.

The relations are strict. Where the RFC says that a recipient MAY also accept something (a line
that ends in a bare LF, an empty line before a request, `Content-Length: 5, 5`), they do not.

A tree keeps the parts of a message that the rules name. It drops what no rule looks at: the
whitespace around a field value, and the delimiters.

This file has no theorems. What is proved about these relations is in `Wandler/Http/Agree.lean`
(the parsers read exactly these messages) and `Wandler/Http/Unique.lean` (a message is read in one
way).
-/
module

public import Wandler.Http.Rfc9110
public import Wandler.Http.Message

@[expose] public section

namespace Wandler.Rfc9112

open Rule Rfc5234 Rfc9110

/-! ## 2.3. HTTP Version -/

/-- The tree of an `HTTP-version`: its two digits. -/
structure Version where
  major : Bytes
  minor : Bytes
deriving Repr, DecidableEq

def Version.http10 : Version := ⟨ascii "1", ascii "0"⟩
def Version.http11 : Version := ⟨ascii "1", ascii "1"⟩

/-- `HTTP-name = %s"HTTP"` -/
def httpName : Rule := exact "HTTP"

/-- `HTTP-version = HTTP-name "/" DIGIT "." DIGIT` -/
inductive IsVersion : Bytes → Version → Prop
  | mk {name major minor : Bytes} :
      httpName name → DIGIT major → DIGIT minor →
      IsVersion (name ++ ascii "/" ++ major ++ ascii "." ++ minor) ⟨major, minor⟩

/-! ## 3. Request Line -/

/-- 3.1: `method = token` -/
def method : Rule := token

/-- The tree of a `request-target`: which of the four forms it has, and the parts of that form. -/
inductive Target where
  /-- `origin-form = absolute-path [ "?" query ]` -/
  | origin (path : Bytes) (query : Option Bytes)
  /-- `absolute-form = absolute-URI`. 3.3: "a server will parse the URI into its generic components
  for further evaluation." -/
  | absolute (scheme : Bytes) (authority : Option Bytes) (path : Bytes) (query : Option Bytes)
  /-- `authority-form = uri-host ":" port` -/
  | authority (host port : Bytes)
  /-- `asterisk-form = "*"` -/
  | asterisk
deriving Repr, DecidableEq

/-- 3.2: `request-target = origin-form / absolute-form / authority-form / asterisk-form`, for a
request with the method `method`. The method decides which forms are allowed:

* 3.2.3: "The "authority-form" of request-target is only used for CONNECT requests", and "When
  making a CONNECT request to establish a tunnel through one or more proxies, a client MUST send
  only the host and port of the tunnel destination as the request-target."
* 3.2.4: "The "asterisk-form" of request-target is only used for a server-wide OPTIONS request". -/
inductive IsTarget (method : Bytes) : Bytes → Target → Prop
  /-- 3.2.1: `origin-form = absolute-path [ "?" query ]`, without the query. -/
  | origin {path : Bytes} :
      method ≠ ascii "CONNECT" → absolutePath path →
      IsTarget method path (.origin path none)
  /-- 3.2.1: `origin-form = absolute-path [ "?" query ]`, with the query. -/
  | originQuery {path query : Bytes} :
      method ≠ ascii "CONNECT" → absolutePath path → Rfc3986.query query →
      IsTarget method (path ++ ascii "?" ++ query) (.origin path (some query))
  /-- 3.2.2: `absolute-form = absolute-URI` -/
  | absolute {uri scheme path : Bytes} {authority query : Option Bytes} :
      method ≠ ascii "CONNECT" → Rfc3986.IsAbsoluteURI uri scheme authority path query →
      IsTarget method uri (.absolute scheme authority path query)
  /-- 3.2.3: `authority-form = uri-host ":" port` -/
  | authority {host port : Bytes} :
      method = ascii "CONNECT" → uriHost host → Rfc3986.port port →
      IsTarget method (host ++ ascii ":" ++ port) (.authority host port)
  /-- 3.2.4: `asterisk-form = "*"` -/
  | asterisk :
      method = ascii "OPTIONS" →
      IsTarget method (ascii "*") .asterisk

/-- The tree of a `request-line`. -/
structure RequestLine where
  method : Bytes
  target : Target
  version : Version
deriving Repr, DecidableEq

/-- 3: `request-line = method SP request-target SP HTTP-version` -/
inductive IsRequestLine : Bytes → RequestLine → Prop
  | mk {methodBytes targetBytes versionBytes : Bytes} {target : Target} {version : Version} :
      method methodBytes → IsTarget methodBytes targetBytes target →
      IsVersion versionBytes version →
      IsRequestLine (methodBytes ++ ascii " " ++ targetBytes ++ ascii " " ++ versionBytes)
        ⟨methodBytes, target, version⟩

/-! ## 4. Status Line -/

/-- `status-code = 3DIGIT` -/
def statusCode : Rule := times 3 DIGIT

/-- `reason-phrase = 1*( HTAB / SP / VCHAR / obs-text )` -/
def reasonPhrase : Rule := many1 (HTAB ||| SP ||| VCHAR ||| obsText)

/-- The tree of a `status-line`. `reason` is empty if there is no `reason-phrase`. -/
structure StatusLine where
  version : Version
  /-- The three digits of the status code. -/
  status : Bytes
  reason : Bytes
deriving Repr, DecidableEq

/-- `status-line = HTTP-version SP status-code SP [ reason-phrase ]` -/
inductive IsStatusLine : Bytes → StatusLine → Prop
  | mk {versionBytes status reason : Bytes} {version : Version} :
      IsVersion versionBytes version → statusCode status → opt reasonPhrase reason →
      IsStatusLine (versionBytes ++ ascii " " ++ status ++ ascii " " ++ reason)
        ⟨version, status, reason⟩

/-! ## 5. Field Syntax -/

/-- `field-line = field-name ":" OWS field-value OWS`. The tree of a field line is its name and its
value (`Field`). -/
inductive IsFieldLine : Bytes → Field → Prop
  | mk {name before value after : Bytes} :
      fieldName name → OWS before → fieldValue value → OWS after →
      IsFieldLine (name ++ ascii ":" ++ before ++ value ++ after) ⟨name, value⟩

/-- `*( field-line CRLF )`: the header section of a message (2.1), and the trailer section of a
chunked body (7.1.2). -/
inductive IsFieldSection : Bytes → List Field → Prop
  | nil : IsFieldSection [] []
  | cons {line rest : Bytes} {field : Field} {fields : List Field} :
      IsFieldLine line field → IsFieldSection rest fields →
      IsFieldSection (line ++ crlf ++ rest) (field :: fields)

/-! ## 7.1. Chunked Transfer Coding -/

/-- 7.1: `chunk-size = 1*HEXDIG` -/
def chunkSize : Rule := many1 HEXDIG

/-- 7.1.1: `chunk-ext-name = token` -/
def chunkExtName : Rule := token

/-- 7.1.1: `chunk-ext-val = token / quoted-string` -/
def chunkExtVal : Rule := token ||| quotedString

/-- 7.1.1: `chunk-ext = *( BWS ";" BWS chunk-ext-name [ BWS "=" BWS chunk-ext-val ] )` -/
def chunkExt : Rule :=
  many (BWS ++ ";" ++ BWS ++ chunkExtName ++ opt (BWS ++ "=" ++ BWS ++ chunkExtVal))

/-- The tree of a `chunk`. -/
structure Chunk where
  /-- The hexadecimal digits of the size. -/
  size : Bytes
  ext : Bytes
  data : Bytes
deriving Repr, DecidableEq

/-- 7.1: `chunk = chunk-size [ chunk-ext ] CRLF chunk-data CRLF`, where
`chunk-data = 1*OCTET ; a sequence of chunk-size octets`. -/
inductive IsChunk : Bytes → Chunk → Prop
  | mk {size ext data : Bytes} :
      chunkSize size → opt chunkExt ext → data ≠ [] → data.length = hexadecimal size →
      IsChunk (size ++ ext ++ crlf ++ data ++ crlf) ⟨size, ext, data⟩

/-- The tree of a `last-chunk`. -/
structure LastChunk where
  zeros : Bytes
  ext : Bytes
deriving Repr, DecidableEq

/-- 7.1: `last-chunk = 1*("0") [ chunk-ext ] CRLF` -/
inductive IsLastChunk : Bytes → LastChunk → Prop
  | mk {zeros ext : Bytes} :
      many1 "0" zeros → opt chunkExt ext →
      IsLastChunk (zeros ++ ext ++ crlf) ⟨zeros, ext⟩

/-! ## 6. Message Body -/

/-- The tree of a message body. -/
inductive Body where
  /-- 6: `message-body = *OCTET`, with no transfer coding. -/
  | plain (data : Bytes)
  /-- 7.1: `chunked-body = *chunk last-chunk trailer-section CRLF` -/
  | chunked (chunks : List Chunk) (last : LastChunk) (trailers : List Field)
deriving Repr, DecidableEq

/-- The content that a body carries: for a chunked body, the data of its chunks. -/
def Body.data : Body → Bytes
  | .plain data => data
  | .chunked chunks _ _ => chunks.flatMap Chunk.data

/-- 7.1: `chunked-body = *chunk last-chunk trailer-section CRLF`, where
`trailer-section = *( field-line CRLF )` (7.1.2). -/
inductive IsChunkedBody : Bytes → Body → Prop
  | last {lastBytes trailerBytes : Bytes} {last : LastChunk} {trailers : List Field} :
      IsLastChunk lastBytes last → IsFieldSection trailerBytes trailers →
      IsChunkedBody (lastBytes ++ trailerBytes ++ crlf) (.chunked [] last trailers)
  | chunk {chunkBytes rest : Bytes} {chunk : Chunk} {chunks : List Chunk} {last : LastChunk}
      {trailers : List Field} :
      IsChunk chunkBytes chunk → IsChunkedBody rest (.chunked chunks last trailers) →
      IsChunkedBody (chunkBytes ++ rest) (.chunked (chunk :: chunks) last trailers)

/-! ## 6.3. Message Body Length

"The length of a message body is determined by one of the following (in order of precedence)":
eight rules. A `Framing` is the result of these rules. `RequestFraming` and `ResponseFraming` are
the rules: each constructor is one rule, and assumes that no rule before it applies. Where the
rules say that the framing is invalid, there is no constructor, so the bytes are not a message. -/

/-- How a recipient finds the end of a message body. -/
inductive Framing where
  /-- The message ends with the empty line after its fields: it has no body. -/
  | none
  /-- The body has this many bytes. -/
  | length (n : Nat)
  /-- The body is a `chunked-body`, which says itself where it ends. -/
  | chunked
  /-- The body ends when the connection is closed. -/
  | close
deriving Repr, DecidableEq

/-- 6.1: `Transfer-Encoding = #transfer-coding`. The transfer codings that the `Transfer-Encoding`
field lines of `fields` list, in order. -/
def TransferCodings (fields : List Field) (codings : List Bytes) : Prop :=
  IsList transferCoding (combined (Fields.values fields (ascii "transfer-encoding"))) codings

/-- "the chunked transfer coding (Section 7.1) is the final encoding" (rule 4). -/
def FinalChunked (fields : List Field) : Prop :=
  ∃ (codings : List Bytes) (final : Bytes),
    TransferCodings fields codings ∧ codings.getLast? = some final ∧ text "chunked" final

/-- The rules for a request with the version `version` and the fields `fields`. Rules 1 and 2 are
about responses. -/
inductive RequestFraming (version : Version) (fields : List Field) : Framing → Prop
  /-- Rule 4: "If a Transfer-Encoding header field is present and the chunked transfer coding
  (Section 7.1) is the final encoding, the message body length is determined by reading and
  decoding the chunked data until the transfer coding indicates the data is complete." Rule 3: "If
  a message is received with both a Transfer-Encoding and a Content-Length header field, the
  Transfer-Encoding overrides the Content-Length."

  Without the chunked coding at the end there is no framing: "If a Transfer-Encoding header field
  is present in a request and the chunked transfer coding is not the final encoding, the message
  body length cannot be determined reliably; the server MUST respond with the 400 (Bad Request)
  status code and then close the connection." Nor is there one in HTTP/1.0 (6.1): "A server or
  client that receives an HTTP/1.0 message containing a Transfer-Encoding header field MUST treat
  the message as if the framing is faulty, even if a Content-Length is present". -/
  | chunked :
      Fields.values fields (ascii "transfer-encoding") ≠ [] → version ≠ .http10 →
      FinalChunked fields →
      RequestFraming version fields .chunked
  /-- Rule 6: "If a valid Content-Length header field is present without Transfer-Encoding, its
  decimal value defines the expected message body length in octets." Valid is
  `Content-Length = 1*DIGIT` (RFC 9110, 8.6), in one field line.

  Otherwise there is no framing. Rule 5: "If a message is received without Transfer-Encoding and
  with an invalid Content-Length header field, then the message framing is invalid and the
  recipient MUST treat it as an unrecoverable error". The same rule lets a recipient accept a list
  of equal values, such as `Content-Length: 5, 5`; this relation does not. -/
  | length {value : Bytes} :
      Fields.values fields (ascii "transfer-encoding") = [] →
      Fields.values fields (ascii "content-length") = [value] → contentLength value →
      RequestFraming version fields (.length (decimal value))
  /-- Rule 7: "If this is a request message and none of the above are true, then the message body
  length is zero (no message body is present)." -/
  | none :
      Fields.values fields (ascii "transfer-encoding") = [] →
      Fields.values fields (ascii "content-length") = [] →
      RequestFraming version fields .none

/-- Rule 1: "Any response to a HEAD request and any response with a 1xx (Informational), 204 (No
Content), or 304 (Not Modified) status code is always terminated by the first empty line after the
header fields, regardless of the header fields present in the message, and thus cannot contain a
message body or trailer section." -/
def NoBody (method : Bytes) (status : Nat) : Prop :=
  method = ascii "HEAD" ∨ (100 ≤ status ∧ status ≤ 199) ∨ status = 204 ∨ status = 304

/-- Rule 2: "Any 2xx (Successful) response to a CONNECT request implies that the connection will
become a tunnel immediately after the empty line that concludes the header fields." -/
def Tunnel (method : Bytes) (status : Nat) : Prop :=
  method = ascii "CONNECT" ∧ 200 ≤ status ∧ status ≤ 299

/-- The rules for a response with the version `version`, the status code `status` and the fields
`fields`, to a request with the method `method`. Rule 7 is about requests. -/
inductive ResponseFraming (method : Bytes) (version : Version) (status : Nat)
    (fields : List Field) : Framing → Prop
  /-- Rule 1. -/
  | noBody :
      NoBody method status →
      ResponseFraming method version status fields .none
  /-- Rule 2. -/
  | tunnel :
      ¬ NoBody method status → Tunnel method status →
      ResponseFraming method version status fields .none
  /-- Rule 4: "If a Transfer-Encoding header field is present and the chunked transfer coding
  (Section 7.1) is the final encoding, the message body length is determined by reading and
  decoding the chunked data until the transfer coding indicates the data is complete." Rule 3 and
  the sentence of 6.1 on HTTP/1.0 are quoted at `RequestFraming.chunked`. -/
  | chunked :
      ¬ NoBody method status → ¬ Tunnel method status →
      Fields.values fields (ascii "transfer-encoding") ≠ [] → version ≠ .http10 →
      FinalChunked fields →
      ResponseFraming method version status fields .chunked
  /-- Rule 4: "If a Transfer-Encoding header field is present in a response and the chunked
  transfer coding is not the final encoding, the message body length is determined by reading the
  connection until it is closed by the server." -/
  | coded :
      ¬ NoBody method status → ¬ Tunnel method status →
      Fields.values fields (ascii "transfer-encoding") ≠ [] → version ≠ .http10 →
      ¬ FinalChunked fields →
      ResponseFraming method version status fields .close
  /-- Rule 6, and rule 5: both are quoted at `RequestFraming.length`. -/
  | length {value : Bytes} :
      ¬ NoBody method status → ¬ Tunnel method status →
      Fields.values fields (ascii "transfer-encoding") = [] →
      Fields.values fields (ascii "content-length") = [value] → contentLength value →
      ResponseFraming method version status fields (.length (decimal value))
  /-- Rule 8: "Otherwise, this is a response message without a declared message body length, so
  the message body length is determined by the number of octets received prior to the server
  closing the connection." -/
  | close :
      ¬ NoBody method status → ¬ Tunnel method status →
      Fields.values fields (ascii "transfer-encoding") = [] →
      Fields.values fields (ascii "content-length") = [] →
      ResponseFraming method version status fields .close

/-- 6: `message-body = *OCTET`, as far as the framing says. `IsBody framing bytes body` says that
`bytes` are a whole body with this framing, and that `body` is its tree. -/
inductive IsBody : Framing → Bytes → Body → Prop
  | none : IsBody .none [] (.plain [])
  | length {data : Bytes} : IsBody (.length data.length) data (.plain data)
  | chunked {bytes : Bytes} {body : Body} : IsChunkedBody bytes body → IsBody .chunked bytes body
  /-- Any bytes may be all that was sent before the connection was closed. -/
  | close {data : Bytes} : IsBody .close data (.plain data)

/-! ## 3.2. Request Target: the `Host` field -/

/-- "A server MUST respond with a 400 (Bad Request) status code to any HTTP/1.1 request message
that lacks a Host header field and to any request message that contains more than one Host header
field line or a Host header field with an invalid field value." Valid is
`Host = uri-host [ ":" port ]` (RFC 9110, 7.2). -/
structure HostValid (version : Version) (fields : List Field) : Prop where
  present : version = .http11 → Fields.values fields (ascii "host") ≠ []
  once : (Fields.values fields (ascii "host")).length ≤ 1
  valid : ∀ value ∈ Fields.values fields (ascii "host"), Rfc9110.host value

/-! ## 2.1. Message Format

```
HTTP-message = start-line CRLF
               *( field-line CRLF )
               CRLF
               [ message-body ]
start-line   = request-line / status-line
```

"Syntactically, the two types of messages differ only in the start-line, which is either a
request-line (for requests) or a status-line (for responses), and in the algorithm for determining
the length of the message body (Section 6)." So there is one relation for each type. -/

/-- The tree of a request. What a handler gets is another type, `Wandler.Request`
(`Rfc9112.Request.toRequest` in `Wandler/Http/Supported.lean`). -/
structure Request where
  line : RequestLine
  fields : List Field
  body : Body
deriving Repr, DecidableEq

/-- The bytes `message` are a request, and `tree` is its tree. -/
inductive IsRequest : Bytes → Request → Prop
  | mk {startLine fieldLines bodyBytes : Bytes} {line : RequestLine} {fields : List Field}
      {framing : Framing} {body : Body} :
      IsRequestLine startLine line → IsFieldSection fieldLines fields →
      HostValid line.version fields →
      RequestFraming line.version fields framing → IsBody framing bodyBytes body →
      IsRequest (startLine ++ crlf ++ fieldLines ++ crlf ++ bodyBytes) ⟨line, fields, body⟩

/-- The tree of a response. What a handler gives is another type, `Wandler.Response`
(`Rfc9112.Response.toResponse` in `Wandler/Http/Supported.lean`). -/
structure Response where
  line : StatusLine
  fields : List Field
  body : Body
deriving Repr, DecidableEq

/-- The bytes `message` are a response to a request with the method `method`, and `tree` is its
tree. The method matters for the length of the body only (6.3, rules 1 and 2). -/
inductive IsResponse (method : Bytes) : Bytes → Response → Prop
  | mk {startLine fieldLines bodyBytes : Bytes} {line : StatusLine} {fields : List Field}
      {framing : Framing} {body : Body} :
      IsStatusLine startLine line → IsFieldSection fieldLines fields →
      ResponseFraming method line.version (decimal line.status) fields framing →
      IsBody framing bodyBytes body →
      IsResponse method (startLine ++ crlf ++ fieldLines ++ crlf ++ bodyBytes)
        ⟨line, fields, body⟩

end Wandler.Rfc9112
