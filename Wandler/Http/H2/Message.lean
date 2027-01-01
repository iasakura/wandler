/-
HTTP/2 messages: which fields and content are a request or a response (RFC 9113, section 8).

In HTTP/2 a message is a list of fields and the octets of its DATA frames. What HTTP/1.1 has in its
first line is in fields whose names begin with a colon. `IsRequest fields content request` and
`IsResponse method fields content response` say which messages are well-formed, and which
`Request` or `Response` they are: the same types as for HTTP/1.1, so a handler sees the version
only in `Request.proto`. A message that is neither is malformed (8.1.1). `Supported` lists the
requests that are well-formed and that Wandler refuses.

The method, the scheme, the authority and the path of a request have the grammar that they have in
HTTP/1.1, so the rules for them are those of `Wandler/Http/Rfc3986.lean`, `Rfc9110.lean` and
`Rfc9112.lean`.

This file is meant to be read next to the RFC. Each definition begins with the number of its
section.
-/
module

public import Wandler.Http.Hpack.Spec
public import Wandler.Http.Supported

@[expose] public section

namespace Wandler.H2

/-! ## Fields -/

/-- 8.3: "pseudo-header fields beginning with a ':' character (ASCII 0x3a)". -/
def isPseudo (field : Field) : Bool := field.name.head? = some 0x3a

/-- 8.2.1: "HTTP/2 implementations SHOULD validate field names and values according to their
definitions in Sections 5.1 and 5.5 of [HTTP]", and "only [need] an additional check that field
names do not include uppercase characters". This is `Field.WellFormed`, which HTTP/1.1 uses too,
and lower case. It implies the minimal validation that 8.2.1 asks for with MUST. -/
def ValidField (field : Field) : Prop := field.WellFormed ∧ Bytes.toLower field.name = field.name

instance (field : Field) : Decidable (ValidField field) := by unfold ValidField; infer_instance

/-- 8.2.2: "the Connection header field and those listed as having connection-specific semantics
in Section 7.6.1 of [HTTP] (that is, Proxy-Connection, Keep-Alive, Transfer-Encoding, and
Upgrade)". -/
def connectionSpecific : List Bytes :=
  [ascii "connection", ascii "proxy-connection", ascii "keep-alive", ascii "transfer-encoding",
    ascii "upgrade"]

/-- 8.2.2: "Any message containing connection-specific header fields MUST be treated as malformed
(Section 8.1.1). The only exception to this is the TE header field, which MAY be present in an
HTTP/2 request; when it is, it MUST NOT contain any value other than "trailers"." -/
def NoConnectionFields (fields : List Field) : Prop :=
  ∀ field ∈ fields, field.name ∉ connectionSpecific ∧
    (field.name = ascii "te" → field.value = ascii "trailers")

instance (fields : List Field) : Decidable (NoConnectionFields fields) := by
  unfold NoConnectionFields; infer_instance

/-- 8.1.1: "A request or response is also malformed if the value of a content-length header field
does not equal the sum of the DATA frame payload lengths that form the content". -/
def ContentLengthIs (fields : List Field) (length : Nat) : Prop :=
  ∀ value ∈ Fields.values fields (ascii "content-length"), Bytes.toNat? value = some length

instance (fields : List Field) (length : Nat) : Decidable (ContentLengthIs fields length) := by
  unfold ContentLengthIs; infer_instance

/-- 8.2.3: "If there are multiple Cookie header fields after decompression, these MUST be
concatenated into a single octet string using the two-octet delimiter of 0x3b, 0x20 (the ASCII
string "; ") before being passed into … a generic HTTP server application." The one field stands
where the first of them was. -/
def joinCookies (fields : List Field) : List Field :=
  let values := Fields.values fields (ascii "cookie")
  if values.length ≤ 1 then fields
  else
    let before := fields.takeWhile (·.name ≠ ascii "cookie")
    before ++ ⟨ascii "cookie", (values.intersperse (ascii "; ")).flatten⟩ ::
      (fields.drop before.length).filter (·.name ≠ ascii "cookie")

/-! ## Requests -/

/-- 8.3.1: ":path" "includes the path and query parts of the target URI (the absolute-path
production and, optionally, a '?' character followed by the query production; see Section 4.1 of
[HTTP]). A request in asterisk form (for OPTIONS) includes the value '*' for the ":path"
pseudo-header field." These are two of the forms of a request target in HTTP/1.1: the origin-form
and the asterisk-form (RFC 9112, 3.2.1 and 3.2.4). -/
inductive IsPath (method : Bytes) : Bytes → Prop
  | origin {octets path : Bytes} {query : Option Bytes} :
      Rfc9112.IsTarget method octets (.origin path query) → IsPath method octets
  | asterisk {octets : Bytes} :
      Rfc9112.IsTarget method octets .asterisk → IsPath method octets

/-- 8.3.1: ":authority" "conveys the authority portion (Section 3.2 of [RFC3986]) of the target
URI", and "MUST NOT include the deprecated userinfo subcomponent for "http" or "https" schemed
URIs". An authority without userinfo is `uri-host [ ":" port ]`, which is what the value of `Host`
is (RFC 9110, 7.2). The name of a scheme does not depend on the case of its letters (RFC 3986,
3.1). -/
def IsAuthority (scheme authority : Bytes) : Prop :=
  if Bytes.toLower scheme = ascii "http" ∨ Bytes.toLower scheme = ascii "https" then
    Rfc9110.host authority
  else Rfc3986.authority authority

/-- 8.3, 8.3.1: the header section of a request: its control data, and the fields that follow.

* 8.3: "All pseudo-header fields MUST appear in a field block before all regular field lines."
* 8.3.1: "All HTTP/2 requests MUST include exactly one valid value for the ":method", ":scheme",
  and ":path" pseudo-header fields, unless they are CONNECT requests". ":authority" may be there.
* 8.3: "The same pseudo-header field name MUST NOT appear more than once in a field block", and a
  request with "undefined or invalid pseudo-header fields" is malformed.

So the pseudo-header fields are these three or four, in any order. A value is valid if it is what
its name says: a method (RFC 9112, 3.1), a scheme (RFC 3986, 3.1), a path and an authority, as
above. None of these has a character that 8.2.1 forbids in a field value. A CONNECT request has no
":scheme" and no ":path" (8.5), so it is not one of these: Wandler refuses CONNECT. -/
def IsRequestSection (fields : List Field) (method path : Bytes) (authority : Option Bytes)
    (regular : List Field) : Prop :=
  ∃ (pseudo : List Field) (scheme : Bytes),
    fields = pseudo ++ regular ∧
    (∀ field ∈ regular, isPseudo field = false) ∧
    pseudo.Perm
      ([⟨ascii ":method", method⟩, ⟨ascii ":scheme", scheme⟩, ⟨ascii ":path", path⟩] ++
        authority.toList.map (⟨ascii ":authority", ·⟩)) ∧
    Rfc9112.method method ∧ Rfc3986.scheme scheme ∧ IsPath method path ∧
    ∀ value ∈ authority, IsAuthority scheme value

/-- 8.3.1: "A server SHOULD treat a request as malformed if it contains a Host header field that
identifies an entity that differs from the entity in the ":authority" pseudo-header field. The
values of fields need to be normalized to compare them (see Section 6.2 of [RFC3986]). An origin
server can apply any normalization method". Wandler compares the two without the case of their
letters, which is the normalization of a host (RFC 3986, 6.2.2.1). -/
def HostAgrees (authority : Option Bytes) (regular : List Field) : Prop :=
  ∀ expected ∈ authority, ∀ value ∈ Fields.values regular (ascii "host"),
    Bytes.toLower value = Bytes.toLower expected

instance (authority : Option Bytes) (regular : List Field) :
    Decidable (HostAgrees authority regular) := by
  unfold HostAgrees; infer_instance

/-- The fields that a handler sees. 8.3.1: "The recipient of an HTTP/2 request MUST NOT use the
Host header field to determine the target URI if ":authority" is present", and "An intermediary
that needs to generate a Host header field (which might be necessary to construct an HTTP/1.1
request) MUST use the value from the ":authority" pseudo-header field as the value of the Host
field". A handler reads `host` as it does in HTTP/1.1, so it gets the same: one `host` field with
the authority, in place of those that the client sent. Cookies are joined (8.2.3). -/
def handlerFields (authority : Option Bytes) (regular : List Field) : List Field :=
  joinCookies <|
    match authority with
    | some authority => ⟨ascii "host", authority⟩ :: regular.filter (·.name ≠ ascii "host")
    | none => regular

/-- 8.1, 8.1.1: a request: a header section and the content of its DATA frames. A message that is
no request, for any `request`, is malformed. The scheme is not kept. RFC 9110, 2.5: "When a major
version of HTTP does not define any minor versions, the minor version "0" is implied". -/
inductive IsRequest : (fields : List Field) → (content : Bytes) → Request → Prop
  | request {fields regular : List Field} {method path content : Bytes} {authority : Option Bytes} :
      IsRequestSection fields method path authority regular →
      (∀ field ∈ regular, ValidField field) →
      NoConnectionFields regular →
      HostAgrees authority regular →
      ContentLengthIs regular content.length →
      IsRequest fields content
        ⟨method, path, handlerFields authority regular, content, ascii "HTTP/2.0"⟩

/-- A server with the limits `limits` serves the request `request`, which was sent with the header
section `fields`. Every other request is refused: it does not reach a handler. Each condition is one
kind of request that is well-formed and refused, and to support that kind is to remove the
condition. `Wandler/Http/Supported.lean` has the list for HTTP/1.1. -/
structure Supported (limits : Limits) (fields : List Field) (request : Request) : Prop where
  /-- The header section, with the pseudo-header fields, has at most the size `limits.head`.
  `Hpack.listSize` measures it as 6.5.2 does for SETTINGS_MAX_HEADER_LIST_SIZE: "The value is based
  on the uncompressed size of field lines, including the length of the name and value in units of
  octets plus an overhead of 32 octets for each field line." In HTTP/1.1 the limit is on the bytes
  of the head, which HTTP/2 does not have. A trailer section has the same limit, by itself
  (`withTrailer` in `Wandler/Http/H2/Connection.lean`). -/
  head : Hpack.listSize fields ≤ limits.head
  /-- The scheme is `http` or `https`, as in HTTP/1.1 (`IsHttpUri`).
  8.3.1: "":scheme" is not restricted to "http" and "https" schemed URIs. A proxy or gateway can
  translate requests for non-HTTP schemes, enabling the use of HTTP to interact with non-HTTP
  services." Wandler is no such gateway, and a handler does not see the scheme. -/
  scheme : ∀ scheme, ⟨ascii ":scheme", scheme⟩ ∈ fields → IsHttpScheme scheme
  /-- Exactly one `host`, whose value is `uri-host [ ":" port ]` (RFC 9110, 7.2) with a host that is
  not empty. It is the ":authority" of the request, or else the `Host` that the client sent. HTTP/2
  allows a request without either, with several `Host` fields, or with one that is no host. HTTP/1.1
  does not (RFC 9112, 3.2), and a handler relies on it.

  An empty host is refused here, and in HTTP/1.1 if the target is a URI, because the request names an
  `http` or `https` URI without a host, which "MUST" be rejected (RFC 9110, 4.2.1). In HTTP/1.1 a
  target that is a path comes without a scheme, and a client has to send an empty `Host` "if the
  authority component is missing or undefined for the target URI" (RFC 9112, 3.2). What to do then is
  the server's choice (RFC 9112, 3.3), and Wandler gives the empty `host` to the handler. In HTTP/2
  such a client sends no ":authority" (8.3.1). -/
  host : ∃ value, Fields.values request.fields (ascii "host") = [value] ∧ IsHttpAuthority value
  /-- At most one `content-length`. HTTP/2 allows several that each are the length of the content
  (`ContentLengthIs`). Wandler refuses them in HTTP/1.1 (`Rfc9112.RequestFraming`), and a handler
  relies on it. RFC 9110, 8.6, leaves the choice: "a recipient of a Content-Length header field value
  consisting of the same decimal value repeated as a comma-separated list (e.g, "Content-Length: 42,
  42") MAY either reject the message as invalid or replace that invalid field value with a single
  instance of the decimal value". Several field lines with one name have such a list as their value
  (RFC 9110, 5.2). -/
  length : (Fields.values request.fields (ascii "content-length")).length ≤ 1
  /-- The content has at most `limits.body` octets. -/
  body : request.body.length ≤ limits.body

/-- 8.1: "Trailers MUST NOT include pseudo-header fields (Section 8.3). An endpoint that receives
pseudo-header fields in trailers MUST treat the request or response as malformed". A server may
drop the fields of a trailer section, and Wandler does. -/
def IsTrailerSection (fields : List Field) : Prop :=
  (∀ field ∈ fields, isPseudo field = false) ∧ ∀ field ∈ fields, ValidField field

instance (fields : List Field) : Decidable (IsTrailerSection fields) := by
  unfold IsTrailerSection; infer_instance

/-- The client may wait for 100 Continue before it sends the content: the header section has the
field `expect: 100-continue`. RFC 9110, 10.1.1: "The Expect field value is case-insensitive." A
request of HTTP/1.1 has the same condition (`Request.expectsContinue`). -/
def ExpectsContinue (fields : List Field) : Prop :=
  ∃ value ∈ Fields.values fields (ascii "expect"), Bytes.toLower value = ascii "100-continue"

instance (fields : List Field) : Decidable (ExpectsContinue fields) := by
  unfold ExpectsContinue; infer_instance

/-! ## Responses -/

/-- 8.3.2: the header section of 100 Continue, the interim response that asks a client for the
content of its request (RFC 9110, 15.2.1). ":status" "MUST be included in all responses, including
interim responses". There is no other field, as in `continueResponse` of HTTP/1.1. -/
def continueSection : List Field := [⟨ascii ":status", ascii "100"⟩]

/-- 8.3.2: "a single ":status" pseudo-header field is defined that carries the HTTP status code
field … This pseudo-header field MUST be included in all responses". It comes first (8.3), and
the code has three digits (RFC 9110, 15). -/
def IsResponseSection (fields : List Field) (status : Nat) (regular : List Field) : Prop :=
  ∃ code : Bytes,
    fields = ⟨ascii ":status", code⟩ :: regular ∧
    code.length = 3 ∧ Bytes.toNat? code = some status ∧
    ∀ field ∈ regular, isPseudo field = false

/-- RFC 9110, 6.4.1: "All 1xx (Informational), 204 (No Content), and 304 (Not Modified) responses
do not include content." A 1xx response is not final, and no `Response`: the only one that Wandler
sends is `continueSection`. For a response `v`, this is `v.noBody`, which HTTP/1.1 uses. -/
def noContent (status : Nat) : Bool := status = 204 || status = 304

/-- A response that is defined to have no content: one with such a status, and a response to a
request with the method HEAD. RFC 9110, 9.3.2: "The HEAD method is identical to GET except that
the server MUST NOT send content in the response." -/
def WithoutContent (method : Bytes) (status : Nat) : Prop :=
  method = ascii "HEAD" ∨ noContent status = true

instance (method : Bytes) (status : Nat) : Decidable (WithoutContent method status) := by
  unfold WithoutContent; infer_instance

/-- 8.1, 8.1.1: a final response to a request with the method `method`. `content-length` and
`date` are the framework's to write, as in HTTP/1.1, so they are not among the fields of the
`Response`. The names of the fields are in lower case (8.2: "Field names MUST be converted to
lowercase when constructing an HTTP/2 message").

* 8.1.1: "A request or response is also malformed if the value of a content-length header field
  does not equal the sum of the DATA frame payload lengths that form the content, unless the
  message is defined as having no content. For example, 204 or 304 responses contain no content,
  as does the response to a HEAD request." Such a response has no content in DATA frames, and it
  "MAY have a non-zero content-length header field". So the response to HEAD is the response to
  GET without its content: what a client gets of it (`Response.onWire`, as for HTTP/1.1).
* RFC 9110, 8.6: "A server MUST NOT send a Content-Length header field in any response with a
  status code of 1xx (Informational) or 204 (No Content)." -/
inductive IsResponse (method : Bytes) :
    (fields : List Field) → (content : Bytes) → Response → Prop
  | response {fields regular : List Field} {status : Nat} {content : Bytes} :
      IsResponseSection fields status regular →
      200 ≤ status →
      (∀ field ∈ regular, ValidField field) →
      NoConnectionFields regular → (∀ field ∈ regular, field.name ≠ ascii "te") →
      (if WithoutContent method status then content = []
        else ContentLengthIs regular content.length) →
      (status = 204 → Fields.values regular (ascii "content-length") = []) →
      IsResponse method fields content ⟨status, regular.filter (!·.isReserved), content⟩

/-- The header section that Wandler writes for a response: the status, the length of the content,
and the fields that are sent for it (`Response.sentFields`: those of the handler, and the type of the
content if it has not said one), with their names in lower case. The length is that of the content of
the handler's response, also where the content is not sent: in a response to HEAD. A response with
the status 204 or 304 has no content, and no `content-length` (RFC 9110, 8.6). For 304 the RFC
allows one, the length of the response to GET, which a handler does not give.

If `sized` is false, the section does not say the length. That is how the server answers HEAD if the
handler gave no content: the response to GET may have some (`Response.hasLength`). -/
def responseSection (response : Response) (sized : Bool := true) : List Field :=
  ⟨ascii ":status", Bytes.ofNat response.status⟩ ::
    ((if sized && !response.noBody then
          [⟨ascii "content-length", Bytes.ofNat response.body.length⟩] else []) ++
      response.sentFields.map fun field => ⟨Bytes.toLower field.name, field.value⟩)

end Wandler.H2
