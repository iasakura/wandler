/-
HTTP/2 messages: which fields and content are a request or a response (RFC 9113, section 8).

In HTTP/2 a message is a list of fields and the octets of its DATA frames. What HTTP/1.1 has in its
first line is in fields whose names begin with a colon. `IsRequest fields content request` and
`IsResponse fields content response` say which messages are well-formed, and which `Request` or
`Response` they are: the same types as for HTTP/1.1, so a handler does not see the version. A
message that is neither is malformed (8.1.1).

This file is meant to be read next to the RFC. Each definition begins with the number of its
section.
-/
module

public import Wandler.Http.Message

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

/-- 8.3, 8.3.1: the header section of a request: its control data, and the fields that follow.

* 8.3: "All pseudo-header fields MUST appear in a field block before all regular field lines."
* 8.3.1: "All HTTP/2 requests MUST include exactly one valid value for the ":method", ":scheme",
  and ":path" pseudo-header fields, unless they are CONNECT requests". ":authority" may be there.
* 8.3: "The same pseudo-header field name MUST NOT appear more than once in a field block", and a
  request with "undefined or invalid pseudo-header fields" is malformed.
* 8.3.1: ":path" "MUST NOT be empty for "http" or "https" URIs".

So the pseudo-header fields are these three or four, in any order. A CONNECT request has no
":scheme" and no ":path" (8.5), so it is not one of these: Wandler refuses CONNECT. -/
def IsRequestSection (fields : List Field) (method path : Bytes) (authority : Option Bytes)
    (regular : List Field) : Prop :=
  ∃ (pseudo : List Field) (scheme : Bytes),
    fields = pseudo ++ regular ∧
    (∀ field ∈ regular, isPseudo field = false) ∧
    pseudo.Perm
      ([⟨ascii ":method", method⟩, ⟨ascii ":scheme", scheme⟩, ⟨ascii ":path", path⟩] ++
        authority.toList.map (⟨ascii ":authority", ·⟩)) ∧
    (method ≠ [] ∧ method.all Byte.isToken) ∧ scheme ≠ [] ∧
    (path ≠ [] ∧ path.all Byte.isVisible)

/-- The fields that a handler sees. 8.3.1: "An intermediary that needs to generate a Host header
field (which might be necessary to construct an HTTP/1.1 request) MUST use the value from the
":authority" pseudo-header field as the value of the Host field". A handler reads `host` as it
does in HTTP/1.1, so it gets the same: one `host` field with the authority, in place of any that the
client sent. Cookies are joined (8.2.3). -/
def handlerFields (authority : Option Bytes) (regular : List Field) : List Field :=
  joinCookies <|
    match authority with
    | some authority => ⟨ascii "host", authority⟩ :: regular.filter (·.name ≠ ascii "host")
    | none => regular

/-- 8.1, 8.1.1: a request: a header section and the content of its DATA frames. A message that is
no request, for any `request`, is malformed. The scheme is not kept. -/
inductive IsRequest : (fields : List Field) → (content : Bytes) → Request → Prop
  | request {fields regular : List Field} {method path content : Bytes} {authority : Option Bytes} :
      IsRequestSection fields method path authority regular →
      (∀ field ∈ regular, ValidField field) →
      NoConnectionFields regular →
      ContentLengthIs regular content.length →
      IsRequest fields content ⟨method, path, handlerFields authority regular, content⟩

/-- 8.1: "Trailers MUST NOT include pseudo-header fields (Section 8.3). An endpoint that receives
pseudo-header fields in trailers MUST treat the request or response as malformed". A server may
drop the fields of a trailer section, and Wandler does. -/
def IsTrailerSection (fields : List Field) : Prop :=
  (∀ field ∈ fields, isPseudo field = false) ∧ ∀ field ∈ fields, ValidField field

instance (fields : List Field) : Decidable (IsTrailerSection fields) := by
  unfold IsTrailerSection; infer_instance

/-! ## Responses -/

/-- 8.3.2: "a single ":status" pseudo-header field is defined that carries the HTTP status code
field … This pseudo-header field MUST be included in all responses". It comes first (8.3), and
the code has three digits (RFC 9110, 15). -/
def IsResponseSection (fields : List Field) (status : Nat) (regular : List Field) : Prop :=
  ∃ code : Bytes,
    fields = ⟨ascii ":status", code⟩ :: regular ∧
    code.length = 3 ∧ Bytes.toNat? code = some status ∧
    ∀ field ∈ regular, isPseudo field = false

/-- 8.1, 8.1.1: a final response. `content-length` is the framework's to write, as in HTTP/1.1,
so it is not among the fields of the `Response`. The names of the fields are in lower case
(8.2: "Field names MUST be converted to lowercase when constructing an HTTP/2 message"). -/
inductive IsResponse : (fields : List Field) → (content : Bytes) → Response → Prop
  | response {fields regular : List Field} {status : Nat} {content : Bytes} :
      IsResponseSection fields status regular →
      200 ≤ status →
      (∀ field ∈ regular, ValidField field) →
      NoConnectionFields regular → (∀ field ∈ regular, field.name ≠ ascii "te") →
      ContentLengthIs regular content.length →
      IsResponse fields content ⟨status, regular.filter (!·.isFraming), content⟩

/-- The header section that Wandler writes for a response: the status, the length of the content,
and the fields of the handler with their names in lower case. -/
def responseSection (response : Response) : List Field :=
  ⟨ascii ":status", Bytes.ofNat response.status⟩ ::
    ⟨ascii "content-length", Bytes.ofNat response.body.length⟩ ::
    response.fields.map fun field => ⟨Bytes.toLower field.name, field.value⟩

end Wandler.H2
