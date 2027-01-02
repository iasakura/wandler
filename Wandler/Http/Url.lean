/-
What a client encodes in a request: the path and the query of the target, and forms.

There is one reading of every target and of every form, or none. What has none is refused, and never
repaired: two programs that repair a request in different ways may disagree about which document it is
for. In short:

* A `%` without two hexadecimal digits after it is refused, everywhere.
* A path is cut at each `/` before its segments are decoded, so `%2F` is a slash inside a segment.
  Hence a path is a list of segments. There is no decoded path as one string, because it could not
  tell `/a%2Fb` from `/a/b`.
* `+` is a space in a query and in a form, and a plus sign in a path.
* A name may occur more than once in a query or in a form. All its values are kept, in their order.
* The result is any bytes: `%00`, control characters and bytes that are not UTF-8 are possible, and
  the segments `.` and `..` mean nothing.

`Wandler/Http/UrlTests.lean` has examples. `Wandler/Http/UrlFacts.lean` proves that whatever segments and
parameters a client encodes, these are read.
-/
module

public import Wandler.Http.Cut

@[expose] public section

namespace Wandler

namespace Byte

abbrev percent : Byte := 37
abbrev plus : Byte := 43
abbrev space : Byte := 32
abbrev slash : Byte := 47
abbrev questionMark : Byte := 63
abbrev numberSign : Byte := 35
abbrev ampersand : Byte := 38
abbrev equalsSign : Byte := 61
abbrev semicolon : Byte := 59

/-- The value of a hexadecimal digit, in upper or lower case. -/
def hexDigit? (b : Byte) : Option Nat := (ascii "0123456789abcdef").idxOf? (toLower b)

end Byte

/-! ## Percent-encoding (RFC 3986, section 2.1) -/

/-- What `encoded` stands for: `%XX` for the byte with the hexadecimal number `XX`, and any other byte
for itself. A `%` without two hexadecimal digits after it stands for nothing. -/
def percentDecode : (encoded : Bytes) → Option Bytes
  | [] => some []
  | b :: rest =>
    if b ≠ Byte.percent then (percentDecode rest).map (b :: ·)
    else match rest with
      | high :: low :: rest =>
        match Byte.hexDigit? high, Byte.hexDigit? low with
        | some high, some low =>
          (percentDecode rest).map (BitVec.ofNat 8 (16 * high + low) :: ·)
        | _, _ => none
      | _ => none

/-- The hexadecimal digit for `n`, in upper case, as RFC 3986 asks (section 2.1). -/
def Byte.hexDigit (n : Nat) : Byte := (ascii "0123456789ABCDEF").getD n 0

/-- `%XX`. -/
def Byte.escape (b : Byte) : Bytes :=
  [Byte.percent, hexDigit (b.toNat / 16), hexDigit (b.toNat % 16)]

/-- `bs` in a URL, as the Go function `PercentEncode` writes it. The unreserved bytes need no encoding
anywhere in a URL (RFC 3986, section 2.3). -/
def percentEncode (bs : Bytes) : Bytes :=
  bs.flatMap fun b => if b.isUnreserved then [b] else b.escape

/-- The path with these segments: a slash and then the segment, for each of them. `decodePath` gives them
back (`decodePath_encodePath` in `Wandler/Http/UrlFacts.lean`). -/
def encodePath (segments : List Bytes) : Bytes :=
  segments.flatMap fun segment => Byte.slash :: percentEncode segment

/-! ## The target of a request (RFC 9112, section 3.2) -/

/-- A target without the scheme, the host and the port, if it is a URL (RFC 9110, section 4.2). A
target that starts with a slash has none of these. A URL must have a host. -/
def withoutAuthority (target : Bytes) : Option Bytes :=
  if target.head? = some Byte.slash then some target
  else
    match (dropPrefixLower (ascii "http://") target).or (dropPrefixLower (ascii "https://") target) with
    | none => none
    | some rest =>
      let inAuthority (b : Byte) : Bool := b ≠ Byte.slash && b ≠ Byte.questionMark
      if rest.takeWhile inAuthority = [] then none else some (rest.dropWhile inAuthority)

/-- The path and the query of a target, both still encoded. The query is what follows the first `?`.
A target has no fragment, so one with a `#` is refused. An empty path is `/` (RFC 9110, section
4.2.3). -/
def splitTarget (target : Bytes) : Option (Bytes × Bytes) :=
  if Byte.numberSign ∈ target then none
  else
    (withoutAuthority target).map fun resource =>
      let (path, query) := (cutByte Byte.questionMark resource).getD (resource, [])
      (if path = [] then ascii "/" else path, query)

/-- The decoded segments of a path, which starts with a slash. It is cut before it is decoded, as RFC
3986, section 2.4 asks. -/
def decodePath (path : Bytes) : Option (List Bytes) :=
  (Bytes.splitAt Byte.slash (path.drop 1)).mapM percentDecode

/-- The decoded segments of the path of the request. `/docs/` has two, of which the last is empty. -/
def Request.pathSegments (r : Request) : Option (List Bytes) :=
  (splitTarget r.target).bind fun (path, _) => decodePath path

/-! ## Queries and forms (`application/x-www-form-urlencoded`)

The rules are those of the URL Standard of the WHATWG, section 5.1, with two exceptions: it leaves a `%`
without two hexadecimal digits as it is, and it replaces what is not UTF-8. -/

/-- A name with its value, in a query or in a form. -/
structure Param where
  name : Bytes
  value : Bytes
deriving Repr, DecidableEq

/-- What a name or a value stands for: `+` for a space, and the rest as in `percentDecode`. -/
def decodeFormText (encoded : Bytes) : Option Bytes :=
  percentDecode (encoded.map fun b => if b = Byte.plus then Byte.space else b)

/-- `name=value`. The value may have further `=`. Without any `=`, it is empty. -/
def decodeParam (pair : Bytes) : Option Param :=
  let (name, value) := (cutByte Byte.equalsSign pair).getD (pair, [])
  match decodeFormText name, decodeFormText value with
  | some name, some value => some ⟨name, value⟩
  | _, _ => none

/-- `name=value&name=value&...`. Nothing between two `&` is not a parameter. -/
def decodeForm (form : Bytes) : Option (List Param) :=
  ((Bytes.splitAt Byte.ampersand form).filter (· ≠ [])).mapM decodeParam

/-- The parameters in the target of the request. -/
def Request.query (r : Request) : Option (List Param) :=
  (splitTarget r.target).bind fun (_, query) => decodeForm query

/-- `Content-Type` says that the body is a form. Parameters, as in `...; charset=utf-8`, do not
matter. -/
def isFormType (contentType : Bytes) : Bool :=
  let mediaType := (Bytes.splitAt Byte.semicolon contentType).headD []
  Bytes.toLower (Bytes.trim mediaType) = ascii "application/x-www-form-urlencoded"

/-- The parameters in the body of the request, if it is a form. -/
def Request.form (r : Request) : Option (List Param) :=
  match Fields.values r.fields (ascii "content-type") with
  | [contentType] => if isFormType contentType then decodeForm r.body else none
  | _ => none

/-- The values of the parameters called `name`, in their order. -/
def Param.values (params : List Param) (name : Bytes) : List Bytes :=
  (params.filter (·.name = name)).map Param.value

/-! ## Header fields -/

/-- The values of the header fields called `name`, in upper or lower case, in their order. -/
def Request.header (r : Request) (name : Bytes) : List Bytes :=
  Fields.values r.fields (Bytes.toLower name)

end Wandler
