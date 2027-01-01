/-
RFC 3986, "Uniform Resource Identifier (URI): Generic Syntax": the rules that HTTP uses for the
target of a request and for `Host`.

Each definition is one rule of the RFC, under the number of its section, with the rule as the RFC
prints it (also collected in its Appendix A). The notation is that of `Wandler/Http/Abnf.lean`.
This file has no theorems.
-/
module

public import Wandler.Http.Abnf

@[expose] public section

namespace Wandler.Rfc3986

open Rule Rfc5234

/-! ## 2. Characters -/

/-- 2.1: `pct-encoded = "%" HEXDIG HEXDIG` -/
def pctEncoded : Rule := "%" ++ HEXDIG ++ HEXDIG

/-- 2.2: `sub-delims = "!" / "$" / "&" / "'" / "(" / ")" / "*" / "+" / "," / ";" / "="` -/
def subDelims : Rule :=
  "!" ||| "$" ||| "&" ||| "'" ||| "(" ||| ")" ||| "*" ||| "+" ||| "," ||| ";" ||| "="

/-- 2.3: `unreserved = ALPHA / DIGIT / "-" / "." / "_" / "~"` -/
def unreserved : Rule := ALPHA ||| DIGIT ||| "-" ||| "." ||| "_" ||| "~"

/-! ## 3. Syntax Components -/

/-- 3.1: `scheme = ALPHA *( ALPHA / DIGIT / "+" / "-" / "." )` -/
def scheme : Rule := ALPHA ++ many (ALPHA ||| DIGIT ||| "+" ||| "-" ||| ".")

/-- 3.2.1: `userinfo = *( unreserved / pct-encoded / sub-delims / ":" )` -/
def userinfo : Rule := many (unreserved ||| pctEncoded ||| subDelims ||| ":")

/-- 3.2.2:
```
dec-octet = DIGIT                 ; 0-9
          / %x31-39 DIGIT         ; 10-99
          / "1" 2DIGIT            ; 100-199
          / "2" %x30-34 DIGIT     ; 200-249
          / "25" %x30-35          ; 250-255
``` -/
def decOctet : Rule :=
  DIGIT
  ||| range 0x31 0x39 ++ DIGIT
  ||| "1" ++ times 2 DIGIT
  ||| "2" ++ range 0x30 0x34 ++ DIGIT
  ||| "25" ++ range 0x30 0x35

/-- 3.2.2: `IPv4address = dec-octet "." dec-octet "." dec-octet "." dec-octet` -/
def ipv4address : Rule := decOctet ++ "." ++ decOctet ++ "." ++ decOctet ++ "." ++ decOctet

/-- 3.2.2: `h16 = 1*4HEXDIG` -/
def h16 : Rule := between 1 4 HEXDIG

/-- 3.2.2: `ls32 = ( h16 ":" h16 ) / IPv4address` -/
def ls32 : Rule := h16 ++ ":" ++ h16 ||| ipv4address

/-- 3.2.2:
```
IPv6address =                            6( h16 ":" ) ls32
            /                       "::" 5( h16 ":" ) ls32
            / [               h16 ] "::" 4( h16 ":" ) ls32
            / [ *1( h16 ":" ) h16 ] "::" 3( h16 ":" ) ls32
            / [ *2( h16 ":" ) h16 ] "::" 2( h16 ":" ) ls32
            / [ *3( h16 ":" ) h16 ] "::"    h16 ":"   ls32
            / [ *4( h16 ":" ) h16 ] "::"              ls32
            / [ *5( h16 ":" ) h16 ] "::"              h16
            / [ *6( h16 ":" ) h16 ] "::"
``` -/
def ipv6address : Rule :=
  times 6 (h16 ++ ":") ++ ls32
  ||| "::" ++ times 5 (h16 ++ ":") ++ ls32
  ||| opt h16 ++ "::" ++ times 4 (h16 ++ ":") ++ ls32
  ||| opt (upTo 1 (h16 ++ ":") ++ h16) ++ "::" ++ times 3 (h16 ++ ":") ++ ls32
  ||| opt (upTo 2 (h16 ++ ":") ++ h16) ++ "::" ++ times 2 (h16 ++ ":") ++ ls32
  ||| opt (upTo 3 (h16 ++ ":") ++ h16) ++ "::" ++ h16 ++ ":" ++ ls32
  ||| opt (upTo 4 (h16 ++ ":") ++ h16) ++ "::" ++ ls32
  ||| opt (upTo 5 (h16 ++ ":") ++ h16) ++ "::" ++ h16
  ||| opt (upTo 6 (h16 ++ ":") ++ h16) ++ "::"

/-- 3.2.2: `IPvFuture = "v" 1*HEXDIG "." 1*( unreserved / sub-delims / ":" )` -/
def ipvFuture : Rule := "v" ++ many1 HEXDIG ++ "." ++ many1 (unreserved ||| subDelims ||| ":")

/-- 3.2.2: `IP-literal = "[" ( IPv6address / IPvFuture ) "]"` -/
def ipLiteral : Rule := "[" ++ (ipv6address ||| ipvFuture) ++ "]"

/-- 3.2.2: `reg-name = *( unreserved / pct-encoded / sub-delims )` -/
def regName : Rule := many (unreserved ||| pctEncoded ||| subDelims)

/-- 3.2.2: `host = IP-literal / IPv4address / reg-name` -/
def host : Rule := ipLiteral ||| ipv4address ||| regName

/-- 3.2.3: `port = *DIGIT` -/
def port : Rule := many DIGIT

/-- 3.2: `authority = [ userinfo "@" ] host [ ":" port ]` -/
def authority : Rule := opt (userinfo ++ "@") ++ host ++ opt (":" ++ port)

/-- 3.3: `pchar = unreserved / pct-encoded / sub-delims / ":" / "@"` -/
def pchar : Rule := unreserved ||| pctEncoded ||| subDelims ||| ":" ||| "@"

/-- 3.3: `segment = *pchar` -/
def segment : Rule := many pchar

/-- 3.3: `segment-nz = 1*pchar` -/
def segmentNz : Rule := many1 pchar

/-- 3.3: `path-abempty = *( "/" segment )` -/
def pathAbempty : Rule := many ("/" ++ segment)

/-- 3.3: `path-absolute = "/" [ segment-nz *( "/" segment ) ]` -/
def pathAbsolute : Rule := "/" ++ opt (segmentNz ++ many ("/" ++ segment))

/-- 3.3: `path-rootless = segment-nz *( "/" segment )` -/
def pathRootless : Rule := segmentNz ++ many ("/" ++ segment)

/-- 3.3: `path-empty = 0<pchar>` -/
def pathEmpty : Rule := times 0 pchar

/-- 3:
```
hier-part = "//" authority path-abempty
          / path-absolute
          / path-rootless
          / path-empty
``` -/
def hierPart : Rule :=
  "//" ++ authority ++ pathAbempty
  ||| pathAbsolute
  ||| pathRootless
  ||| pathEmpty

/-- 3.4: `query = *( pchar / "/" / "?" )` -/
def query : Rule := many (pchar ||| "/" ||| "?")

/-! ## 4. Usage -/

/-- 4.3: `absolute-URI = scheme ":" hier-part [ "?" query ]` -/
def absoluteURI : Rule := scheme ++ ":" ++ hierPart ++ opt ("?" ++ query)

/-! ### The components of a URI

3: "The generic URI syntax consists of a hierarchical sequence of components referred to as the
scheme, authority, path, query, and fragment." An `absolute-URI` has no fragment. These relations are
the two rules above, `hier-part` and `absolute-URI`, and say which part is which component. -/

/-- `hier-part`, with its authority, if it has one, and its path. -/
inductive IsHierPart : Bytes → (authority : Option Bytes) → (path : Bytes) → Prop
  /-- `"//" authority path-abempty` -/
  | authority {name path : Bytes} :
      authority name → pathAbempty path →
      IsHierPart (ascii "//" ++ name ++ path) (some name) path
  /-- `path-absolute / path-rootless / path-empty` -/
  | path {path : Bytes} :
      (pathAbsolute ||| pathRootless ||| pathEmpty) path →
      IsHierPart path none path

/-- `absolute-URI = scheme ":" hier-part [ "?" query ]`, with its components. -/
inductive IsAbsoluteURI :
    Bytes → (scheme : Bytes) → (authority : Option Bytes) → (path : Bytes) →
      (query : Option Bytes) → Prop
  /-- Without a query. -/
  | noQuery {name hier path : Bytes} {authority : Option Bytes} :
      scheme name → IsHierPart hier authority path →
      IsAbsoluteURI (name ++ ascii ":" ++ hier) name authority path none
  /-- With a query. -/
  | query {name hier path text : Bytes} {authority : Option Bytes} :
      scheme name → IsHierPart hier authority path → query text →
      IsAbsoluteURI (name ++ ascii ":" ++ hier ++ ascii "?" ++ text) name authority path (some text)

end Wandler.Rfc3986
