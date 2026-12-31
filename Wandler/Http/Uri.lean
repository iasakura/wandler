/-
The request parser's checks of a request target and of `Host`, as functions.

These are not the definition of a URI: that is `Wandler/Http/Rfc3986.lean`, which follows the RFC
rule by rule. These functions decide those rules in the way the Go code does, by cutting a string at
its delimiters. `Wandler/Http/UriAgree.lean` proves that they decide them.

None of them accepts a host in brackets (`IP-literal`): see `Supported.noBracket`.
-/
module

public import Wandler.Http.Bytes

@[expose] public section

namespace Wandler

/-- What is before and after the first `sep`. -/
def cutByte (sep : Byte) : Bytes → Option (Bytes × Bytes)
  | [] => none
  | b :: bs =>
    if b = sep then some ([], bs) else (cutByte sep bs).map fun (before, after) => (b :: before, after)

namespace Byte

/-- A hexadecimal digit, in either case. -/
def isHex (b : Byte) : Bool :=
  isDigit b || (65 ≤ b.toNat && b.toNat ≤ 70) || (97 ≤ b.toNat && b.toNat ≤ 102)

/-- RFC 3986 `unreserved`. -/
def isUnreserved (b : Byte) : Bool := isDigit b || isAlpha b || (ascii "-._~").contains b

/-- RFC 3986 `sub-delims`. -/
def isSubDelim (b : Byte) : Bool := (ascii "!$&'()*+,;=").contains b

/-- The bytes of a scheme after its first. -/
def isScheme (b : Byte) : Bool := isDigit b || isAlpha b || (ascii "+-.").contains b

end Byte

/-- `bs` is made of unreserved bytes, sub-delims, bytes of `extra`, and percent-encoded bytes (`%`
and two hexadecimal digits). -/
def isEncoded (extra : Bytes) : Bytes → Bool
  | [] => true
  | b :: bs =>
    if b = 37 then
      match bs with
      | high :: low :: rest => high.isHex && low.isHex && isEncoded extra rest
      | _ => false
    else (b.isUnreserved || b.isSubDelim || extra.contains b) && isEncoded extra bs

/-- `scheme`. -/
def isScheme : Bytes → Bool
  | [] => false
  | b :: bs => b.isAlpha && bs.all Byte.isScheme

/-- `reg-name [ ":" port ]`: a host that is not in brackets, with or without a port. -/
def isHostPort (bs : Bytes) : Bool :=
  match cutByte 58 bs with
  | none => isEncoded [] bs
  | some (host, port) => isEncoded [] host && port.all Byte.isDigit

/-- `authority`, with a host that is not in brackets. -/
def isAuthority (bs : Bytes) : Bool :=
  match cutByte 64 bs with
  | none => isHostPort bs
  | some (userinfo, rest) => isEncoded (ascii ":") userinfo && isHostPort rest

/-- `hier-part`. -/
def isHierPart : Bytes → Bool
  | 47 :: 47 :: rest =>
    match cutByte 47 rest with
    | none => isAuthority rest
    | some (authority, path) => isAuthority authority && isEncoded (ascii ":@/") path
  | bs => isEncoded (ascii ":@/") bs

/-- `absolute-URI`. -/
def isAbsoluteURI (bs : Bytes) : Bool :=
  match cutByte 58 bs with
  | none => false
  | some (scheme, rest) =>
    isScheme scheme &&
      match cutByte 63 rest with
      | none => isHierPart rest
      | some (hier, query) => isHierPart hier && isEncoded (ascii ":@/?") query

/-- `origin-form`. -/
def isOriginForm (bs : Bytes) : Bool :=
  bs.head? = some 47 &&
    match cutByte 63 bs with
    | none => isEncoded (ascii ":@/") bs
    | some (path, query) => isEncoded (ascii ":@/") path && isEncoded (ascii ":@/?") query

/-- The target of a request with the method `method`, which is not `CONNECT`. -/
def isTarget (method target : Bytes) : Bool :=
  (method = ascii "OPTIONS" && target = ascii "*") || isOriginForm target || isAbsoluteURI target

end Wandler
