/-
The request parser's checks of a request target and of `Host`, as functions.

These are not the definition of a URI: that is `Wandler/Http/Rfc3986.lean`, which follows the RFC
rule by rule. These functions decide those rules in the way the Go code does, by cutting a string at
its delimiters. `Wandler/Http/UriAgree.lean` proves that they decide them.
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

/-! ## Addresses in brackets -/

/-- `dec-octet`: a number up to 255, without leading zeros. -/
def isDecOctet : Bytes → Bool
  | [a] => a.isDigit
  | [a, b] => a.isDigit && b.isDigit && a ≠ 48
  | [a, b, c] => a.isDigit && b.isDigit && c.isDigit &&
      (a = 49 || a = 50 && (b.toNat < 53 || b = 53 && c.toNat ≤ 53))
  | _ => false

/-- `dots` times `dec-octet "."`, then `dec-octet`. -/
def isDotted : (dots : Nat) → Bytes → Bool
  | 0, bs => isDecOctet bs
  | dots + 1, bs =>
    match cutByte 46 bs with
    | none => false
    | some (octet, rest) => isDecOctet octet && isDotted dots rest

/-- `IPv4address`. -/
def isIPv4 (bs : Bytes) : Bool := isDotted 3 bs

/-- `h16`: 16 bits of an IPv6 address. -/
def isH16 (bs : Bytes) : Bool := bs ≠ [] && bs.length ≤ 4 && bs.all Byte.isHex

theorem cutByte_rest_lt {sep : Byte} {bs before after : Bytes}
    (h : cutByte sep bs = some (before, after)) : after.length < bs.length := by
  induction bs generalizing before with
  | nil => cases h
  | cons b bs ih =>
    rw [cutByte] at h
    split at h
    · cases h; simp
    · obtain ⟨⟨before', after'⟩, h', e⟩ := Option.map_eq_some_iff.1 h
      cases e
      have := ih h'
      simp only [List.length_cons]; omega

/-- How many times 16 bits a part of an IPv6 address has: one or more `h16` with colons between
them. If `dotted`, the last may be an `IPv4address`, which has 32 bits. -/
def countH16 (dotted : Bool) (bs : Bytes) : Option Nat :=
  match h : cutByte 58 bs with
  | none =>
    if isH16 bs then some 1
    else if dotted && isIPv4 bs then some 2
    else none
  | some (first, rest) =>
    if isH16 first then (countH16 dotted rest).map (· + 1) else none
termination_by bs.length
decreasing_by exact cutByte_rest_lt h

/-- The same for a part that may be empty. -/
def countPart (dotted : Bool) (bs : Bytes) : Option Nat :=
  if bs = [] then some 0 else countH16 dotted bs

/-- What is before and after the first `::`. -/
def cutColons : Bytes → Option (Bytes × Bytes)
  | [] => none
  | b :: bs =>
    if b = 58 ∧ bs.head? = some 58 then some ([], bs.tail)
    else (cutColons bs).map fun (before, after) => (b :: before, after)

/-- `IPv6address`: 128 bits, of which one `::` may stand for 16 or more that are zero. -/
def isIPv6 (bs : Bytes) : Bool :=
  match cutColons bs with
  | none => countH16 true bs = some 8
  | some (left, right) =>
    match countPart false left, countPart true right with
    | some a, some b => a + b ≤ 7
    | _, _ => false

/-- `IPvFuture`. -/
def isIPvFuture : Bytes → Bool
  | [] => false
  | v :: bs => v.toLower = 118 &&
    match cutByte 46 bs with
    | none => false
    | some (version, address) =>
      version ≠ [] && version.all Byte.isHex && address ≠ [] && !address.contains 37 &&
        isEncoded (ascii ":") address

/-! ## Hosts and URIs -/

/-- `host [ ":" port ]`. -/
def isHostPort (bs : Bytes) : Bool :=
  if bs.head? = some 91 then
    match cutByte 93 bs.tail with
    | none => false
    | some (address, rest) =>
      (isIPv6 address || isIPvFuture address) &&
        (rest = [] || rest.head? = some 58 && rest.tail.all Byte.isDigit)
  else
    match cutByte 58 bs with
    | none => isEncoded [] bs
    | some (host, port) => isEncoded [] host && port.all Byte.isDigit

/-- `authority`. -/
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

/-! ## The parts of a URL -/

/-- What follows `pre` in `bs`, if `bs` starts with `pre` in upper or lower case. -/
def dropPrefixLower (pre bs : Bytes) : Option Bytes :=
  if Bytes.toLower (bs.take pre.length) = pre then some (bs.drop pre.length) else none

/-- A byte of the authority of a URL: the first slash or question mark ends it. -/
def Byte.inAuthority (b : Byte) : Bool := b ≠ 47 && b ≠ 63

/-- `IsHttpScheme`, as a function. -/
def isHttpScheme (scheme : Bytes) : Bool :=
  Bytes.toLower scheme = ascii "http" || Bytes.toLower scheme = ascii "https"

/-- `IsHttpAuthority`, as a function. An authority with an empty host is empty or starts with a colon. -/
def hasHost (authority : Bytes) : Bool :=
  authority ≠ [] && authority.head? ≠ some 58 && isHostPort authority

/-- The authority of an `http` or `https` URL, and what follows it. -/
def cutUrl (url : Bytes) : Option (Bytes × Bytes) :=
  ((dropPrefixLower (ascii "http://") url).or (dropPrefixLower (ascii "https://") url)).map
    fun rest => (rest.takeWhile Byte.inAuthority, rest.dropWhile Byte.inAuthority)

end Wandler
