/-
Bytes and the few byte-string functions HTTP needs.

This directory (`Wandler/Http`) is plain Lean: it imports neither Iris nor Perennial, so
the meaning of a history of bytes can be read, run and tested on its own. `Byte` unfolds to
`BitVec 8`, which is also Perennial's `w8`, so a `Bytes` is the value of a Go `string`.
-/
module

@[expose] public section

namespace Wandler

abbrev Byte := BitVec 8
abbrev Bytes := List Byte

/-- The bytes of an ASCII string. -/
def ascii (s : String) : Bytes := s.toList.map fun c => BitVec.ofNat 8 c.toNat

namespace Byte

def isDigit (b : Byte) : Bool := 48 ≤ b.toNat && b.toNat ≤ 57
def isAlpha (b : Byte) : Bool :=
  (65 ≤ b.toNat && b.toNat ≤ 90) || (97 ≤ b.toNat && b.toNat ≤ 122)

/-- RFC 9110 `tchar`: the bytes of a method or a field name. -/
def isToken (b : Byte) : Bool :=
  isDigit b || isAlpha b || (ascii "!#$%&'*+-.^_`|~").contains b

/-- Visible ASCII: the bytes of a request target. -/
def isVisible (b : Byte) : Bool := 33 ≤ b.toNat && b.toNat ≤ 126

/-- The bytes of a field value: visible ASCII, space, tab, and `obs-text`. -/
def isFieldValue (b : Byte) : Bool := b = 9 || (32 ≤ b.toNat && b.toNat ≠ 127)

/-- Space or tab. -/
def isBlank (b : Byte) : Bool := b = 32 || b = 9

def toLower (b : Byte) : Byte := if 65 ≤ b.toNat && b.toNat ≤ 90 then b + 32 else b

end Byte

namespace Bytes

def toLower (bs : Bytes) : Bytes := bs.map Byte.toLower

/-- Drop leading and trailing blanks. -/
def trim (bs : Bytes) : Bytes :=
  ((bs.dropWhile Byte.isBlank).reverse.dropWhile Byte.isBlank).reverse

/-- A non-empty string of decimal digits as a number. -/
def toNat? (bs : Bytes) : Option Nat :=
  if bs ≠ [] ∧ bs.all Byte.isDigit then
    some (bs.foldl (fun n b => 10 * n + (b.toNat - 48)) 0)
  else none

/-- A number in decimal. -/
def ofNat (n : Nat) : Bytes := (Nat.toDigits 10 n).map fun c => BitVec.ofNat 8 c.toNat

/-- Split at every `sep`. -/
def splitAt (sep : Byte) : Bytes → List Bytes
  | [] => [[]]
  | b :: bs =>
    if b = sep then [] :: splitAt sep bs
    else match splitAt sep bs with
      | [] => [[b]]
      | l :: ls => (b :: l) :: ls

end Bytes

end Wandler
