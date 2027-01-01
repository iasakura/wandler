/-
A reader of JSON texts, as functions. The Go code computes `Json.parse`
(`Wandler/Proof/Json/Parse.lean`), and `Wandler/Json/Agree.lean` proves that it finds exactly the
texts of RFC 8259 that Wandler accepts (`Json.IsText`), so this file needs no review.

Each function reads one part of a text at the start of `s`, and returns its syntax tree with what is
after it. Where white space is allowed after the part, that is skipped. Where it is allowed before
the part, the caller has skipped it.

With `strict := false`, strings with half of a surrogate pair and objects with a name twice are read
too. This is for the proof that a text has one tree.
-/
module

public import Wandler.Http.Uri
public import Wandler.Json.Meaning
public import Wandler.Json.Utf8

@[expose] public section

namespace Wandler.Rfc8259

open Rfc3629

def isSpace (b : Byte) : Bool := b = 0x20 || b = 0x0A || b = 0x09 || b = 0x0D

def skipSpace (s : Bytes) : Bytes := s.dropWhile isSpace

/-! ## Numbers -/

/-- What is after the digits at the start of `s`, if there are any. -/
def skipDigits (s : Bytes) : Option Bytes :=
  if s.head?.any Byte.isDigit then some (s.dropWhile Byte.isDigit) else none

def skipMinus (s : Bytes) : Bytes := if s.head? = some 0x2D then s.tail else s

def skipInt (s : Bytes) : Option Bytes :=
  if s.head? = some 0x30 then some s.tail else skipDigits s

def skipFrac (s : Bytes) : Option Bytes :=
  if s.head? = some 0x2E then skipDigits s.tail else some s

def skipSign (s : Bytes) : Bytes := if s.head? = some 0x2B ∨ s.head? = some 0x2D then s.tail else s

def skipExp (s : Bytes) : Option Bytes :=
  if s.head? = some 0x65 ∨ s.head? = some 0x45 then skipDigits (skipSign s.tail) else some s

def skipNumber (s : Bytes) : Option Bytes := ((skipInt (skipMinus s)).bind skipFrac).bind skipExp

/-- A number, as it is written. -/
def readNumber (s : Bytes) : Option (Bytes × Bytes) :=
  (skipNumber s).map fun rest => (s.take (s.length - rest.length), skipSpace rest)

/-! ## Strings -/

/-- Four hexadecimal digits. -/
def readUnit (s : Bytes) : Option (Nat × Bytes) :=
  if 4 ≤ s.length ∧ (s.take 4).all Byte.isHex then some (hexadecimal (s.take 4), s.drop 4) else none

/-- An escape, without its reverse solidus. -/
def readEscape : (s : Bytes) → Option (Char × Bytes)
  | [] => none
  | letter :: rest =>
    if letter = 0x75 then (readUnit rest).map fun (number, rest) => (.unicode number, rest)
    else (escapes.lookup letter).map fun character => (.escaped character, rest)

def readChar (s : Bytes) : Option (Char × Bytes) :=
  if s.head? = some escape then readEscape s.tail
  else if characterSize s = 0 ∨ s.head? = some quotationMark ∨ s.head?.any (·.toNat < 0x20) then none
  else some (.unescaped (characterNumber (s.take (characterSize s))), s.drop (characterSize s))

/-- The characters of a string, and the quotation mark after them. `fuel` is at least the length of
`s` and 1 more. -/
def readChars : (fuel : Nat) → (s : Bytes) → Option (List Char × Bytes)
  | 0, _ => none
  | fuel + 1, s =>
    if s.head? = some quotationMark then some ([], skipSpace s.tail)
    else (readChar s).bind fun (char, rest) =>
      (readChars fuel rest).map fun (chars, rest) => (char :: chars, rest)

def readString (strict : Bool) (s : Bytes) : Option (List Char × Bytes) :=
  (readChars (s.length + 1) s).filter fun (chars, _) => !strict || (characters chars).isSome

/-! ## Values -/

/-- Items with commas between them, and the byte `close` after them. -/
def readItems {α : Type} (read : Bytes → Option (α × Bytes)) (close : Byte) :
    (fuel : Nat) → (s : Bytes) → Option (List α × Bytes)
  | 0, _ => none
  | fuel + 1, s =>
    match read s with
    | some (item, b :: rest) =>
      if b = close then some ([item], skipSpace rest)
      else if b = 0x2C then
        (readItems read close fuel (skipSpace rest)).map fun (items, rest) => (item :: items, rest)
      else none
    | _ => none

/-- No item or several, and the byte `close` after them. -/
def readList {α : Type} (read : Bytes → Option (α × Bytes)) (close : Byte) (s : Bytes) :
    Option (List α × Bytes) :=
  if s.head? = some close then some ([], skipSpace s.tail) else readItems read close (s.length + 1) s

def readMember (strict : Bool) (read : Bytes → Option (Value × Bytes)) (s : Bytes) :
    Option (Member × Bytes) :=
  if s.head? = some quotationMark then
    match readString strict s.tail with
    | some (name, b :: rest) =>
      if b = 0x3A then (read (skipSpace rest)).map fun (value, rest) => ((name, value), rest) else none
    | _ => none
  else none

def readLiteral (literal : Bytes) (value : Value) (s : Bytes) : Option (Value × Bytes) :=
  if literal <+: s then some (value, skipSpace (s.drop literal.length)) else none

def readValue (strict : Bool) (depth : Nat) (s : Bytes) : Option (Value × Bytes) :=
  match s with
  | [] => none
  | b :: rest =>
    if b = quotationMark then
      (readString strict rest).map fun (chars, rest) => (.string chars, rest)
    else if b = 0x7B then
      match depth with
      | 0 => none
      | depth + 1 =>
        ((readList (readMember strict (readValue strict depth)) 0x7D (skipSpace rest)).filter
          fun (members, _) => !strict || decide (members.map fun member => stringText member.1).Nodup).map
          fun (members, rest) => (.object members, rest)
    else if b = 0x5B then
      match depth with
      | 0 => none
      | depth + 1 =>
        (readList (readValue strict depth) 0x5D (skipSpace rest)).map fun (elements, rest) =>
          (.array elements, rest)
    else if b = 0x2D ∨ b.isDigit then
      (readNumber s).map fun (text, rest) => (.number text, rest)
    else if b = 0x74 then readLiteral (ascii "true") .true s
    else if b = 0x66 then readLiteral (ascii "false") .false s
    else readLiteral (ascii "null") .null s

/-- The tree of a text. -/
def readText (strict : Bool) (depth : Nat) (text : Bytes) : Option Value :=
  match readValue strict depth (skipSpace text) with
  | some (tree, []) => some tree
  | _ => none

end Wandler.Rfc8259

namespace Wandler

/-- The value of the JSON text `text`, for a reader with the limit `depth` (`Json.Supported`). -/
def Json.parse (depth : Nat) (text : Bytes) : Option Json :=
  (Rfc8259.readText true depth text).map Rfc8259.Value.toJson

end Wandler
