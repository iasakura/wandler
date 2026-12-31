/-
ABNF (RFC 5234): the notation in which the RFCs give the syntax of HTTP and of URIs.

A rule is the set of the byte strings that match it. With the operators below, a rule of an RFC
is written here almost as it is printed there, so the two can be compared line by line:

| ABNF | here |
|---|---|
| `a b` | `a ++ b` |
| `a / b` | `a ||| b` (binds weaker than `++`, as in ABNF) |
| `"text"` | `"text"` (letters in both cases) |
| `%s"text"` | `exact "text"` |
| `%x30-39` | `range 0x30 0x39` |
| `*a`, `1*a`, `3a`, `*3a`, `1*4a` | `many a`, `many1 a`, `times 3 a`, `upTo 3 a`, `between 1 4 a` |
| `[ a ]` | `opt a` |

This file has no theorems. `Wandler/Http/Rfc3986.lean`, `Rfc9110.lean` and `Rfc9112.lean` use it.
-/
module

public import Wandler.Http.Bytes

@[expose] public section

namespace Wandler

/-- A rule of a grammar: `rule bs` says that the bytes `bs` match it. -/
def Rule : Type := Bytes → Prop

namespace Rule

instance : CoeFun Rule (fun _ => Bytes → Prop) := ⟨fun rule => rule⟩

/-- `%xLO-HI`: one byte from `lo` to `hi`. -/
def range (lo hi : Nat) : Rule := fun bs => ∃ b : Byte, bs = [b] ∧ lo ≤ b.toNat ∧ b.toNat ≤ hi

/-- `"text"`: these characters. A letter matches in upper and in lower case (RFC 5234, 2.3). -/
def text (s : String) : Rule := fun bs => Bytes.toLower bs = Bytes.toLower (ascii s)

/-- `%s"text"`: these characters, in this case (RFC 7405). -/
def exact (s : String) : Rule := fun bs => bs = ascii s

/-- `a b`: a match of `a`, then a match of `b`. -/
def cat (a b : Rule) : Rule := fun bs => ∃ x y : Bytes, bs = x ++ y ∧ a x ∧ b y

/-- `a / b`: a match of `a` or of `b`. -/
def alt (a b : Rule) : Rule := fun bs => a bs ∨ b bs

/-- `<min>*<max>rule`: at least `min` and, if there is a `max`, at most `max` matches of `rule`,
one after the other. -/
def rep (min : Nat) (max : Option Nat) (rule : Rule) : Rule := fun bs =>
  ∃ parts : List Bytes, bs = parts.flatten ∧ min ≤ parts.length ∧
    (∀ m ∈ max, parts.length ≤ m) ∧ ∀ part ∈ parts, rule part

instance : Coe String Rule := ⟨text⟩
instance : Append Rule := ⟨cat⟩
instance : OrOp Rule := ⟨alt⟩

/-- `*rule` -/
def many (rule : Rule) : Rule := rep 0 none rule

/-- `1*rule` -/
def many1 (rule : Rule) : Rule := rep 1 none rule

/-- `<n>rule`: exactly `n`. -/
def times (n : Nat) (rule : Rule) : Rule := rep n (some n) rule

/-- `*<n>rule`: at most `n`. -/
def upTo (n : Nat) (rule : Rule) : Rule := rep 0 (some n) rule

/-- `<min>*<max>rule` -/
def between (min max : Nat) (rule : Rule) : Rule := rep min (some max) rule

/-- `[ rule ]`: a match of `rule`, or nothing. -/
def opt (rule : Rule) : Rule := fun bs => bs = [] ∨ rule bs

end Rule

/-! ## Core rules (RFC 5234, B.1) -/

namespace Rfc5234

open Rule

/-- `ALPHA = %x41-5A / %x61-7A ; A-Z / a-z` -/
def ALPHA : Rule := range 0x41 0x5A ||| range 0x61 0x7A

/-- `DIGIT = %x30-39 ; 0-9` -/
def DIGIT : Rule := range 0x30 0x39

/-- `HEXDIG = DIGIT / "A" / "B" / "C" / "D" / "E" / "F"` -/
def HEXDIG : Rule := DIGIT ||| "A" ||| "B" ||| "C" ||| "D" ||| "E" ||| "F"

/-- `DQUOTE = %x22` -/
def DQUOTE : Rule := range 0x22 0x22

/-- `SP = %x20` -/
def SP : Rule := range 0x20 0x20

/-- `HTAB = %x09` -/
def HTAB : Rule := range 0x09 0x09

/-- `VCHAR = %x21-7E ; visible (printing) characters` -/
def VCHAR : Rule := range 0x21 0x7E

/-- `OCTET = %x00-FF ; 8 bits of data` -/
def OCTET : Rule := range 0x00 0xFF

end Rfc5234

/-! ## Numbers -/

/-- The number that the decimal digits `digits` write. -/
def decimal (digits : Bytes) : Nat := digits.foldl (fun n digit => 10 * n + (digit.toNat - 48)) 0

/-- The value of a hexadecimal digit: `0`-`9`, `A`-`F` or `a`-`f`. -/
def hexDigit (digit : Byte) : Nat :=
  if digit.toNat ≤ 57 then digit.toNat - 48
  else if digit.toNat ≤ 70 then digit.toNat - 55
  else digit.toNat - 87

/-- The number that the hexadecimal digits `digits` write. -/
def hexadecimal (digits : Bytes) : Nat := digits.foldl (fun n digit => 16 * n + hexDigit digit) 0

end Wandler
