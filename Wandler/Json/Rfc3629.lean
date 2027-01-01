/-
RFC 3629, "UTF-8, a transformation format of ISO 10646": the octets of a Unicode character.

A character is its number here. To review this file, put sections 3 and 4 of the RFC beside it.

This file has no theorems. What is proved about UTF-8 is in `Wandler/Json/Utf8.lean`: an octet
string is the encoding of at most one sequence of characters (`utf8_unique`), and the function that
the Go code follows finds the character at the start of a string (`characterSize_utf8`).
-/
module

public import Wandler.Http.Bytes

@[expose] public section

namespace Wandler.Rfc3629

/-- 3: "In UTF-8, characters from the U+0000..U+10FFFF range (the UTF-16 accessible range) are
encoded using sequences of 1 to 4 octets." And: "The definition of UTF-8 prohibits encoding
character numbers between U+D800 and U+DFFF, which are reserved for use with the UTF-16 encoding
form (as surrogate pairs) and do not directly represent characters." -/
def IsCharacter (character : Nat) : Prop :=
  character ≤ 0x10FFFF ∧ ¬ (0xD800 ≤ character ∧ character ≤ 0xDFFF)

instance (character : Nat) : Decidable (IsCharacter character) := by
  unfold IsCharacter; infer_instance

/-- An octet that starts with the bits `pattern`. The last `bits` bits of `n` are in the others. -/
def octet (pattern bits n : Nat) : Byte := BitVec.ofNat 8 (pattern + n % 2 ^ bits)

/-- 3: the octets of a character.

```
Char. number range  |        UTF-8 octet sequence
   (hexadecimal)    |              (binary)
--------------------+---------------------------------------------
0000 0000-0000 007F | 0xxxxxxx
0000 0080-0000 07FF | 110xxxxx 10xxxxxx
0000 0800-0000 FFFF | 1110xxxx 10xxxxxx 10xxxxxx
0001 0000-0010 FFFF | 11110xxx 10xxxxxx 10xxxxxx 10xxxxxx
```

"Fill in the bits marked x from the bits of the character number, expressed in binary. Start by
putting the lowest-order bit of the character number in the lowest-order position of the last octet
of the sequence, then put the next higher-order bit of the character number in the next higher-order
position of that octet, etc. When the x bits of the last octet are filled in, move on to the next to
last octet, then to the preceding one, etc. until all x bits are filled in." Each octet `10xxxxxx`
takes 6 bits. -/
def utf8 (character : Nat) : Bytes :=
  if character ≤ 0x7F then
    [octet 0b0_0000000 7 character]
  else if character ≤ 0x7FF then
    [octet 0b110_00000 5 (character / 2 ^ 6), octet 0b10_000000 6 character]
  else if character ≤ 0xFFFF then
    [octet 0b1110_0000 4 (character / 2 ^ 12), octet 0b10_000000 6 (character / 2 ^ 6),
      octet 0b10_000000 6 character]
  else
    [octet 0b11110_000 3 (character / 2 ^ 18), octet 0b10_000000 6 (character / 2 ^ 12),
      octet 0b10_000000 6 (character / 2 ^ 6), octet 0b10_000000 6 character]

/-- `octets` are the encoding of a sequence of characters, which may be empty. -/
def IsUtf8 (octets : Bytes) : Prop :=
  ∃ characters : List Nat, (∀ character ∈ characters, IsCharacter character) ∧
    octets = characters.flatMap utf8

end Wandler.Rfc3629
