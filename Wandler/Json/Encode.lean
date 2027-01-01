/-
The text that Wandler writes for a JSON value. The Go code computes `Json.encode`
(`Wandler/Proof/Json/Encode.lean`), so a model of an application can say with it what the body of a
response is. `Wandler/Json/EncodeFacts.lean` proves that a reader gets the same value
(`Json.parse_encode`).

The text has no white space, and escapes only what RFC 8259 says must be: "All Unicode characters
may be placed within the quotation marks, except for the characters that MUST be escaped: quotation
mark, reverse solidus, and the control characters (U+0000 through U+001F)."
-/
module

public import Wandler.Json.Utf8
public import Wandler.Json.Value

@[expose] public section

namespace Wandler.Json

open Rfc3629

/-- A digit from `0` to `f`. -/
def hexDigitOf (n : Nat) : Byte := BitVec.ofNat 8 (if n < 10 then 0x30 + n else 0x61 + (n - 10))

/-- An octet of a string, escaped if it must be. -/
def escapeOctet (b : Byte) : Bytes :=
  if b = 0x22 ∨ b = 0x5C then [0x5C, b]
  else if b = 0x0A then ascii "\\n"
  else if b = 0x0D then ascii "\\r"
  else if b = 0x09 then ascii "\\t"
  else if b.toNat < 0x20 then ascii "\\u00" ++ [hexDigitOf (b.toNat / 16), hexDigitOf (b.toNat % 16)]
  else [b]

/-- `text` with escapes, where the first `left` octets belong to a character that is written already
in part. An octet that is not part of a character in UTF-8 becomes `\ufffd`, the replacement
character. -/
def escapeFrom : (left : Nat) → (text : Bytes) → Bytes
  | _, [] => []
  | left + 1, b :: rest => b :: escapeFrom left rest
  | 0, b :: rest =>
    match characterSize (b :: rest) with
    | 0 => ascii "\\ufffd" ++ escapeFrom 0 rest
    | left + 1 => escapeOctet b ++ escapeFrom left rest

/-- A string, with its quotation marks. -/
def quote (text : Bytes) : Bytes := ascii "\"" ++ escapeFrom 0 text ++ ascii "\""

mutual

/-- The text of a value. -/
def encode : Json → Bytes
  | .null => ascii "null"
  | .bool true => ascii "true"
  | .bool false => ascii "false"
  | .number text => text
  | .string text => quote text
  | .array elements => ascii "[" ++ encodeElements elements ++ ascii "]"
  | .object members => ascii "{" ++ encodeMembers members ++ ascii "}"

/-- The texts of the elements, with commas between them. -/
def encodeElements : List Json → Bytes
  | [] => []
  | [element] => element.encode
  | element :: next :: rest => element.encode ++ ascii "," ++ encodeElements (next :: rest)

/-- `name:value` of each member, with commas between them. -/
def encodeMembers : List (Bytes × Json) → Bytes
  | [] => []
  | [(name, value)] => quote name ++ ascii ":" ++ value.encode
  | (name, value) :: next :: rest =>
    quote name ++ ascii ":" ++ value.encode ++ ascii "," ++ encodeMembers (next :: rest)

end

end Wandler.Json
