/-
What Wandler makes of the JSON texts of RFC 8259 (`Wandler/Json/Rfc8259.lean`).

* `Rfc8259.Value.toJson`: the value that a syntax tree stands for.
* `Json.Supported`: the trees of the texts that Wandler accepts. Each condition is one kind of text
  that the grammar allows and that is refused.
* `Json.IsText`: both together, as a relation between a text and a value.

## Where the RFC leaves a choice

RFC 8259 leaves some things to the program that reads a text. These are the answers here, each with
the definition that says it.

* **A name twice in an object** (4): "The names within an object SHOULD be unique. [...] When the
  names within an object are not unique, the behavior of software that receives such an object is
  unpredictable. Many implementations report the last name/value pair only. Other implementations
  report an error or fail to parse the object". Here such a text is refused
  (`Json.Supported.object`). Otherwise two programs could find different values in one text, and one
  of them may be the check of what the other does. Names are compared after escapes are replaced:
  `{"a":1,"\u0061":2}` has a name twice.
* **Half of a surrogate pair** (8.2), as in `"\ud800"`: "the behavior of software that receives JSON
  texts containing such values is unpredictable". Here it is refused (`characters`). It is not a
  character, and has no encoding in UTF-8.
* **Depth** (9): "An implementation may set limits on the maximum depth of nesting." Here `depth` is
  the limit (`Json.Supported.array`, `Json.Supported.object`).
* **Size** (9): "An implementation may set limits on the size of texts that it accepts." Here there
  is none. The server limits the bodies of requests.
* **Range and precision of numbers** (6, 9): "An implementation may set limits on the range and
  precision of numbers." Here there are none: a number stays as it is written (`Json.number`).
  `Json.int?` reads the integers among them.
* **Length and characters of strings** (9): "An implementation may set limits on the length and
  character contents of strings." Here there are none, except for surrogates. `"\u0000"` is
  accepted, and so are numbers that Unicode has not given to a character.
* **Byte order mark** (8.1): implementations "MAY ignore the presence of a byte order mark rather
  than treating it as an error". Here it is an error, as in the grammar.
* **Order of members** (4): programs "differ as to whether or not they make the ordering of object
  members visible". Here it is kept (`Json.object`).

"A JSON parser MUST accept all texts that conform to the JSON grammar" (9). With the first two
answers, and not with the others, Wandler deviates from this on purpose. They are what I-JSON asks
of a text (RFC 7493, 2.3 and 2.1), which is JSON for programs that must understand each other.

This file has no theorems. `Wandler/Json/Agree.lean` proves that `Json.parse` computes
`Json.IsText`.
-/
module

public import Wandler.Json.Rfc8259
public import Wandler.Json.Value

@[expose] public section

namespace Wandler

open Rfc3629

namespace Rfc8259

/-! ## Strings -/

/-- The first half of a surrogate pair. -/
def IsHighSurrogate (number : Nat) : Prop := 0xD800 ≤ number ∧ number ≤ 0xDBFF

/-- The second half of a surrogate pair. -/
def IsLowSurrogate (number : Nat) : Prop := 0xDC00 ≤ number ∧ number ≤ 0xDFFF

instance (number : Nat) : Decidable (IsHighSurrogate number) := by
  unfold IsHighSurrogate; infer_instance

instance (number : Nat) : Decidable (IsLowSurrogate number) := by
  unfold IsLowSurrogate; infer_instance

/-- The characters of a string, or nothing if it has one half of a surrogate pair without the other.

7: "To escape an extended character that is not in the Basic Multilingual Plane, the character is
represented as a 12-character sequence, encoding the UTF-16 surrogate pair. So, for example, a
string containing only the G clef character (U+1D11E) may be represented as "\uD834\uDD1E"." The
first half has the first 10 bits of the number less `0x10000`, and the second half has the other 10
(RFC 2781, 2.2). -/
def characters : List Char → Option (List Nat)
  | [] => some []
  | .unescaped character :: rest => (characters rest).map (character :: ·)
  | .escaped character :: rest => (characters rest).map (character :: ·)
  | .unicode high :: .unicode low :: rest =>
    if IsHighSurrogate high ∧ IsLowSurrogate low then
      (characters rest).map ((0x10000 + (high - 0xD800) * 2 ^ 10 + (low - 0xDC00)) :: ·)
    else if IsCharacter high then (characters (.unicode low :: rest)).map (high :: ·)
    else none
  | .unicode number :: rest =>
    if IsCharacter number then (characters rest).map (number :: ·) else none

/-- What a string stands for, in UTF-8. It is empty for a string that is refused. -/
def stringText (chars : List Char) : Bytes := ((characters chars).getD []).flatMap utf8

/-! ## Values -/

mutual

/-- The value that a tree stands for. -/
def Value.toJson : Value → Json
  | .false => .bool false
  | .null => .null
  | .true => .bool true
  | .object members => .object (membersToJson members)
  | .array elements => .array (elementsToJson elements)
  | .number text => .number text
  | .string chars => .string (stringText chars)

/-- `toJson` of each element. -/
def elementsToJson : List Value → List Json
  | [] => []
  | element :: rest => element.toJson :: elementsToJson rest

/-- `stringText` of each name, and `toJson` of each value. -/
def membersToJson : List Member → List (Bytes × Json)
  | [] => []
  | (name, value) :: rest => (stringText name, value.toJson) :: membersToJson rest

end

end Rfc8259

open Rfc8259

/-- A reader with the limit `depth` accepts the text with this tree. `depth` is how deep arrays and
objects may be nested: the limit for `[[1]]` is at least 2. -/
inductive Json.Supported : (depth : Nat) → (tree : Value) → Prop
  | false {depth : Nat} : Json.Supported depth .false
  | null {depth : Nat} : Json.Supported depth .null
  | true {depth : Nat} : Json.Supported depth .true
  | number {depth : Nat} {text : Bytes} : Json.Supported depth (.number text)
  /-- Both halves of each surrogate pair are there. -/
  | string {depth : Nat} {chars : List Rfc8259.Char} :
      characters chars ≠ none → Json.Supported depth (.string chars)
  | array {depth : Nat} {elements : List Value} :
      (∀ element ∈ elements, Json.Supported depth element) →
      Json.Supported (depth + 1) (.array elements)
  /-- The names differ, and are strings as above. -/
  | object {depth : Nat} {members : List Member} :
      (∀ member ∈ members, Json.Supported depth member.2) →
      (∀ member ∈ members, characters member.1 ≠ none) →
      (members.map fun member => stringText member.1).Nodup →
      Json.Supported (depth + 1) (.object members)

/-- `text` is a JSON text that stands for the value `json`, and arrays and objects are nested at
most `depth` deep in it. -/
def Json.IsText (depth : Nat) (text : Bytes) (json : Json) : Prop :=
  ∃ tree : Value, Rfc8259.IsText text tree ∧ Json.Supported depth tree ∧ tree.toJson = json

end Wandler
