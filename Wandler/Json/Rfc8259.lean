/-
RFC 8259, "The JavaScript Object Notation (JSON) Data Interchange Format": what the octets of a JSON
text are.

`IsText text tree` says that the octets `text` are a JSON text, and that `tree` is its syntax tree.

To review this file, put RFC 8259 beside it. Each definition is one rule of the RFC, under the
number of its section, and quotes it. Rules that others use come first, so sections 6 and 7 are
before 3 to 5. It is that rule in the notation of `Wandler/Http/Abnf.lean`, or a relation with the
same parts in the same order. The grammar of the RFC is about characters, and `IsChar` says where
they become octets: in UTF-8 (8.1). All other characters of the grammar are in ASCII.

A tree keeps what the text says: the order of members and elements, the names that an object has
twice, how a number is written, and how each character of a string is. It drops white space and the
delimiters.

What a tree stands for is in `Wandler/Json/Meaning.lean`, with the texts that Wandler does not
accept. This file has no theorems. `Wandler/Json/Agree.lean` proves that a text has one tree, and
that the reader reads exactly these texts.
-/
module

public import Wandler.Http.Abnf
public import Wandler.Json.Rfc3629

@[expose] public section

namespace Wandler.Rfc8259

open Rule Rfc5234 Rfc3629

/-- `%xNN`: the character with the number `n`, in ASCII. -/
def char (n : Nat) : Rule := range n n

/-! ## 2. JSON Grammar -/

/-- ```
ws = *(
        %x20 /              ; Space
        %x09 /              ; Horizontal tab
        %x0A /              ; Line feed or New line
        %x0D )              ; Carriage return
``` -/
def ws : Rule := many (char 0x20 ||| char 0x09 ||| char 0x0A ||| char 0x0D)

/-- `begin-array = ws %x5B ws  ; [ left square bracket` -/
def beginArray : Rule := ws ++ char 0x5B ++ ws

/-- `begin-object = ws %x7B ws  ; { left curly bracket` -/
def beginObject : Rule := ws ++ char 0x7B ++ ws

/-- `end-array = ws %x5D ws  ; ] right square bracket` -/
def endArray : Rule := ws ++ char 0x5D ++ ws

/-- `end-object = ws %x7D ws  ; } right curly bracket` -/
def endObject : Rule := ws ++ char 0x7D ++ ws

/-- `name-separator = ws %x3A ws  ; : colon` -/
def nameSeparator : Rule := ws ++ char 0x3A ++ ws

/-- `value-separator = ws %x2C ws  ; , comma` -/
def valueSeparator : Rule := ws ++ char 0x2C ++ ws

/-! ## 6. Numbers -/

/-- `decimal-point = %x2E  ; .` -/
def decimalPoint : Rule := char 0x2E

/-- `digit1-9 = %x31-39  ; 1-9` -/
def digit1to9 : Rule := range 0x31 0x39

/-- `e = %x65 / %x45  ; e E` -/
def e : Rule := char 0x65 ||| char 0x45

/-- `minus = %x2D  ; -` -/
def minus : Rule := char 0x2D

/-- `plus = %x2B  ; +` -/
def plus : Rule := char 0x2B

/-- `zero = %x30  ; 0` -/
def zero : Rule := char 0x30

/-- `exp = e [ minus / plus ] 1*DIGIT` -/
def exp : Rule := e ++ opt (minus ||| plus) ++ many1 DIGIT

/-- `frac = decimal-point 1*DIGIT` -/
def frac : Rule := decimalPoint ++ many1 DIGIT

/-- `int = zero / ( digit1-9 *DIGIT )` -/
def int : Rule := zero ||| (digit1to9 ++ many DIGIT)

/-- `number = [ minus ] int [ frac ] [ exp ]` -/
def number : Rule := opt minus ++ int ++ opt frac ++ opt exp

/-! ## 7. Strings -/

/-- `escape = %x5C  ; \` -/
def escape : Byte := 0x5C

/-- `quotation-mark = %x22  ; "` -/
def quotationMark : Byte := 0x22

/-- The tree of a `char`. -/
inductive Char where
  /-- `unescaped`: the character with this number. -/
  | unescaped (character : Nat)
  /-- The escape of two characters for the character with this number, such as `\n` for U+000A. -/
  | escaped (character : Nat)
  /-- `\uXXXX`, where `XXXX` is this number. -/
  | unicode (number : Nat)
deriving Repr, DecidableEq

/-- `unescaped = %x20-21 / %x23-5B / %x5D-10FFFF` -/
def Unescaped (character : Nat) : Prop :=
  (0x20 ≤ character ∧ character ≤ 0x21) ∨ (0x23 ≤ character ∧ character ≤ 0x5B) ∨
    (0x5D ≤ character ∧ character ≤ 0x10FFFF)

/-- The characters that can follow `escape`, except `u`, and the character that each escape stands
for:

```
%x22 /          ; "    quotation mark  U+0022
%x5C /          ; \    reverse solidus U+005C
%x2F /          ; /    solidus         U+002F
%x62 /          ; b    backspace       U+0008
%x66 /          ; f    form feed       U+000C
%x6E /          ; n    line feed       U+000A
%x72 /          ; r    carriage return U+000D
%x74 /          ; t    tab             U+0009
``` -/
def escapes : List (Byte × Nat) :=
  [(0x22, 0x0022), (0x5C, 0x005C), (0x2F, 0x002F), (0x62, 0x0008), (0x66, 0x000C), (0x6E, 0x000A),
    (0x72, 0x000D), (0x74, 0x0009)]

/-- `char = unescaped / escape ( ... / %x75 4HEXDIG )`, where `...` is in `escapes`. -/
inductive IsChar : Bytes → Char → Prop
  /-- 8.1: "JSON text exchanged between systems that are not part of a closed ecosystem MUST be
  encoded using UTF-8 [RFC3629]." -/
  | unescaped {character : Nat} :
      Unescaped character → IsCharacter character →
      IsChar (utf8 character) (.unescaped character)
  | escaped {letter : Byte} {character : Nat} :
      (letter, character) ∈ escapes →
      IsChar [escape, letter] (.escaped character)
  /-- `escape %x75 4HEXDIG  ; uXXXX  U+XXXX` -/
  | unicode {digits : Bytes} :
      times 4 HEXDIG digits →
      IsChar (escape :: 0x75 :: digits) (.unicode (hexadecimal digits))

/-- `*char` -/
inductive IsChars : Bytes → List Char → Prop
  | nil : IsChars [] []
  | cons {first rest : Bytes} {char : Char} {chars : List Char} :
      IsChar first char → IsChars rest chars →
      IsChars (first ++ rest) (char :: chars)

/-- `string = quotation-mark *char quotation-mark` -/
inductive IsString : Bytes → List Char → Prop
  | mk {characters : Bytes} {chars : List Char} :
      IsChars characters chars →
      IsString ([quotationMark] ++ characters ++ [quotationMark]) chars

/-! ## 3. Values, 4. Objects, 5. Arrays -/

/-- The tree of a `value`. -/
inductive Value where
  | false
  | null
  | true
  /-- The names and the values of its members. -/
  | object (members : List (List Char × Value))
  | array (elements : List Value)
  /-- A number as it is written. -/
  | number (text : Bytes)
  | string (chars : List Char)
deriving Repr

/-- The tree of a `member`: its name and its value. -/
abbrev Member : Type := List Char × Value

mutual

/-- 3: `value = false / null / true / object / array / number / string`, where `false =
%x66.61.6c.73.65  ; false`, `null = %x6e.75.6c.6c  ; null` and `true = %x74.72.75.65  ; true`. "The
literal names MUST be lowercase." -/
inductive IsValue : Bytes → Value → Prop
  | false : IsValue (ascii "false") .false
  | null : IsValue (ascii "null") .null
  | true : IsValue (ascii "true") .true
  | object {text : Bytes} {members : List Member} :
      IsObject text members → IsValue text (.object members)
  | array {text : Bytes} {elements : List Value} :
      IsArray text elements → IsValue text (.array elements)
  | number {text : Bytes} :
      number text → IsValue text (.number text)
  | string {text : Bytes} {chars : List Char} :
      IsString text chars → IsValue text (.string chars)

/-- 4: `object = begin-object [ member *( value-separator member ) ] end-object` -/
inductive IsObject : Bytes → List Member → Prop
  | empty {first last : Bytes} :
      beginObject first → endObject last → IsObject (first ++ last) []
  | members {first text last : Bytes} {members : List Member} :
      beginObject first → IsMembers text members → endObject last →
      IsObject (first ++ text ++ last) members

/-- 4: `member *( value-separator member )` -/
inductive IsMembers : Bytes → List Member → Prop
  | one {text : Bytes} {member : Member} :
      IsMember text member → IsMembers text [member]
  | more {text separator rest : Bytes} {member : Member} {members : List Member} :
      IsMember text member → valueSeparator separator → IsMembers rest members →
      IsMembers (text ++ separator ++ rest) (member :: members)

/-- 4: `member = string name-separator value` -/
inductive IsMember : Bytes → Member → Prop
  | mk {nameText separator valueText : Bytes} {name : List Char} {value : Value} :
      IsString nameText name → nameSeparator separator → IsValue valueText value →
      IsMember (nameText ++ separator ++ valueText) (name, value)

/-- 5: `array = begin-array [ value *( value-separator value ) ] end-array` -/
inductive IsArray : Bytes → List Value → Prop
  | empty {first last : Bytes} :
      beginArray first → endArray last → IsArray (first ++ last) []
  | elements {first text last : Bytes} {elements : List Value} :
      beginArray first → IsElements text elements → endArray last →
      IsArray (first ++ text ++ last) elements

/-- 5: `value *( value-separator value )` -/
inductive IsElements : Bytes → List Value → Prop
  | one {text : Bytes} {value : Value} :
      IsValue text value → IsElements text [value]
  | more {text separator rest : Bytes} {value : Value} {values : List Value} :
      IsValue text value → valueSeparator separator → IsElements rest values →
      IsElements (text ++ separator ++ rest) (value :: values)

end

/-! ## 2. JSON Grammar: the whole text -/

/-- `JSON-text = ws value ws`. The octets `text` are a JSON text, and `tree` is its tree. -/
inductive IsText : Bytes → Value → Prop
  | mk {before text after : Bytes} {tree : Value} :
      ws before → IsValue text tree → ws after →
      IsText (before ++ text ++ after) tree

end Wandler.Rfc8259
