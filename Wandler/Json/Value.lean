/-
JSON values, and the functions on them that models of applications use.

`Json` is what a JSON text stands for (`Wandler/Json/Meaning.lean`) and what the Go type
`json.Value` holds (`isValue` in `Wandler/Proof/Json/Value.lean`). `Json.encode` is the text that
Wandler writes for a value, and `Json.parse` the value that it reads in a text. That they are right
is proved against RFC 8259 in `Wandler/Json/Agree.lean` and `Wandler/Json/EncodeFacts.lean`. -/
module

public import Wandler.Http.Bytes

@[expose] public section

namespace Wandler

/-- A JSON value. Strings and names are in UTF-8, as in Go. A number is as it is written: no range
or precision is lost, and `1.0` and `1` are two values. The members of an object are in their order.
-/
inductive Json where
  | null
  | bool (b : Bool)
  | number (text : Bytes)
  | string (text : Bytes)
  | array (elements : List Json)
  | object (members : List (Bytes × Json))
deriving Repr

namespace Json

/-! ## Taking values apart -/

/-- The characters of a string. -/
def string? : Json → Option Bytes
  | .string text => some text
  | _ => none

def bool? : Json → Option Bool
  | .bool b => some b
  | _ => none

/-- The text of a number. -/
def number? : Json → Option Bytes
  | .number text => some text
  | _ => none

/-- The integer that `text` writes, which is decimal digits after an optional minus sign. -/
def decimalInt? (text : Bytes) : Option Int :=
  if text.head? = some 0x2D then (Bytes.toNat? text.tail).map fun n : Nat => -(n : Int)
  else (Bytes.toNat? text).map fun n : Nat => (n : Int)

/-- The integer that a number without fraction and exponent is, of any size. `1.0` and `1e3` are not
read as integers. -/
def int? : Json → Option Int
  | .number text => decimalInt? text
  | _ => none

/-- `int?`, if it fits into a 64-bit integer. -/
def int64? (json : Json) : Option Int :=
  json.int?.filter fun n => decide (-2 ^ 63 ≤ n ∧ n < 2 ^ 63)

def array? : Json → Option (List Json)
  | .array elements => some elements
  | _ => none

def object? : Json → Option (List (Bytes × Json))
  | .object members => some members
  | _ => none

/-- The value of the member called `name`. Of several, which a text that Wandler reads does not
have, it is the first. -/
def lookup (name : Bytes) : Json → Option Json
  | .object members => members.lookup name
  | _ => none

/-- The value of the member called `name`, or `null` if there is none. -/
def get (name : Bytes) (json : Json) : Json := (json.lookup name).getD .null

/-! ## Making values -/

/-- The number `n`, in decimal. -/
def int (n : Int) : Json :=
  .number (if n < 0 then ascii "-" ++ Bytes.ofNat n.natAbs else Bytes.ofNat n.natAbs)

/-! ## Equality -/

mutual

def decEq : (a b : Json) → Decidable (a = b)
  | .null, .null => isTrue rfl
  | .bool a, .bool b => decidable_of_iff (a = b) (by simp)
  | .number a, .number b => decidable_of_iff (a = b) (by simp)
  | .string a, .string b => decidable_of_iff (a = b) (by simp)
  | .array a, .array b =>
    match decEqElements a b with
    | isTrue h => isTrue (by rw [h])
    | isFalse h => isFalse (by simpa using h)
  | .object a, .object b =>
    match decEqMembers a b with
    | isTrue h => isTrue (by rw [h])
    | isFalse h => isFalse (by simpa using h)
  | .null, .bool _ | .null, .number _ | .null, .string _ | .null, .array _ | .null, .object _
  | .bool _, .null | .bool _, .number _ | .bool _, .string _ | .bool _, .array _ | .bool _, .object _
  | .number _, .null | .number _, .bool _ | .number _, .string _ | .number _, .array _
  | .number _, .object _ | .string _, .null | .string _, .bool _ | .string _, .number _
  | .string _, .array _ | .string _, .object _ | .array _, .null | .array _, .bool _
  | .array _, .number _ | .array _, .string _ | .array _, .object _ | .object _, .null
  | .object _, .bool _ | .object _, .number _ | .object _, .string _ | .object _, .array _ =>
    isFalse nofun

def decEqElements : (a b : List Json) → Decidable (a = b)
  | [], [] => isTrue rfl
  | [], _ :: _ | _ :: _, [] => isFalse nofun
  | a :: as, b :: bs =>
    match decEq a b, decEqElements as bs with
    | isTrue h, isTrue h' => isTrue (by rw [h, h'])
    | isFalse h, _ => isFalse fun e => h (List.cons.inj e).1
    | _, isFalse h => isFalse fun e => h (List.cons.inj e).2

def decEqMembers : (a b : List (Bytes × Json)) → Decidable (a = b)
  | [], [] => isTrue rfl
  | [], _ :: _ | _ :: _, [] => isFalse nofun
  | (name, a) :: as, (name', b) :: bs =>
    match (inferInstance : Decidable (name = name')), decEq a b, decEqMembers as bs with
    | isTrue h, isTrue h', isTrue h'' => isTrue (by rw [h, h', h''])
    | isFalse h, _, _ => isFalse fun e => h (Prod.mk.inj (List.cons.inj e).1).1
    | _, isFalse h, _ => isFalse fun e => h (Prod.mk.inj (List.cons.inj e).1).2
    | _, _, isFalse h => isFalse fun e => h (List.cons.inj e).2

end

instance : DecidableEq Json := decEq

end Json

end Wandler
