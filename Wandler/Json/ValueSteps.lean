/-
The reader of values in the steps of the Go code, which makes the value while it reads the text. For
`Wandler/Proof/Json/Lists.lean` and `Wandler/Proof/Json/Parse.lean`.
-/
module

public import Wandler.Json.EncodeFacts
public import Wandler.Json.ReadSteps

@[expose] public section

set_option maxRecDepth 100000

namespace Wandler.Rfc8259

/-! ## Items -/

section items
variable {α β : Type} {read : Bytes → Option (α × Bytes)} {close : Byte}

/-- What is read is not longer than the string. -/
def Shrinks (read : Bytes → Option (α × Bytes)) : Prop :=
  ∀ {s rest : Bytes} {item : α}, read s = some (item, rest) → rest.length ≤ s.length

/-- `readItems` with enough fuel. -/
def itemsAt (read : Bytes → Option (α × Bytes)) (close : Byte) (s : Bytes) : Option (List α × Bytes) :=
  readItems read close (s.length + 1) s

theorem readItems_fuel (hread : Shrinks read) {fuel : Nat} {s : Bytes} (h : s.length < fuel) :
    readItems read close fuel s = itemsAt read close s := by
  have key : ∀ (n : Nat) (s : Bytes) (fuel fuel' : Nat), s.length ≤ n → s.length < fuel →
      s.length < fuel' → readItems read close fuel s = readItems read close fuel' s := by
    intro n
    induction n with
    | zero =>
      intro s fuel fuel' hn h h'
      obtain ⟨fuel, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
      obtain ⟨fuel', rfl⟩ : ∃ k, fuel' = k + 1 := ⟨fuel' - 1, by omega⟩
      rw [readItems, readItems]
      split
      · next hsome => have := hread hsome; simp at this; omega
      · rfl
    | succ n ih =>
      intro s fuel fuel' hn h h'
      obtain ⟨fuel, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
      obtain ⟨fuel', rfl⟩ : ∃ k, fuel' = k + 1 := ⟨fuel' - 1, by omega⟩
      rw [readItems, readItems]
      split
      · next item b rest hsome =>
        have := hread hsome
        have := skipSpace_length rest
        simp only [List.length_cons] at *
        rw [ih (skipSpace rest) fuel fuel' (by omega) (by omega) (by omega)]
      · rfl
  exact key s.length s _ _ (Nat.le_refl _) h (Nat.lt_succ_self _)

theorem itemsAt_none {s : Bytes} (h : read s = none) : itemsAt read close s = none := by
  rw [itemsAt, readItems, h]

theorem itemsAt_end {s : Bytes} {item : α} (h : read s = some (item, [])) :
    itemsAt read close s = none := by
  rw [itemsAt, readItems, h]

theorem itemsAt_close {s rest : Bytes} {item : α} (h : read s = some (item, close :: rest)) :
    itemsAt read close s = some ([item], skipSpace rest) := by
  rw [itemsAt, readItems, h]
  exact ite_eq_left rfl

theorem itemsAt_comma (hread : Shrinks read) (hclose : close ≠ 0x2C) {s rest : Bytes} {item : α}
    (h : read s = some (item, 0x2C :: rest)) :
    itemsAt read close s = (itemsAt read close (skipSpace rest)).map fun (items, rest) =>
      (item :: items, rest) := by
  have := hread h
  have := skipSpace_length rest
  simp only [List.length_cons] at *
  rw [itemsAt, readItems, h]
  dsimp only
  rw [ite_eq_right (Ne.symm hclose), ite_eq_left rfl, readItems_fuel hread (by omega)]

theorem itemsAt_other {s rest : Bytes} {item : α} {b : Byte} (h : read s = some (item, b :: rest))
    (hclose : b ≠ close) (hcomma : b ≠ 0x2C) : itemsAt read close s = none := by
  rw [itemsAt, readItems, h]
  dsimp only
  rw [ite_eq_right hclose, ite_eq_right hcomma]

theorem readList_items {s : Bytes} (h : s.head? ≠ some close) :
    readList read close s = (itemsAt read close s).map fun (items, rest) => ([] ++ items, rest) := by
  rw [readList, ite_eq_right h, ← itemsAt]
  cases itemsAt read close s <;> rfl

/-- Reading items and then changing each of them is reading the changed items. -/
theorem readItems_map (f : α → β) (fuel : Nat) (s : Bytes) :
    readItems (fun s => (read s).map fun (item, rest) => (f item, rest)) close fuel s =
      (readItems read close fuel s).map fun (items, rest) => (items.map f, rest) := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    rw [readItems, readItems]
    match read s with
    | none => rfl
    | some (item, []) => rfl
    | some (item, b :: rest) =>
      dsimp only [Option.map_some]
      split
      · rfl
      split
      · rw [ih, Option.map_map, Option.map_map]; rfl
      · rfl

theorem readList_map (f : α → β) (s : Bytes) :
    readList (fun s => (read s).map fun (item, rest) => (f item, rest)) close s =
      (readList read close s).map fun (items, rest) => (items.map f, rest) := by
  rw [readList, readList]
  split
  · rfl
  · exact readItems_map f _ s

end items

/-! ## Values -/

/-- The value at the start of `s`, and what is after it. -/
def valueAt (depth : Nat) (s : Bytes) : Option (Json × Bytes) :=
  (readValue true depth s).map fun (tree, rest) => (tree.toJson, rest)

/-- The name and the value of the member at the start of `s`, and what is after it. -/
def memberAt (depth : Nat) (s : Bytes) : Option ((Bytes × Json) × Bytes) :=
  if s.head? = some quotationMark then
    match stringAt s.tail with
    | some (name, b :: rest) =>
      if b = 0x3A then (valueAt depth (skipSpace rest)).map fun (value, rest) => ((name, value), rest)
      else none
    | _ => none
  else none

theorem valueAt_shrinks (depth : Nat) : Shrinks (valueAt depth) := by
  intro s rest json h
  obtain ⟨⟨tree, rest'⟩, hread, e⟩ := Option.map_eq_some_iff.1 h
  cases e
  obtain ⟨text, space, -, -, rfl, -⟩ := readValue_eq_some hread
  simp only [List.length_append]; omega

theorem stringAt_shrinks : Shrinks stringAt := by
  intro s rest text h
  obtain ⟨⟨chars, rest'⟩, hread, e⟩ := Option.map_eq_some_iff.1 h
  cases e
  obtain ⟨text, space, hs⟩ := readString_eq_some hread
  have := congrArg List.length hs.2.2.1
  simp only [List.length_append] at this; omega

theorem memberAt_shrinks (depth : Nat) : Shrinks (memberAt depth) := by
  intro s rest member h
  rw [memberAt] at h
  split at h
  · split at h
    · next name b rest' hname =>
      split at h
      · obtain ⟨⟨value, rest''⟩, hvalue, e⟩ := Option.map_eq_some_iff.1 h
        cases e
        have h₁ := valueAt_shrinks depth hvalue
        have h₂ := stringAt_shrinks hname
        have h₃ := skipSpace_length rest'
        simp only [List.length_cons, List.length_tail] at h₁ h₂ h₃
        omega
      · cases h
    · cases h
  · cases h

theorem memberAt_eq (depth : Nat) (s : Bytes) :
    memberAt depth s = (readMember true (readValue true depth) s).map fun (member, rest) =>
      ((stringText member.1, member.2.toJson), rest) := by
  rw [memberAt, readMember]
  split
  · rw [stringAt]
    match readString true s.tail with
    | none => rfl
    | some (name, []) => rfl
    | some (name, b :: rest) =>
      dsimp only [Option.map_some]
      split
      · rw [valueAt, Option.map_map, Option.map_map]; rfl
      · rfl
  · rfl

theorem memberAt_other {depth : Nat} {s : Bytes} (h : s.head? ≠ some quotationMark) :
    memberAt depth s = none := ite_eq_right h

theorem memberAt_none {depth : Nat} {s : Bytes} (h : stringAt s = none) :
    memberAt depth (quotationMark :: s) = none := by
  rw [memberAt, List.head?_cons, ite_eq_left rfl, List.tail_cons, h]

theorem memberAt_no_colon {depth : Nat} {s name rest : Bytes} (h : stringAt s = some (name, rest))
    (hcolon : rest.head? ≠ some 0x3A) : memberAt depth (quotationMark :: s) = none := by
  rw [memberAt, List.head?_cons, ite_eq_left rfl, List.tail_cons, h]
  cases rest with
  | nil => rfl
  | cons b rest => exact ite_eq_right fun e => hcolon (by rw [e]; rfl)

theorem memberAt_colon {depth : Nat} {s name rest : Bytes}
    (h : stringAt s = some (name, 0x3A :: rest)) :
    memberAt depth (quotationMark :: s) = (valueAt depth (skipSpace rest)).map fun (value, rest) =>
      ((name, value), rest) := by
  rw [memberAt, List.head?_cons, ite_eq_left rfl, List.tail_cons, h]
  exact ite_eq_left rfl

theorem valueAt_nil (depth : Nat) : valueAt depth [] = none := by
  rw [valueAt, readValue.eq_def]; rfl

theorem valueAt_string (depth : Nat) (s : Bytes) :
    valueAt depth (quotationMark :: s) = (stringAt s).map fun (text, rest) => (.string text, rest) := by
  rw [valueAt, readValue.eq_def]
  dsimp only
  rw [ite_eq_left rfl, stringAt, Option.map_map, Option.map_map]
  congr 1

theorem valueAt_object_zero (s : Bytes) : valueAt 0 (0x7B :: s) = none := by
  rw [valueAt, readValue.eq_def]; rfl

theorem valueAt_array_zero (s : Bytes) : valueAt 0 (0x5B :: s) = none := by
  rw [valueAt, readValue.eq_def]; rfl

theorem valueAt_object (depth : Nat) (s : Bytes) :
    valueAt (depth + 1) (0x7B :: s) =
      ((readList (memberAt depth) 0x7D (skipSpace s)).filter fun (members, _) =>
        decide (members.map (·.1)).Nodup).map fun (members, rest) => (.object members, rest) := by
  have hlist : readList (memberAt depth) 0x7D (skipSpace s) =
      (readList (readMember true (readValue true depth)) 0x7D (skipSpace s)).map
        fun (members, rest) =>
          (members.map fun member => (stringText member.1, member.2.toJson), rest) := by
    rw [show memberAt depth = _ from funext (memberAt_eq depth)]
    exact readList_map (fun member : Member => (stringText member.1, member.2.toJson)) _
  rw [valueAt, readValue.eq_def, hlist]
  dsimp only
  rw [ite_eq_right (by decide), ite_eq_left rfl]
  cases readList (readMember true (readValue true depth)) 0x7D (skipSpace s) with
  | none => rfl
  | some result =>
    obtain ⟨members, rest⟩ := result
    simp only [Option.map_some, Option.filter_some, List.map_map, Bool.not_true, Bool.false_or]
    have hnames : members.map ((fun x => x.1) ∘ fun member : Member =>
        (stringText member.1, member.2.toJson)) = members.map fun member => stringText member.1 := rfl
    rw [hnames]
    split
    · simp only [Option.map_some, Value.toJson, membersToJson_map]
    · rfl

theorem valueAt_array (depth : Nat) (s : Bytes) :
    valueAt (depth + 1) (0x5B :: s) =
      (readList (valueAt depth) 0x5D (skipSpace s)).map fun (elements, rest) =>
        (.array elements, rest) := by
  have hlist : readList (valueAt depth) 0x5D (skipSpace s) =
      (readList (readValue true depth) 0x5D (skipSpace s)).map fun (elements, rest) =>
        (elements.map (·.toJson), rest) :=
    readList_map (fun tree : Value => tree.toJson) _
  rw [valueAt, readValue.eq_def, hlist]
  dsimp only
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl, Option.map_map,
    Option.map_map]
  congr 1
  funext ⟨elements, rest⟩
  simp only [Function.comp, Value.toJson, elementsToJson_map]

theorem valueAt_number (depth : Nat) {b : Byte} (h : b = 0x2D ∨ b.isDigit = true) (s : Bytes) :
    valueAt depth (b :: s) = (readNumber (b :: s)).map fun (text, rest) => (.number text, rest) := by
  have hother : ∀ b : Byte, b = 0x2D ∨ b.isDigit = true →
      b ≠ quotationMark ∧ b ≠ 0x7B ∧ b ≠ 0x5B := by decide +kernel
  obtain ⟨h₁, h₂, h₃⟩ := hother b h
  rw [valueAt, readValue.eq_def]
  dsimp only
  rw [ite_eq_right h₁, ite_eq_right h₂, ite_eq_right h₃, ite_eq_left h, Option.map_map]
  congr 1

/-- Any other first byte is that of a literal. -/
theorem valueAt_literal (depth : Nat) {b : Byte} (s : Bytes) (h₁ : b ≠ quotationMark) (h₂ : b ≠ 0x7B)
    (h₃ : b ≠ 0x5B) (h₄ : ¬ (b = 0x2D ∨ b.isDigit = true)) :
    valueAt depth (b :: s) =
      (if b = 0x74 then readLiteral (ascii "true") .true (b :: s)
      else if b = 0x66 then readLiteral (ascii "false") .false (b :: s)
      else readLiteral (ascii "null") .null (b :: s)).map fun (tree, rest) => (tree.toJson, rest) := by
  rw [valueAt, readValue.eq_def]
  dsimp only
  rw [ite_eq_right h₁, ite_eq_right h₂, ite_eq_right h₃, ite_eq_right h₄]

end Wandler.Rfc8259

namespace Wandler

open Rfc8259

theorem Json.parse_eq (depth : Nat) (text : Bytes) :
    Json.parse depth text =
      match valueAt depth (skipSpace text) with
      | some (json, []) => some json
      | _ => none := by
  rw [Json.parse, readText, valueAt]
  match readValue true depth (skipSpace text) with
  | none => rfl
  | some (tree, []) => rfl
  | some (tree, b :: rest) => rfl

end Wandler
