/-
The writer in the steps of the Go code. For `Wandler/Proof/Json/Write.lean` and
`Wandler/Proof/Json/Encode.lean`.
-/
module

public import Wandler.Json.EncodeFacts
public import Wandler.Json.ReadSteps

@[expose] public section

set_option maxRecDepth 100000

namespace Wandler

open Rfc3629

/-- An octet that is a character, and is written as it is. -/
abbrev IsPlain (b : Byte) : Prop :=
  0x20 ≤ b.toNat ∧ b.toNat < 0x80 ∧ b ≠ 0x22 ∧ b ≠ 0x5C

theorem characterSize_one {b : Byte} {rest : Bytes} (h : characterSize (b :: rest) = 1) :
    b.toNat < 0x80 := by
  rw [characterSize.eq_def] at h
  dsimp only at h
  by_cases h' : b.toNat < 0x80
  · exact h'
  · rw [ite_eq_right h'] at h
    repeat' split at h
    all_goals cases h

theorem escapeFrom_one {b : Byte} {rest : Bytes} (h : characterSize (b :: rest) = 1) :
    Json.escapeFrom 0 (b :: rest) = Json.escapeOctet b ++ Json.escapeFrom 0 rest := by
  rw [Json.escapeFrom, h]

theorem escapeFrom_plain {b : Byte} (h : IsPlain b) (rest : Bytes) :
    Json.escapeFrom 0 (b :: rest) = [b] ++ Json.escapeFrom 0 rest := by
  rw [escapeFrom_one (Rfc8259.characterSize_ascii h.2.1 rest), Json.escapeOctet,
    ite_eq_right (not_or.2 h.2.2), ite_eq_right (by rintro rfl; exact absurd h.1 (by decide)),
    ite_eq_right (by rintro rfl; exact absurd h.1 (by decide)),
    ite_eq_right (by rintro rfl; exact absurd h.1 (by decide)), ite_eq_right (by omega)]

theorem escapeFrom_several {first rest : Bytes} (h : characterSize (first ++ rest) = first.length)
    (several : 1 < first.length) :
    Json.escapeFrom 0 (first ++ rest) = first ++ Json.escapeFrom 0 rest := by
  cases first with
  | nil => cases several
  | cons b first =>
    have hlarge : ¬ b.toNat < 0x80 := fun h' => by
      rw [List.cons_append, Rfc8259.characterSize_ascii h'] at h
      omega
    rw [List.cons_append] at h ⊢
    rw [Json.escapeFrom, h, List.length_cons]
    dsimp only
    rw [Rfc8259.escapeFrom_left, Json.escapeOctet,
      ite_eq_right (by rintro (rfl | rfl) <;> exact absurd hlarge (by decide)),
      ite_eq_right (by rintro rfl; exact absurd hlarge (by decide)),
      ite_eq_right (by rintro rfl; exact absurd hlarge (by decide)),
      ite_eq_right (by rintro rfl; exact absurd hlarge (by decide)), ite_eq_right (by omega)]
    rfl

/-- Writing one more element, after a comma if there is one before it. -/
theorem encodeElements_snoc (before : List Json) (element : Json) :
    Json.encodeElements (before ++ [element]) =
      (Json.encodeElements before ++ if before = [] then [] else [0x2C]) ++ element.encode := by
  induction before with
  | nil => simp [Json.encodeElements]
  | cons first before ih =>
    cases before with
    | nil => simp [Json.encodeElements, ascii]
    | cons second before =>
      rw [List.cons_append, List.cons_append, Json.encodeElements, ← List.cons_append, ih,
        Json.encodeElements]
      simp

theorem encodeMembers_snoc (before : List (Bytes × Json)) (name : Bytes) (value : Json) :
    Json.encodeMembers (before ++ [(name, value)]) =
      (((Json.encodeMembers before ++ if before = [] then [] else [0x2C]) ++ Json.quote name) ++ [0x3A]) ++
        value.encode := by
  induction before with
  | nil => simp [Json.encodeMembers, ascii]
  | cons first before ih =>
    obtain ⟨firstName, firstValue⟩ := first
    cases before with
    | nil => simp [Json.encodeMembers, ascii]
    | cons second before =>
      rw [List.cons_append, List.cons_append, Json.encodeMembers, ← List.cons_append, ih,
        Json.encodeMembers]
      simp

end Wandler
