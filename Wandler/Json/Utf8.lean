/-
Reading UTF-8 (`Wandler/Json/Rfc3629.lean`). `characterSize` finds the character at the start of a
string, as the Go code does, and `characterNumber` says which one it is.
-/
module

public import Wandler.Json.Rfc3629

@[expose] public section

namespace Wandler.Rfc3629

/-- An octet of a character after the first one. -/
abbrev IsTail (octet : Byte) : Prop := 0x80 ≤ octet.toNat ∧ octet.toNat < 0xC0

/-- How many octets the character at the start of `s` has. It is 0 if `s` does not start with the
encoding of a character. -/
def characterSize (s : Bytes) : Nat :=
  match s with
  | [] => 0
  | a :: rest =>
    if a.toNat < 0x80 then 1
    else if a.toNat < 0xC2 ∨ 0xF4 < a.toNat then 0
    else if a.toNat < 0xE0 then
      match rest with
      | b :: _ => if IsTail b then 2 else 0
      | [] => 0
    else
      match rest with
      | b :: c :: rest =>
        if ¬ (IsTail b ∧ IsTail c) then 0
        else if a.toNat < 0xF0 then
          if (a.toNat = 0xE0 ∧ b.toNat < 0xA0) ∨ (a.toNat = 0xED ∧ 0xA0 ≤ b.toNat) then 0 else 3
        else
          match rest with
          | d :: _ =>
            if ¬ IsTail d ∨ (a.toNat = 0xF0 ∧ b.toNat < 0x90) ∨ (a.toNat = 0xF4 ∧ 0x90 ≤ b.toNat) then 0
            else 4
          | [] => 0
      | _ => 0

/-- The number of the character with these octets. -/
def characterNumber (octets : Bytes) : Nat :=
  match octets with
  | [a] => a.toNat
  | [a, b] => (a.toNat - 0xC0) * 64 + (b.toNat - 0x80)
  | [a, b, c] => ((a.toNat - 0xE0) * 64 + (b.toNat - 0x80)) * 64 + (c.toNat - 0x80)
  | [a, b, c, d] =>
    (((a.toNat - 0xF0) * 64 + (b.toNat - 0x80)) * 64 + (c.toNat - 0x80)) * 64 + (d.toNat - 0x80)
  | _ => 0

theorem octet_toNat (pattern bits n : Nat) (h : pattern + 2 ^ bits ≤ 256) :
    (octet pattern bits n).toNat = pattern + n % 2 ^ bits := by
  have : n % 2 ^ bits < 2 ^ bits := Nat.mod_lt _ (Nat.two_pow_pos bits)
  simp only [octet, BitVec.toNat_ofNat]
  omega

theorem octet_eq {pattern bits n : Nat} {b : Byte} (h : pattern + 2 ^ bits ≤ 256)
    (hb : b.toNat = pattern + n % 2 ^ bits) : octet pattern bits n = b :=
  BitVec.eq_of_toNat_eq ((octet_toNat _ _ _ h).trans hb.symm)

theorem utf8_length_pos (character : Nat) : 0 < (utf8 character).length := by
  unfold utf8; repeat' split
  all_goals simp

theorem utf8_length_le (character : Nat) : (utf8 character).length ≤ 4 := by
  unfold utf8; repeat' split
  all_goals simp

/-- The character at the start of a string is found. -/
theorem characterSize_utf8 {character : Nat} (h : IsCharacter character) (rest : Bytes) :
    characterSize (utf8 character ++ rest) = (utf8 character).length := by
  obtain ⟨hmax, hsurrogate⟩ := h
  have h7 (n : Nat) := octet_toNat 0b0_0000000 7 n (by decide)
  have h5 (n : Nat) := octet_toNat 0b110_00000 5 n (by decide)
  have h4 (n : Nat) := octet_toNat 0b1110_0000 4 n (by decide)
  have h3 (n : Nat) := octet_toNat 0b11110_000 3 n (by decide)
  have h6 (n : Nat) := octet_toNat 0b10_000000 6 n (by decide)
  unfold utf8
  split
  · simp only [List.cons_append, List.nil_append, characterSize, List.length_singleton, h7]
    rw [ite_eq_left (by omega)]
  split
  · simp only [List.cons_append, List.nil_append, characterSize, IsTail, h5, h6]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
    rfl
  split
  · simp only [List.cons_append, List.nil_append, characterSize, IsTail, h4, h6]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left (by omega),
      ite_eq_right (by omega)]
    rfl
  · simp only [List.cons_append, List.nil_append, characterSize, IsTail, h3, h6]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
    rfl

/-- What is found is a character. -/
theorem utf8_characterNumber {s : Bytes} (h : characterSize s ≠ 0) :
    IsCharacter (characterNumber (s.take (characterSize s))) ∧
      utf8 (characterNumber (s.take (characterSize s))) = s.take (characterSize s) ∧
      characterSize s ≤ s.length := by
  unfold characterSize at h ⊢
  split at h
  · exact absurd rfl h
  rename_i a rest
  have ha := a.isLt
  split at h
  · next h1 =>
    rw [ite_eq_left h1]
    show IsCharacter a.toNat ∧
      utf8 a.toNat = [a] ∧ _
    refine ⟨⟨by omega, by omega⟩, ?_, by simp⟩
    rw [utf8, ite_eq_left (by omega), octet_eq (b := a) (by decide) (by omega)]
  next h1 =>
  rw [ite_eq_right h1]
  split at h
  · exact absurd rfl h
  next h2 =>
  rw [ite_eq_right h2]
  split at h
  · next h3 =>
    rw [ite_eq_left h3]
    split at h
    · rename_i b rest
      have hb := b.isLt
      split at h
      · next h4 =>
        rw [ite_eq_left h4]
        obtain ⟨h4, h5⟩ := h4
        show IsCharacter ((a.toNat - 0xC0) * 64 + (b.toNat - 0x80)) ∧
          utf8 ((a.toNat - 0xC0) * 64 + (b.toNat - 0x80)) = [a, b] ∧ _
        refine ⟨⟨by omega, by omega⟩, ?_, by simp⟩
        rw [utf8, ite_eq_right (by omega), ite_eq_left (by omega), octet_eq (b := a) (by decide) (by omega),
          octet_eq (b := b) (by decide) (by omega)]
      · exact absurd rfl h
    · exact absurd rfl h
  next h3 =>
  rw [ite_eq_right h3]
  split at h
  · rename_i b c rest
    have hb := b.isLt
    have hc := c.isLt
    split at h
    · exact absurd rfl h
    next h4 =>
    rw [ite_eq_right h4]
    obtain ⟨⟨h4, h5⟩, h6, h7⟩ := Decidable.not_not.1 h4
    split at h
    · next h8 =>
      rw [ite_eq_left h8]
      split at h
      · exact absurd rfl h
      next h9 =>
      rw [ite_eq_right h9]
      show IsCharacter (((a.toNat - 0xE0) * 64 + (b.toNat - 0x80)) * 64 + (c.toNat - 0x80)) ∧
        utf8 (((a.toNat - 0xE0) * 64 + (b.toNat - 0x80)) * 64 + (c.toNat - 0x80)) = [a, b, c] ∧ _
      refine ⟨⟨by omega, by omega⟩, ?_, by simp⟩
      rw [utf8, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
        octet_eq (b := a) (by decide) (by omega), octet_eq (b := b) (by decide) (by omega),
        octet_eq (b := c) (by decide) (by omega)]
    next h8 =>
    rw [ite_eq_right h8]
    split at h
    · rename_i d rest
      have hd := d.isLt
      split at h
      · exact absurd rfl h
      next h9 =>
      rw [ite_eq_right h9]
      simp only [IsTail, not_or, Decidable.not_not] at h9
      obtain ⟨⟨h9, h10⟩, h11, h12⟩ := h9
      show IsCharacter ((((a.toNat - 0xF0) * 64 + (b.toNat - 0x80)) * 64 + (c.toNat - 0x80)) * 64 +
          (d.toNat - 0x80)) ∧
        utf8 ((((a.toNat - 0xF0) * 64 + (b.toNat - 0x80)) * 64 + (c.toNat - 0x80)) * 64 +
          (d.toNat - 0x80)) = [a, b, c, d] ∧ _
      refine ⟨⟨by omega, by omega⟩, ?_, by simp⟩
      rw [utf8, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        octet_eq (b := a) (by decide) (by omega), octet_eq (b := b) (by decide) (by omega),
        octet_eq (b := c) (by decide) (by omega), octet_eq (b := d) (by decide) (by omega)]
    · exact absurd rfl h
  · exact absurd rfl h

/-- Two characters have different octets. -/
theorem characterNumber_utf8 {character : Nat} (h : character < 0x200000) :
    characterNumber (utf8 character) = character := by
  have h7 (n : Nat) := octet_toNat 0b0_0000000 7 n (by decide)
  have h5 (n : Nat) := octet_toNat 0b110_00000 5 n (by decide)
  have h4 (n : Nat) := octet_toNat 0b1110_0000 4 n (by decide)
  have h3 (n : Nat) := octet_toNat 0b11110_000 3 n (by decide)
  have h6 (n : Nat) := octet_toNat 0b10_000000 6 n (by decide)
  unfold utf8
  by_cases h1 : character ≤ 0x7F
  · rw [ite_eq_left h1]
    show (octet _ _ _).toNat = _
    rw [h7]; omega
  by_cases h2 : character ≤ 0x7FF
  · rw [ite_eq_right h1, ite_eq_left h2]
    show ((octet _ _ _).toNat - 0xC0) * 64 + ((octet _ _ _).toNat - 0x80) = _
    rw [h5, h6]; omega
  by_cases h8 : character ≤ 0xFFFF
  · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h8]
    show (((octet _ _ _).toNat - 0xE0) * 64 + ((octet _ _ _).toNat - 0x80)) * 64 +
      ((octet _ _ _).toNat - 0x80) = _
    rw [h4, h6, h6]; omega
  · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h8]
    show ((((octet _ _ _).toNat - 0xF0) * 64 + ((octet _ _ _).toNat - 0x80)) * 64 +
      ((octet _ _ _).toNat - 0x80)) * 64 + ((octet _ _ _).toNat - 0x80) = _
    rw [h3, h6, h6, h6]; omega

/-- An octet string is the encoding of at most one sequence of characters. -/
theorem utf8_unique {cs ds : List Nat} (hc : ∀ c ∈ cs, IsCharacter c) (hd : ∀ d ∈ ds, IsCharacter d)
    (h : cs.flatMap utf8 = ds.flatMap utf8) : cs = ds := by
  have nonempty (c : Nat) (rest : Bytes) : utf8 c ++ rest ≠ [] := by
    unfold utf8
    repeat' split
    all_goals exact List.cons_ne_nil _ _
  induction cs generalizing ds with
  | nil =>
    cases ds with
    | nil => rfl
    | cons d ds => exact absurd h.symm (nonempty d _)
  | cons c cs ih =>
    cases ds with
    | nil => exact absurd h (nonempty c _)
    | cons d ds =>
      have isC := hc c (by simp)
      have isD := hd d (by simp)
      rw [List.flatMap_cons, List.flatMap_cons] at h
      have size := characterSize_utf8 isC (cs.flatMap utf8)
      rw [h, characterSize_utf8 isD] at size
      obtain ⟨first, rest⟩ := List.append_inj h size.symm
      have same := congrArg characterNumber first
      rw [characterNumber_utf8 (by unfold IsCharacter at isC; omega),
        characterNumber_utf8 (by unfold IsCharacter at isD; omega)] at same
      rw [same, ih (fun c h => hc c (by simp [h])) (fun d h => hd d (by simp [h])) rest]

/-- ASCII text is UTF-8. For the names of members, as in `isUtf8_of_ascii (text := ascii "name") (by
decide)`. -/
theorem isUtf8_of_ascii {text : Bytes} (h : text.all fun b => b.toNat < 0x80) : IsUtf8 text := by
  refine ⟨text.map BitVec.toNat, fun character hc => ?_, ?_⟩
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hc
    have : b.toNat < 0x80 := by simpa using List.all_eq_true.1 h b hb
    unfold IsCharacter
    omega
  · induction text with
    | nil => rfl
    | cons b text ih =>
      rw [List.all_cons, Bool.and_eq_true] at h
      have hb : b.toNat < 0x80 := by simpa using h.1
      have octet_eq : octet 0b0_0000000 7 b.toNat = b := BitVec.eq_of_toNat_eq (by
        rw [octet_toNat 0b0_0000000 7 _ (by decide)]; omega)
      rw [List.map_cons, List.flatMap_cons, ← ih h.2, utf8, ite_eq_left (by omega), octet_eq]
      rfl

end Wandler.Rfc3629
