/-
The reader of strings in the steps of the Go code, which writes the text of a string while it reads it,
and reads the two halves of a surrogate pair at once. For `Wandler/Proof/Json/Read.lean`.
-/
module

public import Wandler.Json.ReadFacts

@[expose] public section

set_option maxRecDepth 100000

namespace Wandler.Rfc8259

open Rfc3629

/-- The character of an escape without its reverse solidus, or of the two escapes of a surrogate pair. -/
def escapeAt : (s : Bytes) → Option (Nat × Bytes)
  | [] => none
  | letter :: rest =>
    if letter = 0x75 then
      (readUnit rest).bind fun (unit, rest) =>
        if unit < 0xD800 ∨ 0xDFFF < unit then some (unit, rest)
        else if 0xDBFF < unit ∨ rest.take 2 ≠ [0x5C, 0x75] then none
        else (readUnit (rest.drop 2)).bind fun (low, rest) =>
          if low < 0xDC00 ∨ 0xDFFF < low then none
          else some (0x10000 + (unit - 0xD800) * 2 ^ 10 + (low - 0xDC00), rest)
    else (escapes.lookup letter).map fun character => (character, rest)

/-- The characters of a string, where both halves of each surrogate pair are there. -/
def charactersAt (s : Bytes) : Option (List Nat × Bytes) :=
  (readChars (s.length + 1) s).bind fun (chars, rest) => (characters chars).map fun cs => (cs, rest)

/-- The text of a string, and what is after it. -/
def stringAt (s : Bytes) : Option (Bytes × Bytes) :=
  (readString true s).map fun (chars, rest) => (stringText chars, rest)

theorem stringAt_eq (s : Bytes) :
    stringAt s = (charactersAt s).map fun (cs, rest) => (cs.flatMap utf8, rest) := by
  rw [stringAt, readString, charactersAt]
  cases readChars (s.length + 1) s with
  | none => rfl
  | some result =>
    obtain ⟨chars, rest⟩ := result
    cases h : characters chars <;> simp [Option.filter_some, stringText, h]

theorem readChars_fuel {fuel : Nat} {s : Bytes} (h : s.length < fuel) :
    readChars fuel s = readChars (s.length + 1) s := by
  have key : ∀ (n : Nat) (s : Bytes) (fuel fuel' : Nat), s.length ≤ n → s.length < fuel →
      s.length < fuel' → readChars fuel s = readChars fuel' s := by
    intro n
    induction n with
    | zero =>
      intro s fuel fuel' hn h h'
      obtain ⟨fuel, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
      obtain ⟨fuel', rfl⟩ : ∃ k, fuel' = k + 1 := ⟨fuel' - 1, by omega⟩
      cases s with
      | nil => rfl
      | cons => cases hn
    | succ n ih =>
      intro s fuel fuel' hn h h'
      obtain ⟨fuel, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
      obtain ⟨fuel', rfl⟩ : ∃ k, fuel' = k + 1 := ⟨fuel' - 1, by omega⟩
      rw [readChars, readChars]
      cases hchar : readChar s with
      | none => rfl
      | some result =>
        obtain ⟨char, rest⟩ := result
        obtain ⟨text, -, rfl, hne⟩ := readChar_eq_some hchar
        have := List.length_pos_iff.2 hne
        rw [List.length_append] at hn h h'
        simp only [Option.bind_some]
        rw [ih rest fuel fuel' (by omega) (by omega) (by omega)]
  exact key s.length s _ _ (Nat.le_refl _) h (Nat.lt_succ_self _)

theorem charactersAt_quote (rest : Bytes) :
    charactersAt (quotationMark :: rest) = some ([], skipSpace rest) := by
  rw [charactersAt, readChars, ite_eq_left (by rfl)]; rfl

theorem charactersAt_char {s : Bytes} (h : s.head? ≠ some quotationMark) :
    charactersAt s = (readChar s).bind fun (char, rest) =>
      (readChars (rest.length + 1) rest).bind fun (chars, rest) =>
        (characters (char :: chars)).map fun cs => (cs, rest) := by
  rw [charactersAt, readChars, ite_eq_right h]
  cases hchar : readChar s with
  | none => rfl
  | some result =>
    obtain ⟨char, rest⟩ := result
    obtain ⟨text, -, rfl, hne⟩ := readChar_eq_some hchar
    have := List.length_pos_iff.2 hne
    simp only [Option.bind_some]
    rw [readChars_fuel (by rw [List.length_append]; omega)]
    cases readChars (rest.length + 1) rest <;> rfl

/-- A character that stands for itself. -/
theorem charactersAt_single {s rest : Bytes} {char : Char} {character : Nat}
    (h : s.head? ≠ some quotationMark) (hchar : readChar s = some (char, rest))
    (hcharacters : ∀ chars, characters (char :: chars) = (characters chars).map (character :: ·)) :
    charactersAt s = (charactersAt rest).map fun (cs, rest) => (character :: cs, rest) := by
  rw [charactersAt_char h, hchar, Option.bind_some, charactersAt]
  dsimp only
  cases readChars (rest.length + 1) rest with
  | none => rfl
  | some result =>
    simp only [Option.bind_some, hcharacters, Option.map_map]; rfl

theorem characters_unicode {number : Nat} (h : number < 0x10000)
    (h' : number < 0xD800 ∨ 0xDFFF < number) (chars : List Char) :
    characters (.unicode number :: chars) = (characters chars).map (number :: ·) := by
  have hcharacter : IsCharacter number := ⟨Nat.le_trans (Nat.le_of_lt h) (by decide), by omega⟩
  have hhigh : ¬ IsHighSurrogate number := by unfold IsHighSurrogate; omega
  cases chars with
  | nil => simp [characters, hcharacter]
  | cons char chars => cases char <;> simp [characters, hcharacter, hhigh]

theorem hexadecimal_four {digits : Bytes} (h : Rule.times 4 Rfc5234.HEXDIG digits) :
    hexadecimal digits < 0x10000 := by
  obtain ⟨hlen, hall⟩ := (Rule.times_byte hexdig_iff 4 _).1 h
  have hdigit : ∀ b : Byte, Byte.isHex b = true → hexDigit b < 16 := by decide
  match digits, hlen, hall with
  | [a, b, c, d], _, hall =>
    simp only [List.all_cons, List.all_nil, Bool.and_eq_true] at hall
    have := hdigit a hall.1
    have := hdigit b hall.2.1
    have := hdigit c hall.2.2.1
    have := hdigit d hall.2.2.2.1
    simp only [hexadecimal, List.foldl_cons, List.foldl_nil]
    omega

/-- A half of a surrogate pair stands for a character only before the escape of the other half. -/
theorem characters_half {unit : Nat} (h : 0xD800 ≤ unit ∧ unit ≤ 0xDFFF) {chars : List Char}
    (hother : 0xDBFF < unit ∨ ∀ low rest, chars ≠ .unicode low :: rest) :
    characters (.unicode unit :: chars) = none := by
  have hcharacter : ¬ IsCharacter unit := fun h' => h'.2 h
  cases chars with
  | nil => simp [characters, hcharacter]
  | cons char chars =>
    cases char with
    | unescaped | escaped => simp [characters, hcharacter]
    | unicode low =>
      have hhigh : ¬ IsHighSurrogate unit := by
        rcases hother with hother | hother
        · unfold IsHighSurrogate; omega
        · exact absurd rfl (hother low chars)
      simp [characters, hcharacter, hhigh]

theorem characters_pair {unit low : Nat} (h : 0xD800 ≤ unit ∧ unit ≤ 0xDBFF) (chars : List Char) :
    characters (.unicode unit :: .unicode low :: chars) =
      if low < 0xDC00 ∨ 0xDFFF < low then none
      else (characters chars).map ((0x10000 + (unit - 0xD800) * 2 ^ 10 + (low - 0xDC00)) :: ·) := by
  have hcharacter : ¬ IsCharacter unit := fun h' => h'.2 ⟨h.1, by omega⟩
  have hhigh : IsHighSurrogate unit := h
  rw [characters]
  by_cases hlow : IsLowSurrogate low
  · rw [ite_eq_left ⟨hhigh, hlow⟩, ite_eq_right (by unfold IsLowSurrogate at hlow; omega)]
  · rw [ite_eq_right fun h => hlow h.2, ite_eq_right hcharacter,
      ite_eq_left (by unfold IsLowSurrogate at hlow; omega)]

theorem charactersAt_escape (s : Bytes) :
    charactersAt (escape :: s) = (escapeAt s).bind fun (character, rest) =>
      (charactersAt rest).map fun (cs, rest) => (character :: cs, rest) := by
  have hhead : (escape :: s).head? ≠ some quotationMark := by simp [escape, quotationMark]
  have hread : readChar (escape :: s) = readEscape s := by
    rw [readChar, ite_eq_left (by rfl), List.tail_cons]
  cases s with
  | nil => rw [charactersAt_char hhead, hread]; rfl
  | cons letter rest =>
  by_cases hu : letter = 0x75
  rotate_left
  · rw [readEscape, ite_eq_right hu] at hread
    rw [escapeAt, ite_eq_right hu]
    cases hletter : escapes.lookup letter with
    | none =>
      rw [charactersAt_char hhead, hread, hletter]; rfl
    | some character =>
      rw [charactersAt_single hhead (by rw [hread, hletter]; rfl) fun _ => by rw [characters]]
      rfl
  subst hu
  rw [readEscape, ite_eq_left rfl] at hread
  rw [escapeAt, ite_eq_left rfl]
  cases hunit : readUnit rest with
  | none => rw [charactersAt_char hhead, hread, hunit]; rfl
  | some result =>
  obtain ⟨unit, rest'⟩ := result
  rw [hunit] at hread
  obtain ⟨digits, hdigits, rfl, rfl⟩ := readUnit_eq_some hunit
  have hsmall := hexadecimal_four hdigits
  rw [Option.bind_some]
  dsimp only
  by_cases hsingle : hexadecimal digits < 0xD800 ∨ 0xDFFF < hexadecimal digits
  · rw [ite_eq_left hsingle, charactersAt_single hhead hread (characters_unicode hsmall hsingle)]
    rfl
  have hhalf : 0xD800 ≤ hexadecimal digits ∧ hexadecimal digits ≤ 0xDFFF := by omega
  generalize hexadecimal digits = unit at *
  rw [ite_eq_right hsingle, charactersAt_char hhead, hread, Option.map_some, Option.bind_some]
  dsimp only
  by_cases hnone : 0xDBFF < unit ∨ rest'.take 2 ≠ [0x5C, 0x75]
  · rw [ite_eq_left hnone, Option.bind_none, Option.bind_eq_none_iff]
    rintro ⟨chars, after⟩ hchars
    obtain ⟨text, space, htext, -, hrest⟩ := readChars_eq_some hchars
    rw [characters_half hhalf]
    · rfl
    · refine hnone.imp_right fun hnone low more e => hnone ?_
      subst e
      cases htext with
      | cons hchar _ =>
        cases hchar with
        | unicode => rw [hrest]; rfl
  · rw [ite_eq_right hnone]
    obtain ⟨hhigh, hnext⟩ : unit ≤ 0xDBFF ∧ rest'.take 2 = [0x5C, 0x75] := by
      simpa [Nat.not_lt] using hnone
    obtain ⟨more, rfl⟩ : ∃ more, rest' = escape :: 0x75 :: more := by
      match rest', hnext with
      | a :: b :: more, h => cases h; exact ⟨more, rfl⟩
      | [], h => cases h
      | [_], h => cases h
    rw [show (escape :: 0x75 :: more).drop 2 = more from rfl, readChars,
      ite_eq_right (by simp [escape, quotationMark]),
      show readChar (escape :: 0x75 :: more) = (readUnit more).map fun (number, rest) =>
        (.unicode number, rest) from by rw [readChar, ite_eq_left (by rfl)]; rfl]
    cases hlow : readUnit more with
    | none => rfl
    | some result =>
    obtain ⟨low, more'⟩ := result
    obtain ⟨digits', -, -, rfl⟩ := readUnit_eq_some hlow
    simp only [Option.map_some, Option.bind_some]
    rw [readChars_fuel (by simp; omega)]
    cases hchars : readChars (more'.length + 1) more' with
    | none =>
      split <;> simp [charactersAt, hchars]
    | some result =>
      obtain ⟨chars, after⟩ := result
      simp only [Option.map_some, Option.bind_some]
      rw [characters_pair ⟨hhalf.1, hhigh⟩]
      split
      · rfl
      · simp only [charactersAt, hchars, Option.bind_some, Option.map_map]; rfl

/-! ## The steps of `escapeAt` -/

/-- What `escapeAt` does with the first number `unit` of `\uXXXX`. -/
def pairAt (unit : Nat) (rest : Bytes) : Option (Nat × Bytes) :=
  if unit < 0xD800 ∨ 0xDFFF < unit then some (unit, rest)
  else if 0xDBFF < unit ∨ rest.take 2 ≠ [0x5C, 0x75] then none
  else (readUnit (rest.drop 2)).bind fun (low, rest) =>
    if low < 0xDC00 ∨ 0xDFFF < low then none
    else some (0x10000 + (unit - 0xD800) * 2 ^ 10 + (low - 0xDC00), rest)

theorem escapeAt_letter {letter : Byte} (h : letter ≠ 0x75) (s : Bytes) :
    escapeAt (letter :: s) = (escapes.lookup letter).map fun character => (character, s) := by
  rw [escapeAt, ite_eq_right h]

theorem escapeAt_unit (s : Bytes) :
    escapeAt (0x75 :: s) = (readUnit s).bind fun result => pairAt result.1 result.2 := by
  rw [escapeAt, ite_eq_left rfl]; rfl

theorem pairAt_single {unit : Nat} (h : unit < 0xD800 ∨ 0xDFFF < unit) (rest : Bytes) :
    pairAt unit rest = some (unit, rest) := ite_eq_left h

theorem pairAt_none {unit : Nat} {rest : Bytes} (h : ¬ (unit < 0xD800 ∨ 0xDFFF < unit))
    (hnone : 0xDBFF < unit ∨ rest.take 2 ≠ [0x5C, 0x75]) : pairAt unit rest = none := by
  rw [pairAt, ite_eq_right h, ite_eq_left hnone]

theorem pairAt_pair {unit : Nat} (h : ¬ (unit < 0xD800 ∨ 0xDFFF < unit)) (hhigh : ¬ 0xDBFF < unit)
    (rest : Bytes) :
    pairAt unit (0x5C :: 0x75 :: rest) = (readUnit rest).bind fun result =>
      if result.1 < 0xDC00 ∨ 0xDFFF < result.1 then none
      else some (0x10000 + (unit - 0xD800) * 2 ^ 10 + (result.1 - 0xDC00), result.2) := by
  rw [pairAt, ite_eq_right h, ite_eq_right (not_or.2 ⟨hhigh, fun h => h rfl⟩)]; rfl

/-! ## The text of a string -/

theorem stringAt_quote (rest : Bytes) :
    stringAt (quotationMark :: rest) = some ([], skipSpace rest) := by
  rw [stringAt_eq, charactersAt_quote]; rfl

theorem stringAt_nil : stringAt [] = none := rfl

theorem stringAt_escape (s : Bytes) :
    stringAt (escape :: s) = (escapeAt s).bind fun (character, rest) =>
      (stringAt rest).map fun (text, rest) => (utf8 character ++ text, rest) := by
  rw [stringAt_eq, charactersAt_escape]
  cases escapeAt s with
  | none => rfl
  | some result =>
    simp only [Option.bind_some, stringAt_eq, Option.map_map]
    rfl

/-- A character that is not escaped is copied. -/
theorem stringAt_unescaped {b : Byte} {s : Bytes} (hquote : b ≠ quotationMark) (hescape : b ≠ escape) :
    stringAt (b :: s) = if characterSize (b :: s) = 0 ∨ b.toNat < 0x20 then none
      else (stringAt ((b :: s).drop (characterSize (b :: s)))).map fun (text, rest) =>
        ((b :: s).take (characterSize (b :: s)) ++ text, rest) := by
  have hhead : (b :: s).head? ≠ some quotationMark := by simpa using hquote
  have hread : readChar (b :: s) =
      if characterSize (b :: s) = 0 ∨ b.toNat < 0x20 then none
      else some (.unescaped (characterNumber ((b :: s).take (characterSize (b :: s)))),
        (b :: s).drop (characterSize (b :: s))) := by
    rw [readChar, ite_eq_right (by simpa using hescape)]
    simp [hquote]
  split
  · next h =>
    rw [ite_eq_left h] at hread
    rw [stringAt_eq, charactersAt_char hhead, hread]; rfl
  · next h =>
    rw [ite_eq_right h] at hread
    rw [stringAt_eq, charactersAt_single hhead hread fun _ => by rw [characters], stringAt_eq, Option.map_map,
      Option.map_map]
    congr 1
    funext ⟨cs, rest⟩
    simp only [Function.comp, List.flatMap_cons, (utf8_characterNumber (not_or.1 h).1).2.1]

/-- A character is at the start of the string that it is read from. -/
theorem characterSize_le (s : Bytes) : characterSize s ≤ s.length ∧ characterSize s ≤ 4 := by
  by_cases h : characterSize s = 0
  · omega
  · have hsize := utf8_characterNumber h
    have := utf8_length_le (characterNumber (s.take (characterSize s)))
    rw [hsize.2.1, List.length_take] at this
    omega

theorem characterSize_ascii {b : Byte} (h : b.toNat < 0x80) (rest : Bytes) :
    characterSize (b :: rest) = 1 := by
  rw [characterSize.eq_def]
  exact ite_eq_left h

theorem escapeAt_lt {s rest : Bytes} {character : Nat} (h : escapeAt s = some (character, rest)) :
    character < 0x200000 := by
  cases s with
  | nil => cases h
  | cons letter s =>
  rw [escapeAt] at h
  split at h
  · obtain ⟨⟨unit, rest₁⟩, hunit, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨digits, hdigits, rfl, -⟩ := readUnit_eq_some hunit
    have := hexadecimal_four hdigits
    dsimp only at h
    split at h
    · cases h; omega
    split at h
    · cases h
    obtain ⟨⟨low, rest₂⟩, hlow, h⟩ := Option.bind_eq_some_iff.1 h
    dsimp only at h
    split at h
    · cases h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; omega
  · obtain ⟨character, hletter, e⟩ := Option.map_eq_some_iff.1 h
    cases e
    have : ∀ pair ∈ escapes, pair.2 < 0x200000 := by decide
    exact this _ (escapes_lookup.1 hletter)

end Wandler.Rfc8259
