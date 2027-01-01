/-
The parts of a JSON text: white space, numbers and strings. The functions of `Wandler/Json/Read.lean`
read exactly what the rules of RFC 8259 allow. `Wandler/Json/Agree.lean` has the same for whole texts.
-/
module

public import Wandler.Http.UriAgree
public import Wandler.Json.Read

@[expose] public section

set_option maxRecDepth 100000

namespace Wandler.Rfc8259

open Rule Rfc5234 Rfc3629

/-! ## White space and single characters -/

theorem ws_iff (bs : Bytes) : ws bs ↔ bs.all isSpace = true := by
  refine many_byte (byte_iff (by unfold char; single) ?_) bs
  unfold char
  simp only [alt_apply, range_single]
  decide

theorem char_iff (n : Nat) (bs : Bytes) (h : n < 256) : char n bs ↔ bs = [BitVec.ofNat 8 n] := by
  constructor
  · rintro ⟨b, rfl, low, high⟩
    rw [show b = BitVec.ofNat 8 n from BitVec.eq_of_toNat_eq (by simp; omega)]
  · rintro rfl
    exact ⟨_, rfl, by simp; omega, by simp; omega⟩

theorem ws_nil : ws [] := (ws_iff _).2 rfl

theorem ws_append {a b : Bytes} (ha : ws a) (hb : ws b) : ws (a ++ b) := by
  rw [ws_iff] at *; rw [List.all_append, ha, hb]; rfl

theorem skipSpace_ws {space : Bytes} (h : ws space) (s : Bytes) :
    skipSpace (space ++ s) = skipSpace s := by
  rw [ws_iff] at h
  rw [skipSpace, List.dropWhile_append_of_pos (by simpa using h)]; rfl

theorem skipSpace_cons {b : Byte} (h : isSpace b = false) (s : Bytes) :
    skipSpace (b :: s) = b :: s := by
  rw [skipSpace, List.dropWhile_cons, ite_eq_right (by simp [h])]

/-- What is skipped is white space. -/
theorem skipSpace_eq (s : Bytes) : ∃ space, ws space ∧ s = space ++ skipSpace s :=
  ⟨s.takeWhile isSpace, (ws_iff _).2 (List.all_takeWhile),
    (List.takeWhile_append_dropWhile (p := isSpace) (l := s)).symm⟩

/-- A structural character with white space around it. -/
theorem structural_iff (n : Nat) (bs : Bytes) (h : n < 256) :
    (ws ++ char n ++ ws) bs ↔
      ∃ before after, ws before ∧ ws after ∧ bs = before ++ BitVec.ofNat 8 n :: after := by
  simp only [cat_apply, char_iff n _ h]
  constructor
  · rintro ⟨_, after, rfl, ⟨before, _, rfl, hbefore, rfl⟩, hafter⟩
    exact ⟨before, after, hbefore, hafter, by simp⟩
  · rintro ⟨before, after, hbefore, hafter, rfl⟩
    exact ⟨_, after, by simp, ⟨before, _, rfl, hbefore, rfl⟩, hafter⟩

/-! ## Numbers -/

/-- A number that is before `rest` ends there: none of the characters that go on a number follows. -/
def NumberEnds (rest : Bytes) : Prop :=
  ∀ b, rest.head? = some b → b.isDigit = false ∧ b ≠ 0x2E ∧ b ≠ 0x65 ∧ b ≠ 0x45

theorem skipDigits_eq_some {s rest : Bytes} (h : skipDigits s = some rest) :
    ∃ digits, many1 DIGIT digits ∧ s = digits ++ rest := by
  rw [skipDigits] at h
  split at h
  · next hhead =>
    cases h
    refine ⟨s.takeWhile Byte.isDigit, (many1_byte digit_iff _).2 ⟨?_, List.all_takeWhile⟩,
      List.takeWhile_append_dropWhile.symm⟩
    cases s with
    | nil => cases hhead
    | cons b s => rw [List.takeWhile_cons, ite_eq_left (by simpa using hhead)]; simp
  · cases h

theorem skipDigits_append {digits rest : Bytes} (h : many1 DIGIT digits)
    (ends : ∀ b, rest.head? = some b → b.isDigit = false) : skipDigits (digits ++ rest) = some rest := by
  obtain ⟨hne, hall⟩ := (many1_byte digit_iff _).1 h
  rw [skipDigits, ite_eq_left]
  · rw [List.dropWhile_append_of_pos (by simpa using hall)]
    cases rest with
    | nil => rfl
    | cons b rest => simp [ends b rfl]
  · cases digits with
    | nil => exact absurd rfl hne
    | cons b digits =>
      simp only [List.all_cons, Bool.and_eq_true] at hall
      simpa using hall.1

theorem skipInt_eq_some {s rest : Bytes} (h : skipInt s = some rest) :
    ∃ text, int text ∧ s = text ++ rest := by
  rw [skipInt] at h
  split at h
  · next hhead =>
    cases s with
    | nil => cases hhead
    | cons b s =>
      cases hhead; cases h
      exact ⟨[0x30], .inl ((char_iff 0x30 _ (by decide)).2 rfl), rfl⟩
  · next hhead =>
    obtain ⟨digits, hdigits, rfl⟩ := skipDigits_eq_some h
    refine ⟨digits, .inr ?_, rfl⟩
    obtain ⟨hne, hall⟩ := (many1_byte digit_iff _).1 hdigits
    cases digits with
    | nil => exact absurd rfl hne
    | cons b digits =>
      simp only [List.all_cons, Bool.and_eq_true] at hall
      refine ⟨[b], digits, rfl, ⟨b, rfl, ?_⟩, (many_byte digit_iff _).2 hall.2⟩
      have hb : b ≠ 0x30 := by simpa using hhead
      have key : ∀ b : Byte, b.isDigit = true → b ≠ 0x30 → 0x31 ≤ b.toNat ∧ b.toNat ≤ 0x39 := by decide
      exact key b hall.1 hb

theorem skipInt_append {text rest : Bytes} (h : int text)
    (ends : ∀ b, rest.head? = some b → b.isDigit = false) : skipInt (text ++ rest) = some rest := by
  rcases h with h | ⟨_, digits, rfl, ⟨b, rfl, low, high⟩, hdigits⟩
  · rw [zero, char_iff 0x30 _ (by decide)] at h
    subst h; rfl
  · have key : ∀ b : Byte, 0x31 ≤ b.toNat ∧ b.toNat ≤ 0x39 → b.isDigit = true ∧ b ≠ 0x30 := by decide
    obtain ⟨hdigit, hne⟩ := key b ⟨low, high⟩
    rw [skipInt, ite_eq_right (by simpa using hne)]
    refine skipDigits_append ((many1_byte digit_iff _).2 ⟨by simp, ?_⟩) ends
    have hdigits := (many_byte digit_iff _).1 hdigits
    simp only [List.singleton_append, List.all_cons, hdigit, hdigits, Bool.and_self]

theorem skipMinus_eq (s : Bytes) : ∃ text, opt minus text ∧ s = text ++ skipMinus s := by
  rw [skipMinus]
  split
  · next hhead =>
    cases s with
    | nil => cases hhead
    | cons b s => cases hhead; exact ⟨[0x2D], .inr ((char_iff 0x2D _ (by decide)).2 rfl), rfl⟩
  · exact ⟨[], .inl rfl, rfl⟩

theorem skipSign_eq (s : Bytes) : ∃ text, opt (minus ||| plus) text ∧ s = text ++ skipSign s := by
  rw [skipSign]
  split
  · next hhead =>
    cases s with
    | nil => simp at hhead
    | cons b s =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      refine ⟨[b], .inr ?_, rfl⟩
      rcases hhead with rfl | rfl
      · exact .inr ((char_iff 0x2B _ (by decide)).2 rfl)
      · exact .inl ((char_iff 0x2D _ (by decide)).2 rfl)
  · exact ⟨[], .inl rfl, rfl⟩

theorem skipFrac_eq_some {s rest : Bytes} (h : skipFrac s = some rest) :
    ∃ text, opt frac text ∧ s = text ++ rest := by
  rw [skipFrac] at h
  split at h
  · next hhead =>
    cases s with
    | nil => cases hhead
    | cons b s =>
      cases hhead
      obtain ⟨digits, hdigits, hs⟩ := skipDigits_eq_some h
      rw [List.tail_cons] at hs
      subst hs
      exact ⟨0x2E :: digits, .inr ⟨[0x2E], digits, rfl, (char_iff 0x2E _ (by decide)).2 rfl, hdigits⟩,
        rfl⟩
  · cases h; exact ⟨[], .inl rfl, rfl⟩

theorem skipExp_eq_some {s rest : Bytes} (h : skipExp s = some rest) :
    ∃ text, opt exp text ∧ s = text ++ rest := by
  rw [skipExp] at h
  split at h
  · next hhead =>
    cases s with
    | nil => simp at hhead
    | cons b s =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      obtain ⟨digits, hdigits, hs⟩ := skipDigits_eq_some h
      obtain ⟨sign, hsign, hs'⟩ := skipSign_eq s
      rw [List.tail_cons] at hs
      rw [hs] at hs'
      subst hs'
      refine ⟨b :: (sign ++ digits), .inr ⟨[b] ++ sign, digits, by simp,
        ⟨[b], sign, rfl, ?_, hsign⟩, hdigits⟩, by simp⟩
      rcases hhead with rfl | rfl
      · exact .inl ((char_iff 0x65 _ (by decide)).2 rfl)
      · exact .inr ((char_iff 0x45 _ (by decide)).2 rfl)
  · cases h; exact ⟨[], .inl rfl, rfl⟩

theorem skipNumber_eq_some {s rest : Bytes} (h : skipNumber s = some rest) :
    ∃ text, number text ∧ s = text ++ rest := by
  rw [skipNumber] at h
  obtain ⟨s₃, h, h₃⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨s₂, h₁, h₂⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨m, hm, hs⟩ := skipMinus_eq s
  obtain ⟨i, hi, e₁⟩ := skipInt_eq_some h₁
  obtain ⟨f, hf, rfl⟩ := skipFrac_eq_some h₂
  obtain ⟨x, hx, rfl⟩ := skipExp_eq_some h₃
  rw [e₁] at hs
  exact ⟨m ++ i ++ f ++ x, ⟨_, _, rfl, ⟨_, _, rfl, ⟨_, _, rfl, hm, hi⟩, hf⟩, hx⟩, by simp [hs]⟩

theorem skipExp_append {text rest : Bytes} (h : opt exp text) (ends : NumberEnds rest) :
    skipExp (text ++ rest) = some rest := by
  rcases h with rfl | ⟨_, digits, rfl, ⟨e, sign, rfl, he, hsign⟩, hdigits⟩
  · rw [skipExp, ite_eq_right]
    · rfl
    · rintro (h | h)
      · exact (ends _ h).2.2.1 rfl
      · exact (ends _ h).2.2.2 rfl
  · have hdigits' := skipDigits_append hdigits fun b hb => (ends b hb).1
    obtain ⟨hne, hall⟩ := (many1_byte digit_iff _).1 hdigits
    have hsign : skipSign (sign ++ (digits ++ rest)) = digits ++ rest := by
      rcases hsign with rfl | h | h
      · rw [skipSign, ite_eq_right]
        · rfl
        · cases digits with
          | nil => exact absurd rfl hne
          | cons b digits =>
            simp only [List.all_cons, Bool.and_eq_true] at hall
            rintro (h | h) <;> (cases h; exact absurd hall.1 (by decide))
      · rw [minus, char_iff 0x2D _ (by decide)] at h; subst h; rfl
      · rw [plus, char_iff 0x2B _ (by decide)] at h; subst h; rfl
    rcases he with h | h
    · rw [char_iff 0x65 _ (by decide)] at h
      subst h
      rw [skipExp, ite_eq_left (.inl (by rfl))]
      simpa [hsign] using hdigits'
    · rw [char_iff 0x45 _ (by decide)] at h
      subst h
      rw [skipExp, ite_eq_left (.inr (by rfl))]
      simpa [hsign] using hdigits'

/-- What follows the digits of a number does not go on with a digit. -/
theorem exp_head {text rest : Bytes} (h : opt exp text) (ends : NumberEnds rest) :
    ∀ b, (text ++ rest).head? = some b → b.isDigit = false ∧ b ≠ 0x2E := by
  intro b hb
  rcases h with rfl | ⟨_, digits, rfl, ⟨e, sign, rfl, he, hsign⟩, hdigits⟩
  · exact ⟨(ends b hb).1, (ends b hb).2.1⟩
  · rcases he with h | h
    · rw [char_iff 0x65 _ (by decide)] at h; subst h; cases hb; decide
    · rw [char_iff 0x45 _ (by decide)] at h; subst h; cases hb; decide

theorem skipFrac_append {text rest : Bytes} (h : opt frac text)
    (ends : ∀ b, rest.head? = some b → b.isDigit = false ∧ b ≠ 0x2E) :
    skipFrac (text ++ rest) = some rest := by
  rcases h with rfl | ⟨point, digits, rfl, hpoint, hdigits⟩
  · rw [skipFrac, ite_eq_right]
    · rfl
    · exact fun h => (ends _ h).2 rfl
  · rw [decimalPoint, char_iff 0x2E _ (by decide)] at hpoint
    subst hpoint
    rw [skipFrac, ite_eq_left (by rfl)]
    exact skipDigits_append hdigits fun b hb => (ends b hb).1

theorem frac_head {text rest : Bytes} (h : opt frac text)
    (ends : ∀ b, rest.head? = some b → b.isDigit = false ∧ b ≠ 0x2E) :
    ∀ b, (text ++ rest).head? = some b → b.isDigit = false := by
  intro b hb
  rcases h with rfl | ⟨point, digits, rfl, hpoint, hdigits⟩
  · exact (ends b hb).1
  · rw [decimalPoint, char_iff 0x2E _ (by decide)] at hpoint
    subst hpoint; cases hb; decide

theorem skipNumber_append {text rest : Bytes} (h : number text) (ends : NumberEnds rest) :
    skipNumber (text ++ rest) = some rest := by
  obtain ⟨_, x, rfl, ⟨_, f, rfl, ⟨m, i, rfl, hm, hi⟩, hf⟩, hx⟩ := h
  have hminus : skipMinus (m ++ (i ++ (f ++ (x ++ rest)))) = i ++ (f ++ (x ++ rest)) := by
    rcases hm with rfl | h
    · rw [skipMinus, ite_eq_right]
      · rfl
      · rcases hi with h | ⟨_, digits, rfl, ⟨b, rfl, low, high⟩, -⟩
        · rw [zero, char_iff 0x30 _ (by decide)] at h; subst h; simp
        · intro h; cases h; exact absurd low (by decide)
    · rw [minus, char_iff 0x2D _ (by decide)] at h; subst h; rfl
  have h₁ := exp_head hx ends
  rw [skipNumber, List.append_assoc, List.append_assoc, List.append_assoc, hminus,
    skipInt_append hi (frac_head hf h₁), Option.bind_some, skipFrac_append hf h₁, Option.bind_some,
    skipExp_append hx ends]

theorem number_head {text : Bytes} (h : number text) :
    ∃ b rest, text = b :: rest ∧ (b = 0x2D ∨ b.isDigit = true) := by
  obtain ⟨_, x, rfl, ⟨_, f, rfl, ⟨m, i, rfl, hm, hi⟩, hf⟩, hx⟩ := h
  rcases hm with rfl | h
  · rcases hi with h | ⟨_, digits, rfl, ⟨b, rfl, low, high⟩, -⟩
    · rw [zero, char_iff 0x30 _ (by decide)] at h; subst h; exact ⟨_, _, rfl, .inr rfl⟩
    · have key : ∀ b : Byte, 0x31 ≤ b.toNat ∧ b.toNat ≤ 0x39 → b.isDigit = true := by decide
      exact ⟨_, _, rfl, .inr (key b ⟨low, high⟩)⟩
  · rw [minus, char_iff 0x2D _ (by decide)] at h; subst h; exact ⟨_, _, rfl, .inl rfl⟩

theorem readNumber_eq_some {s text rest : Bytes} (h : readNumber s = some (text, rest)) :
    ∃ space, number text ∧ ws space ∧ s = text ++ space ++ rest := by
  obtain ⟨after, hskip, e⟩ := Option.map_eq_some_iff.1 h
  cases e
  obtain ⟨text, hnumber, rfl⟩ := skipNumber_eq_some hskip
  obtain ⟨space, hspace, e⟩ := skipSpace_eq after
  refine ⟨space, ?_, hspace, ?_⟩
  · simpa using hnumber
  · simp [← e]

theorem readNumber_append {text rest : Bytes} (h : number text) (ends : NumberEnds rest) :
    readNumber (text ++ rest) = some (text, skipSpace rest) := by
  rw [readNumber, skipNumber_append h ends]; simp

/-! ## Strings -/

theorem readUnit_eq_some {s rest : Bytes} {number : Nat} (h : readUnit s = some (number, rest)) :
    ∃ digits, times 4 HEXDIG digits ∧ number = hexadecimal digits ∧ s = digits ++ rest := by
  rw [readUnit] at h
  split at h
  · next hhex =>
    cases h
    exact ⟨s.take 4, (times_byte hexdig_iff 4 _).2 ⟨by simp [hhex.1], hhex.2⟩, rfl,
      (List.take_append_drop 4 s).symm⟩
  · cases h

theorem readUnit_append {digits rest : Bytes} (h : times 4 HEXDIG digits) :
    readUnit (digits ++ rest) = some (hexadecimal digits, rest) := by
  obtain ⟨hlen, hall⟩ := (times_byte hexdig_iff 4 _).1 h
  have take : (digits ++ rest).take 4 = digits := by rw [← hlen, List.take_left]
  have drop : (digits ++ rest).drop 4 = rest := by rw [← hlen, List.drop_left]
  rw [readUnit, take, drop, ite_eq_left ⟨by simp [hlen], hall⟩]

theorem escapes_lookup {letter : Byte} {character : Nat} :
    escapes.lookup letter = some character ↔ (letter, character) ∈ escapes := by
  simp only [escapes, List.lookup_cons, List.lookup_nil, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
    or_false]
  constructor
  · intro h
    repeat' split at h
    all_goals simp_all
  · rintro (h | h | h | h | h | h | h | h) <;> obtain ⟨rfl, rfl⟩ := h <;> rfl

theorem u_not_escape : ∀ character, ((0x75 : Byte), character) ∉ escapes := by
  intro character h
  simp [escapes] at h

theorem unescaped_iff {character : Nat} (h : IsCharacter character) :
    Unescaped character ↔ 0x20 ≤ character ∧ character ≠ 0x22 ∧ character ≠ 0x5C := by
  obtain ⟨h, -⟩ := h
  unfold Unescaped
  omega

/-- The first octet of a character is its number, or not in ASCII. -/
theorem utf8_head {character : Nat} (h : IsCharacter character) :
    ∃ b rest, utf8 character = b :: rest ∧
      ((character < 0x80 ∧ b.toNat = character) ∨ (0x80 ≤ character ∧ 0x80 ≤ b.toNat)) := by
  obtain ⟨hmax, -⟩ := h
  unfold utf8
  split
  · exact ⟨_, _, rfl, .inl ⟨by omega, by rw [octet_toNat _ _ _ (by decide)]; omega⟩⟩
  split
  · exact ⟨_, _, rfl, .inr ⟨by omega, by rw [octet_toNat _ _ _ (by decide)]; omega⟩⟩
  split
  · exact ⟨_, _, rfl, .inr ⟨by omega, by rw [octet_toNat _ _ _ (by decide)]; omega⟩⟩
  · exact ⟨_, _, rfl, .inr ⟨by omega, by rw [octet_toNat _ _ _ (by decide)]; omega⟩⟩

theorem readChar_eq_some {s rest : Bytes} {char : Char} (h : readChar s = some (char, rest)) :
    ∃ text, IsChar text char ∧ s = text ++ rest ∧ text ≠ [] := by
  rw [readChar] at h
  split at h
  · next hhead =>
    cases s with
    | nil => cases hhead
    | cons b s =>
    cases hhead
    cases s with
    | nil => cases h
    | cons letter s =>
    rw [List.tail_cons, readEscape] at h
    split at h
    · next hu =>
      subst hu
      obtain ⟨⟨number, rest'⟩, hunit, e⟩ := Option.map_eq_some_iff.1 h
      cases e
      obtain ⟨digits, hdigits, rfl, rfl⟩ := readUnit_eq_some hunit
      exact ⟨_, .unicode hdigits, by simp, by simp⟩
    · obtain ⟨character, hletter, e⟩ := Option.map_eq_some_iff.1 h
      cases e
      exact ⟨_, .escaped (escapes_lookup.1 hletter), rfl, by simp⟩
  · next hescape =>
    split at h
    · cases h
    · next hthis =>
      simp only [not_or] at hthis
      obtain ⟨hsize, hquote, hcontrol⟩ := hthis
      cases h
      obtain ⟨hcharacter, hutf8, hlen⟩ := utf8_characterNumber hsize
      generalize characterNumber (s.take (characterSize s)) = character at *
      have split : s = utf8 character ++ s.drop (characterSize s) := by
        rw [hutf8, List.take_append_drop]
      refine ⟨_, .unescaped ((unescaped_iff hcharacter).2 ?_) hcharacter, split, ?_⟩
      · obtain ⟨b, tail, hb, hvalue⟩ := utf8_head hcharacter
        have hhead : s.head? = some b := by rw [split, hb]; rfl
        rw [hhead] at hescape hquote hcontrol
        simp only [Option.some.injEq, Option.any_some, decide_eq_true_eq] at hescape hquote hcontrol
        rcases hvalue with ⟨hsmall, hvalue⟩ | ⟨hlarge, -⟩
        · refine ⟨by omega, fun h => hquote (BitVec.eq_of_toNat_eq ?_),
            fun h => hescape (BitVec.eq_of_toNat_eq ?_)⟩
          · rw [hvalue, h]; rfl
          · rw [hvalue, h]; rfl
        · omega
      · exact List.ne_nil_of_length_pos (utf8_length_pos _)

theorem readChar_append {text rest : Bytes} {char : Char} (h : IsChar text char) :
    readChar (text ++ rest) = some (char, rest) ∧ (text ++ rest).head? ≠ some quotationMark ∧
      text ≠ [] := by
  cases h with
  | @unescaped character hunescaped hcharacter =>
    have hsize := characterSize_utf8 hcharacter rest
    obtain ⟨h20, h22, h5c⟩ := (unescaped_iff hcharacter).1 hunescaped
    obtain ⟨b, tail, hb, hvalue⟩ := utf8_head hcharacter
    have hhead : (utf8 character ++ rest).head? = some b := by rw [hb]; rfl
    have hquote : b ≠ quotationMark := by
      rintro rfl
      rcases hvalue with ⟨_, h⟩ | ⟨_, h⟩
      · exact h22 h.symm
      · exact absurd h (by decide)
    have hescape : b ≠ escape := by
      rintro rfl
      rcases hvalue with ⟨_, h⟩ | ⟨_, h⟩
      · exact h5c h.symm
      · exact absurd h (by decide)
    refine ⟨?_, by rw [hhead]; simpa using hquote, by rw [hb]; simp⟩
    rw [readChar, hhead, ite_eq_right (by simpa using hescape), ite_eq_right, hsize, List.take_left,
      List.drop_left, characterNumber_utf8 (by have := hcharacter.1; omega)]
    have := utf8_length_pos character
    simp only [Option.some.injEq, Option.any_some, decide_eq_true_eq, not_or]
    exact ⟨by omega, hquote, by omega⟩
  | @escaped letter character h =>
    refine ⟨?_, by simp [escape, quotationMark], by simp⟩
    have hu : letter ≠ 0x75 := by rintro rfl; exact u_not_escape _ h
    rw [readChar, ite_eq_left (by rfl)]
    rw [List.cons_append, List.tail_cons, List.cons_append, readEscape, ite_eq_right hu,
      escapes_lookup.2 h]
    rfl
  | @unicode digits h =>
    refine ⟨?_, by simp [escape, quotationMark], by simp⟩
    rw [readChar, ite_eq_left (by rfl)]
    simp [readEscape, readUnit_append h]

theorem readChars_eq_some {fuel : Nat} {s rest : Bytes} {chars : List Char}
    (h : readChars fuel s = some (chars, rest)) :
    ∃ text space, IsChars text chars ∧ ws space ∧ s = text ++ [quotationMark] ++ space ++ rest := by
  induction fuel generalizing s chars with
  | zero => cases h
  | succ fuel ih =>
    rw [readChars] at h
    split at h
    · next hhead =>
      cases s with
      | nil => cases hhead
      | cons b s =>
        cases hhead; cases h
        obtain ⟨space, hspace, e⟩ := skipSpace_eq s
        exact ⟨[], space, .nil, hspace, by simp [← e]⟩
    · obtain ⟨⟨char, rest₁⟩, hchar, hmap⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨⟨chars, rest₂⟩, hchars, e⟩ := Option.map_eq_some_iff.1 hmap
      cases e
      obtain ⟨text, htext, rfl, -⟩ := readChar_eq_some hchar
      obtain ⟨text', space, htext', hspace, rfl⟩ := ih hchars
      exact ⟨_, space, .cons htext htext', hspace, by simp⟩

theorem readChars_append {fuel : Nat} {text rest : Bytes} {chars : List Char} (h : IsChars text chars)
    (enough : text.length < fuel) :
    readChars fuel (text ++ quotationMark :: rest) = some (chars, skipSpace rest) := by
  induction h generalizing fuel with
  | nil =>
    obtain ⟨fuel, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by simp at enough; omega⟩
    rw [readChars, ite_eq_left (by rfl)]; rfl
  | @cons first tail char chars hchar _ ih =>
    obtain ⟨fuel, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by omega⟩
    obtain ⟨hread, hquote, hne⟩ := readChar_append (rest := tail ++ quotationMark :: rest) hchar
    have := List.length_pos_iff.2 hne
    rw [readChars, List.append_assoc, ite_eq_right hquote, hread, Option.bind_some]
    dsimp only
    rw [ih (by simp at enough; omega)]
    rfl

/-- With `strict`, both halves of each surrogate pair in a string are there. -/
def ReadableString (strict : Bool) (chars : List Char) : Prop :=
  strict = true → characters chars ≠ none

theorem readString_eq_some {strict : Bool} {s rest : Bytes} {chars : List Char}
    (h : readString strict s = some (chars, rest)) :
    ∃ text space, IsString (quotationMark :: text) chars ∧ ws space ∧ s = text ++ space ++ rest ∧
      ReadableString strict chars := by
  rw [readString, Option.filter_eq_some_iff] at h
  obtain ⟨h, hstrict⟩ := h
  obtain ⟨text, space, htext, hspace, rfl⟩ := readChars_eq_some h
  refine ⟨text ++ [quotationMark], space, by simpa using IsString.mk htext, hspace, rfl, ?_⟩
  rintro rfl
  simpa [Option.isSome_iff_ne_none] using hstrict

theorem readString_append {strict : Bool} {text rest : Bytes} {chars : List Char}
    (h : IsString text chars) (readable : ReadableString strict chars) :
    ∃ text', text = quotationMark :: text' ∧
      readString strict (text' ++ rest) = some (chars, skipSpace rest) := by
  obtain ⟨h⟩ := h
  refine ⟨_ ++ [quotationMark], by simp; rfl, ?_⟩
  rw [readString, List.append_assoc, List.singleton_append, readChars_append h (by simp; omega),
    Option.filter_some, ite_eq_left]
  cases strict with
  | false => rfl
  | true => simpa [Option.isSome_iff_ne_none] using readable rfl

end Wandler.Rfc8259
