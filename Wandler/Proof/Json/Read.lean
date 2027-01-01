/-
The Go functions that read the parts of a JSON text compute those of `Wandler/Json/Read.lean`: white
space, numbers and strings. Each theorem says that the function returns what the Lean one does, and
false where that one has no result.
-/
module

public import Wandler.Json.ReadSteps
public import Wandler.Proof.Json.Access
public import Wandler.Proof.Json.Utf8

@[expose] public section

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.json.Assumptions]

namespace github_com.iasakura.wandler.json

open github_com.mit_pdos.perennial.goose.model.strings (wp_string_len)

open Rfc3629

/-- The two cases of `lo <= b && b <= hi`, for the join of both. -/
local macro "byte_range" : tactic => `(tactic| (
  wp_if_destruct
  · iframe
    ipureintro
    exact congrArg _ (decide_eq_decide.2 (by constructor <;> intro <;> word))
  · iframe
    ipureintro
    exact congrArg _ (_root_.decide_eq_false (by word)).symm))

/-! ## White space and literals -/

theorem wp_isSpace (b : w8) :
    {{ (True : IProp GF) }} (App (Val (@! isSpace)) (Val #b))
    {{ RET #(Rfc8259.isSpace b); (True : IProp GF) }} := by
  wp_start
  generalize Hr : Rfc8259.isSpace b = r
  rw [Rfc8259.isSpace, show (0x20 : Byte) = W8 32 from rfl, show (0x0A : Byte) = W8 10 from rfl,
    show (0x09 : Byte) = W8 9 from rfl, show (0x0D : Byte) = W8 13 from rfl] at Hr
  wp_auto
  by_cases h1 : b = W8 32
  · rw [decide_true_of h1] at Hr ⊢
    wp_auto
    subst Hr
    simp only [Bool.true_or]
    iapply HΦ; itrivial
  rw [decide_false_of h1] at Hr ⊢
  wp_auto
  by_cases h2 : b = W8 10
  · rw [decide_true_of h2] at Hr ⊢
    wp_auto
    subst Hr
    simp only [Bool.true_or, Bool.or_true]
    iapply HΦ; itrivial
  rw [decide_false_of h2] at Hr ⊢
  wp_auto
  by_cases h3 : b = W8 9
  · rw [decide_true_of h3] at Hr ⊢
    wp_auto
    subst Hr
    simp only [Bool.true_or, Bool.or_true]
    iapply HΦ; itrivial
  rw [decide_false_of h3] at Hr ⊢
  wp_auto
  have Hr : decide (b = W8 13) = r := by rw [← Hr]; simp
  subst Hr
  iapply HΦ; itrivial

theorem wp_skipSpace (s : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! skipSpace)) (Val #s))
    {{ RET #(Rfc8259.skipSpace s); (True : IProp GF) }} := by
  wp_start
  wp_auto
  ihave HI : (∃ (rest : GoString), "s" ∷ s_ptr ↦ rest ∗
      "%Hrest" ∷ ⌜Rfc8259.skipSpace s = Rfc8259.skipSpace rest⌝ : IProp GF) $$ [s]
  · iexists s
    iframe
    ipureintro; rfl
  wp_for HI
  cases rest with
  | nil =>
    rw [decide_true_of rfl]
    wp_auto
    rw [loop_false]
    wp_auto
    rw [Hrest, show Rfc8259.skipSpace [] = [] from rfl]
    iapply HΦ; itrivial
  | cons b rest =>
  rw [decide_false_of (by simp)]
  wp_auto
  wp_apply wp_isSpace
  cases Hb : Rfc8259.isSpace b with
  | false =>
    rw [loop_false]
    wp_auto
    rw [Hrest, Rfc8259.skipSpace_cons Hb]
    iapply HΦ; itrivial
  | true =>
    rw [loop_true]
    wp_auto
    wp_apply wp_string_len as %Hl
    rw [slice_tail Hl]
    wp_auto
    wp_for_post
    iframe
    iexists rest
    iframe
    ipureintro
    rw [Hrest, Rfc8259.skipSpace, Rfc8259.skipSpace, List.dropWhile_cons, ite_eq_left Hb]

/-- `cutPrefix(s, prefix)` is what follows `prefix` in `s`. -/
theorem wp_cutPrefix (s start : GoString) :
    {{ (True : IProp GF) }} (App (App (Val (@! cutPrefix)) (Val #s)) (Val #start))
    {{ (rest : GoString) (ok : Bool), RET (PairV #rest #ok);
        ⌜if ok then s = start ++ rest else ¬ start <+: s⌝ }} := by
  wp_start
  wp_auto
  wp_apply wp_string_len as %Hl
  wp_apply wp_string_len as %Hl'
  by_cases Hlt : s.length < start.length
  · rw [decide_true_of (by word)]
    wp_auto
    iapply HΦ $$ %([] : GoString) %false
    ipureintro
    rw [ite_eq_right (by decide)]
    intro h
    have := h.length_le
    omega
  rw [decide_false_of (by word)]
  wp_auto
  obtain ⟨first, rest, rfl, Hfirst⟩ : ∃ first rest : GoString,
      s = first ++ rest ∧ start.length = first.length :=
    ⟨s.take start.length, s.drop start.length, by simp, by rw [List.length_take]; omega⟩
  rw [slice_to Hl' Hfirst]
  wp_auto
  by_cases h : first = start
  · subst h
    rw [decide_true_of rfl]
    wp_auto
    wp_apply wp_string_len as -
    rw [slice_from Hl']
    wp_auto
    iapply HΦ $$ %rest %true
    ipureintro
    rfl
  · rw [decide_false_of h]
    wp_auto
    iapply HΦ $$ %([] : GoString) %false
    ipureintro
    rw [ite_eq_right (by decide)]
    intro h'
    have h' := List.prefix_iff_eq_take.1 h'
    rw [Hfirst, List.take_left] at h'
    exact h h'.symm

theorem wp_hexDigit (b : w8) :
    {{ (True : IProp GF) }} (App (Val (@! hexDigit)) (Val #b))
    {{ (digit : w64) (ok : Bool), RET (PairV #digit #ok);
        ⌜ok = Byte.isHex b ∧ (ok = true → uint.nat digit = Wandler.hexDigit b)⌝ }} := by
  wp_start
  wp_auto
  have Hdigit : ∀ b : Byte, 48 ≤ b.toNat ∧ b.toNat ≤ 57 →
      Byte.isHex b = true ∧ Wandler.hexDigit b = b.toNat - 48 := by decide +kernel
  have Hupper : ∀ b : Byte, 65 ≤ b.toNat ∧ b.toNat ≤ 70 →
      Byte.isHex b = true ∧ Wandler.hexDigit b = b.toNat - 55 := by decide +kernel
  have Hlower : ∀ b : Byte, 97 ≤ b.toNat ∧ b.toNat ≤ 102 →
      Byte.isHex b = true ∧ Wandler.hexDigit b = b.toNat - 87 := by decide +kernel
  have Hother : ∀ b : Byte, ¬ (48 ≤ b.toNat ∧ b.toNat ≤ 57) → ¬ (65 ≤ b.toNat ∧ b.toNat ≤ 70) →
      ¬ (97 ≤ b.toNat ∧ b.toNat ≤ 102) → Byte.isHex b = false := by decide +kernel
  wp_join (v := #(decide (48 ≤ b.toNat ∧ b.toNat ≤ 57))) at
    (if: #(decide (uint.Z (W8 48) ≤ uint.Z b)) then _ else #false) with [b]
  · byte_range
  wp_if_destruct
  · iapply HΦ $$ %_ %true; ipureintro
    obtain ⟨h, h'⟩ := Hdigit b ‹_›
    exact ⟨h.symm, fun _ => by rw [h']; word⟩
  wp_join (v := #(decide (65 ≤ b.toNat ∧ b.toNat ≤ 70))) at
    (if: #(decide (uint.Z (W8 65) ≤ uint.Z b)) then _ else #false) with [b]
  · byte_range
  wp_if_destruct
  · iapply HΦ $$ %_ %true; ipureintro
    obtain ⟨h, h'⟩ := Hupper b ‹_›
    exact ⟨h.symm, fun _ => by rw [h']; word⟩
  wp_join (v := #(decide (97 ≤ b.toNat ∧ b.toNat ≤ 102))) at
    (if: #(decide (uint.Z (W8 97) ≤ uint.Z b)) then _ else #false) with [b]
  · byte_range
  wp_if_destruct
  · iapply HΦ $$ %_ %true; ipureintro
    obtain ⟨h, h'⟩ := Hlower b ‹_›
    exact ⟨h.symm, fun _ => by rw [h']; word⟩
  iapply HΦ $$ %_ %false; ipureintro
  exact ⟨(Hother b ‹_› ‹_› ‹_›).symm, nofun⟩

/-- `readUnit` reads four hexadecimal digits. -/
theorem wp_readUnit (s : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! readUnit)) (Val #s))
    {{ (unit : w64) (rest : GoString) (ok : Bool), RET (PairV (PairV #unit #rest) #ok);
        ⌜Rfc8259.readUnit s = if ok then some (uint.nat unit, rest) else none⌝ }} := by
  wp_start
  wp_auto
  wp_apply wp_string_len as %Hl
  by_cases Hshort : s.length < 4
  · rw [decide_true_of (by word)]
    wp_auto
    iapply HΦ $$ %_ %_ %false
    ipureintro
    rw [Rfc8259.readUnit, ite_eq_right (by omega)]
    rfl
  rw [decide_false_of (by word)]
  wp_auto
  obtain ⟨digits, rest, rfl, Hdigits⟩ :
      ∃ digits rest : GoString, s = digits ++ rest ∧ digits.length = 4 :=
    ⟨s.take 4, s.drop 4, by simp, by rw [List.length_take]; omega⟩
  have Hread : Rfc8259.readUnit (digits ++ rest) =
      if digits.all Byte.isHex then some (Wandler.hexadecimal digits, rest) else none := by
    have take : (digits ++ rest).take 4 = digits := by rw [← Hdigits, List.take_left]
    have drop : (digits ++ rest).drop 4 = rest := by rw [← Hdigits, List.drop_left]
    rw [Rfc8259.readUnit, take, drop]
    simp [Hdigits]
  ihave HI : (∃ (pre post : GoString) (unit : w64), "i" ∷ i_ptr ↦ W64 (pre.length : Int) ∗
      "unit" ∷ unit_ptr ↦ unit ∗ "%Hsplit" ∷ ⌜digits = pre ++ post⌝ ∗
      "%Hpre" ∷ ⌜pre.all Byte.isHex = true⌝ ∗
      "%Hunit" ∷ ⌜uint.nat unit = Wandler.hexadecimal pre ∧ uint.nat unit < 16 ^ pre.length⌝ :
      IProp GF) $$ [i unit]
  · iexists [], digits, W64 0
    iframe
    ipureintro; simp [Wandler.hexadecimal]
  wp_for HI
  subst Hsplit
  have Hlen : pre.length + post.length = 4 := by simpa using Hdigits
  cases post with
  | nil =>
    rw [List.append_nil] at *
    rw [loop_off (by word)]
    wp_auto
    wp_apply wp_string_len as -
    have Hdrop : (pre ++ rest).drop 4 = rest := by rw [← Hdigits, List.drop_left]
    rw [ite_eq_left (by clear Hread Hdrop; word), Hdrop,
      List.take_of_length_le (by simp only [List.length_append] at Hl ⊢; clear Hread; word)]
    wp_auto
    iapply HΦ $$ %_ %_ %true
    ipureintro
    rw [Hread, ite_eq_left Hpre, Hunit.1]; rfl
  | cons b post =>
    have Hshort' : pre.length < 4 := by simp at Hlen; omega
    rw [loop_on (by word)]
    wp_auto
    rw [byte_at_word (k := pre.length) (b := b) (by clear Hread Hl; word) (by simp)]
    wp_auto
    wp_apply wp_hexDigit as %digit %ok %Hdigit
    obtain ⟨Hok, Hdigit⟩ := Hdigit
    cases ok with
    | false =>
      wp_auto
      wp_for_post
      iapply HΦ $$ %_ %_ %false
      ipureintro
      rw [Hread, ite_eq_right (by simp [← Hok])]
      rfl
    | true =>
    have Hdigit := Hdigit rfl
    have Hdigit' : Wandler.hexDigit b < 16 :=
      (by decide +kernel : ∀ b : Wandler.Byte, Byte.isHex b = true → Wandler.hexDigit b < 16) b Hok.symm
    wp_auto
    wp_for_post
    iframe
    iexists pre ++ [b], post, _
    rw [next_index]
    iframe
    ipureintro
    have Hbound : 16 ^ pre.length ≤ 16 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
    have Hvalue : uint.nat (unit * W64 16 + digit) = 16 * uint.nat unit + Wandler.hexDigit b := by
      rw [← Hdigit]
      have := Hunit.2
      clear Hl Hread Hunit
      word
    refine ⟨by simp, by simp [← Hok] at Hpre ⊢; exact Hpre, ?_, ?_⟩
    · rw [hexadecimal_snoc, ← Hunit.1, Hvalue]
    · rw [Hvalue, List.length_append, List.length_singleton, Nat.pow_succ]
      have := Hunit.2
      omega

/-- The character that a letter after a reverse solidus stands for. -/
theorem wp_escapedCharacter (letter : w8) :
    {{ (True : IProp GF) }} (App (Val (@! escapedCharacter)) (Val #letter))
    {{ (character : w64) (ok : Bool), RET (PairV #character #ok);
        ⌜Rfc8259.escapes.lookup letter = if ok then some (uint.nat character) else none⌝ }} := by
  wp_start
  wp_auto
  have find (b : w8) (character : Nat) (h : (b, character) ∈ Rfc8259.escapes) :=
    Rfc8259.escapes_lookup.2 h
  by_cases h1 : letter = W8 34
  · subst h1
    rw [decide_true_of rfl]
    wp_auto
    iapply HΦ $$ %_ %true; ipureintro; rfl
  rw [decide_false_of h1]
  wp_auto
  by_cases h2 : letter = W8 92
  · subst h2
    rw [decide_true_of rfl]
    wp_auto
    iapply HΦ $$ %_ %true; ipureintro; rfl
  rw [decide_false_of h2]
  wp_auto
  by_cases h3 : letter = W8 47
  · subst h3
    rw [decide_true_of rfl]
    wp_auto
    iapply HΦ $$ %_ %true; ipureintro; rfl
  rw [decide_false_of h3]
  wp_auto
  by_cases h4 : letter = W8 98
  · subst h4
    rw [decide_true_of rfl]
    wp_auto
    iapply HΦ $$ %_ %true; ipureintro; rfl
  rw [decide_false_of h4]
  wp_auto
  by_cases h5 : letter = W8 102
  · subst h5
    rw [decide_true_of rfl]
    wp_auto
    iapply HΦ $$ %_ %true; ipureintro; rfl
  rw [decide_false_of h5]
  wp_auto
  by_cases h6 : letter = W8 110
  · subst h6
    rw [decide_true_of rfl]
    wp_auto
    iapply HΦ $$ %_ %true; ipureintro; rfl
  rw [decide_false_of h6]
  wp_auto
  by_cases h7 : letter = W8 114
  · subst h7
    rw [decide_true_of rfl]
    wp_auto
    iapply HΦ $$ %_ %true; ipureintro; rfl
  rw [decide_false_of h7]
  wp_auto
  by_cases h8 : letter = W8 116
  · subst h8
    rw [decide_true_of rfl]
    wp_auto
    iapply HΦ $$ %_ %true; ipureintro; rfl
  rw [decide_false_of h8]
  wp_auto
  iapply HΦ $$ %_ %false
  ipureintro
  rw [ite_eq_right (by decide), List.lookup_eq_none_iff]
  intro pair hpair
  simp only [Rfc8259.escapes, List.mem_cons, List.not_mem_nil, or_false] at hpair
  rcases hpair with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simpa using by assumption

/-- `readEscape` reads an escape, and both escapes of a surrogate pair. -/
theorem wp_readEscape (s : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! readEscape)) (Val #s))
    {{ (character : w64) (rest : GoString) (ok : Bool), RET (PairV (PairV #character #rest) #ok);
        ⌜Rfc8259.escapeAt s = if ok then some (uint.nat character, rest) else none⌝ }} := by
  wp_start
  wp_auto
  cases s with
  | nil =>
    rw [decide_true_of rfl]
    wp_auto
    iapply HΦ $$ %_ %_ %false
    ipureintro; rfl
  | cons letter s =>
  rw [decide_false_of (by simp)]
  wp_auto
  by_cases hu : letter = W8 117
  rotate_left
  · rw [decide_false_of hu]
    wp_auto
    wp_apply wp_escapedCharacter as %character %ok %Hletter
    wp_apply wp_string_len as %Hl
    rw [slice_tail Hl]
    wp_auto
    iapply HΦ $$ %character %s %ok
    ipureintro
    rw [Rfc8259.escapeAt_letter hu, Hletter]
    cases ok <;> rfl
  subst hu
  rw [decide_true_of rfl]
  wp_auto
  wp_apply wp_string_len as %Hl
  rw [slice_tail Hl]
  wp_auto
  wp_apply wp_readUnit as %unit %rest %ok %Hunit
  have Hescape : Rfc8259.escapeAt (W8 117 :: s) = _ := Rfc8259.escapeAt_unit s
  rw [Hunit] at Hescape
  cases ok with
  | false =>
    wp_auto
    iapply HΦ $$ %_ %_ %false
    ipureintro; exact Hescape
  | true =>
  replace Hescape : Rfc8259.escapeAt (W8 117 :: s) = Rfc8259.pairAt (uint.nat unit) rest := Hescape
  wp_auto
  by_cases h1 : uint.nat unit < 0xD800
  · rw [decide_true_of (by clear Hescape Hunit; word)]
    wp_auto
    iapply HΦ $$ %_ %_ %true
    ipureintro; rw [Hescape, Rfc8259.pairAt_single (.inl h1)]; rfl
  rw [decide_false_of (by clear Hescape Hunit; word)]
  wp_auto
  by_cases h2 : 0xDFFF < uint.nat unit
  · rw [decide_true_of (by clear Hescape Hunit; word)]
    wp_auto
    iapply HΦ $$ %_ %_ %true
    ipureintro; rw [Hescape, Rfc8259.pairAt_single (.inr h2)]; rfl
  rw [decide_false_of (by clear Hescape Hunit; word)]
  wp_auto
  have hhalf := not_or.2 ⟨h1, h2⟩
  by_cases h3 : 0xDBFF < uint.nat unit
  · rw [decide_true_of (by clear Hescape Hunit; word)]
    wp_auto
    iapply HΦ $$ %_ %_ %false
    ipureintro; rw [Hescape, Rfc8259.pairAt_none hhalf (.inl h3)]; rfl
  rw [decide_false_of (by clear Hescape Hunit; word)]
  wp_auto
  wp_apply wp_string_len as %Hrest
  rcases rest with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · rw [decide_true_of (by decide)]
    wp_auto
    iapply HΦ $$ %_ %_ %false
    ipureintro; rw [Hescape, Rfc8259.pairAt_none hhalf (.inr (by simp))]; rfl
  · rw [decide_true_of (by show (1 : Int) < 2; decide)]
    wp_auto
    iapply HΦ $$ %_ %_ %false
    ipureintro; rw [Hescape, Rfc8259.pairAt_none hhalf (.inr (by simp))]; rfl
  rw [decide_false_of (by simp only [List.length_cons] at Hrest ⊢; clear Hescape Hunit; word)]
  wp_auto
  by_cases ha : a = W8 92
  rotate_left
  · rw [decide_false_of ha]
    wp_auto
    iapply HΦ $$ %_ %_ %false
    ipureintro
    rw [Hescape, Rfc8259.pairAt_none hhalf (.inr fun h => ha (by simpa using congrArg List.head? h))]; rfl
  subst ha
  rw [decide_true_of rfl]
  wp_auto
  by_cases hb : b = W8 117
  rotate_left
  · rw [decide_false_of hb]
    wp_auto
    iapply HΦ $$ %_ %_ %false
    ipureintro
    rw [Hescape, Rfc8259.pairAt_none hhalf
      (.inr fun h => hb (by simpa using congrArg (List.head? ∘ List.tail) h))]; rfl
  subst hb
  rw [decide_true_of rfl]
  wp_auto
  replace Hescape := Hescape.trans (Rfc8259.pairAt_pair hhalf h3 rest)
  wp_apply wp_string_len as -
  have hdrop : (W8 92 :: W8 117 :: rest).drop 2 = rest := rfl
  rw [ite_eq_left (by simp only [List.length_cons] at Hrest ⊢; clear Hescape Hunit; word), hdrop,
    List.take_of_length_le (by simp only [List.length_cons] at Hrest ⊢; clear Hescape Hunit; word)]
  wp_auto
  wp_apply wp_readUnit as %low %rest' %ok %Hlow
  rw [Hlow] at Hescape
  cases ok with
  | false =>
    wp_auto
    iapply HΦ $$ %_ %_ %false
    ipureintro; exact Hescape
  | true =>
  replace Hescape : Rfc8259.escapeAt (W8 117 :: s) =
    if uint.nat low < 0xDC00 ∨ 0xDFFF < uint.nat low then none
    else some (0x10000 + (uint.nat unit - 0xD800) * 2 ^ 10 + (uint.nat low - 0xDC00), rest') := Hescape
  wp_auto
  by_cases h4 : uint.nat low < 0xDC00
  · rw [decide_true_of (by clear Hescape Hunit Hlow; word)]
    wp_auto
    iapply HΦ $$ %_ %_ %false
    ipureintro; rw [Hescape, ite_eq_left (.inl h4)]; rfl
  rw [decide_false_of (by clear Hescape Hunit Hlow; word)]
  wp_auto
  by_cases h5 : 0xDFFF < uint.nat low
  · rw [decide_true_of (by clear Hescape Hunit Hlow; word)]
    wp_auto
    iapply HΦ $$ %_ %_ %false
    ipureintro; rw [Hescape, ite_eq_left (.inr h5)]; rfl
  rw [decide_false_of (by clear Hescape Hunit Hlow; word)]
  wp_auto
  iapply HΦ $$ %_ %_ %true
  ipureintro
  rw [Hescape, ite_eq_right (not_or.2 ⟨h4, h5⟩), ite_eq_left rfl]
  have hvalue : uint.nat (W64 65536 + (unit - W64 55296) * W64 1024 + (low - W64 56320)) =
      0x10000 + (uint.nat unit - 0xD800) * 2 ^ 10 + (uint.nat low - 0xDC00) := by
    clear Hescape Hunit Hlow
    word
  rw [← hvalue]

omit [GooseSemantics] [GooseInterp] in
/-- `s[:j]`, where `s` is `a ++ c` and `j` is where `c` starts, if only `a` is known to be short. -/
theorem slice_to_short {a c : GoString} {e : Expr} (h : a.length < 2 ^ 63) :
    (if 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (W64 (a.length : Int)) ∧
        sint.Z (W64 (a.length : Int)) ≤ ((a ++ c).length : Int) then
      Val #(((a ++ c).drop 0).take (sint.nat (W64 (a.length : Int)) - 0)) else e) = Val #a := by
  have hs : sint.Z (W64 (a.length : Int)) = (a.length : Int) := by word
  rw [ite_eq_left ⟨by decide, by rw [hs]; word, by rw [hs, List.length_append]; omega⟩,
    show sint.nat (W64 (a.length : Int)) = a.length by word, List.drop_zero, Nat.sub_zero,
    List.take_left]

/-- `readEscaped(start, s)` is `readString(s)` with `start` before the text. -/
theorem wp_readEscaped (start s : GoString) :
    {{ (True : IProp GF) }} (App (App (Val (@! readEscaped)) (Val #start)) (Val #s))
    {{ (text rest : GoString) (ok : Bool), RET (PairV (PairV #text #rest) #ok);
        ⌜(Rfc8259.stringAt s).map (fun (text, rest) => (start ++ text, rest)) =
          if ok then some (text, rest) else none⌝ }} := by
  wp_start
  wp_auto
  wp_apply wp_string_to_bytes as %out ⟨Hout, Hcap⟩
  let prepend (done : GoString) : GoString × GoString → GoString × GoString :=
    fun (text, rest) => (done ++ text, rest)
  ihave HI : (∃ (post done : GoString) (out : GoSlice), "s" ∷ s_ptr ↦ post ∗
      "text" ∷ text_ptr ↦ out ∗ "Hout" ∷ out ↦* done ∗
      "Hcap" ∷ ownSliceCap w8 out (DFrac.own 1) ∗
      "%Hread" ∷ ⌜(Rfc8259.stringAt s).map (prepend start) =
        (Rfc8259.stringAt post).map (prepend done)⌝ : IProp GF) $$ [s text Hout Hcap]
  · iexists s, start, out
    iframe
    ipureintro; rfl
  wp_for HI
  cases post with
  | nil =>
    rw [decide_true_of rfl, Bool.not_true, loop_false]
    wp_auto
    iapply HΦ $$ %_ %_ %false
    ipureintro; rw [Hread]; rfl
  | cons b post =>
  rw [decide_false_of (List.cons_ne_nil b post), Bool.not_false, loop_true]
  wp_auto
  by_cases hquote : b = W8 34
  · subst hquote
    rw [decide_true_of rfl]
    wp_auto
    wp_apply wp_bytes_to_string $$ Hout as -
    wp_apply wp_string_len as %Hl
    rw [slice_tail Hl]
    wp_auto
    wp_apply wp_skipSpace
    wp_for_post
    iapply HΦ $$ %_ %_ %true
    ipureintro
    rw [Hread, show Rfc8259.stringAt (W8 34 :: post) = _ from Rfc8259.stringAt_quote post]
    simp [prepend]
  rw [decide_false_of hquote]
  wp_auto
  by_cases hescape : b = W8 92
  · subst hescape
    rw [decide_true_of rfl]
    wp_auto
    wp_apply wp_string_len as %Hl
    rw [slice_tail Hl]
    wp_auto
    wp_apply wp_readEscape as %character %rest %ok %Hescape
    rw [show Rfc8259.stringAt (W8 92 :: post) = _ from Rfc8259.stringAt_escape post, Hescape] at Hread
    cases ok with
    | false =>
      wp_auto
      wp_for_post
      iapply HΦ $$ %_ %_ %false
      ipureintro; exact Hread
    | true =>
    wp_auto
    wp_apply wp_appendCharacter _ _ _ (Rfc8259.escapeAt_lt (by rw [Hescape]; rfl)) $$ [$Hout $Hcap]
      as %out' ⟨Hout, Hcap⟩
    wp_for_post
    iframe
    iexists rest, done ++ utf8 (uint.nat character), out'
    iframe
    ipureintro
    rw [Hread, ite_eq_left rfl, Option.bind_some, Option.map_map]
    congr 1
    funext ⟨text, rest⟩
    simp [prepend]
  rw [decide_false_of hescape]
  wp_auto
  wp_apply wp_characterSize
  have Hnext : Rfc8259.stringAt (b :: post) = _ := Rfc8259.stringAt_unescaped hquote hescape
  have Hsize := Rfc8259.characterSize_le (b :: post)
  rw [Hnext] at Hread
  by_cases hcontrol : b.toNat < 0x20
  · rw [byte_lt b (W8 32) hcontrol]
    wp_auto
    wp_for_post
    iapply HΦ $$ %_ %_ %false
    ipureintro
    rw [Hread, ite_eq_left (.inr hcontrol)]; rfl
  rw [byte_not_lt b (W8 32) hcontrol]
  wp_auto
  generalize Rfc3629.characterSize (b :: post) = size at *
  by_cases hzero : size = 0
  · subst hzero
    rw [decide_true_of (show W64 ((0 : Nat) : Int) = W64 0 from rfl)]
    wp_auto
    wp_for_post
    iapply HΦ $$ %_ %_ %false
    ipureintro
    rw [Hread, ite_eq_left (.inl rfl)]; rfl
  rw [decide_false_of (by clear Hread Hnext; word)]
  wp_auto
  rw [ite_eq_right (not_or.2 ⟨hzero, hcontrol⟩), Option.map_map] at Hread
  generalize b :: post = s at *
  obtain ⟨first, rest, rfl, rfl⟩ : ∃ first rest : GoString, s = first ++ rest ∧ size = first.length :=
    ⟨s.take size, s.drop size, by simp, by rw [List.length_take]; omega⟩
  rw [List.take_left, List.drop_left] at Hread
  rw [slice_to_short (by omega)]
  wp_apply wp_string_to_bytes as %more ⟨Hmore, -⟩
  wp_apply wp_slice_append $$ [$Hout $Hcap $Hmore] as %out' ⟨Hout, Hcap, -⟩
  wp_apply wp_string_len as %Hl
  rw [slice_from Hl]
  wp_auto
  wp_for_post
  iframe
  iexists rest, done ++ first, out'
  iframe
  ipureintro
  rw [Hread]
  congr 1
  funext ⟨text, rest⟩
  simp [prepend]

/-- `readString` reads the characters of a string, and returns the text that they stand for. -/
theorem wp_readString (s : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! readString)) (Val #s))
    {{ (text rest : GoString) (ok : Bool), RET (PairV (PairV #text #rest) #ok);
        ⌜Rfc8259.stringAt s = if ok then some (text, rest) else none⌝ }} := by
  wp_start
  wp_auto
  wp_apply wp_string_len as %Hl
  let prepend (done : GoString) : GoString × GoString → GoString × GoString :=
    fun (text, rest) => (done ++ text, rest)
  ihave HI : (∃ (pre post : GoString), "i" ∷ i_ptr ↦ W64 (pre.length : Int) ∗
      "%Hsplit" ∷ ⌜s = pre ++ post⌝ ∗
      "%Hread" ∷ ⌜Rfc8259.stringAt s = (Rfc8259.stringAt post).map (prepend pre)⌝ : IProp GF)
      $$ [i]
  · iexists [], s
    iframe
    ipureintro
    exact ⟨rfl, by cases Rfc8259.stringAt s <;> rfl⟩
  wp_for HI
  subst Hsplit
  cases post with
  | nil =>
    rw [loop_off (not_index_lt pre)]
    wp_auto
    iapply HΦ $$ %_ %_ %false
    ipureintro; rw [Hread]; rfl
  | cons b post =>
  rw [loop_on (index_lt Hl)]
  wp_auto
  rw [byte_at Hl]
  wp_auto
  by_cases hquote : b = W8 34
  · subst hquote
    rw [decide_true_of rfl]
    wp_auto
    rw [slice_to Hl rfl]
    wp_auto
    wp_apply wp_string_len as -
    rw [slice_from_word (k := pre.length + 1) Hl
      (by simp only [List.length_append, List.length_cons] at Hl; clear Hread; word) (by simp)
      (r := post) (by rw [Nat.add_comm, List.drop_append]; simp)]
    wp_auto
    wp_apply wp_skipSpace
    wp_for_post
    iapply HΦ $$ %_ %_ %true
    ipureintro
    rw [Hread, show Rfc8259.stringAt (W8 34 :: post) = _ from Rfc8259.stringAt_quote post]
    simp [prepend]
  rw [decide_false_of hquote]
  wp_auto
  by_cases hescape : b = W8 92
  · subst hescape
    rw [decide_true_of rfl]
    wp_auto
    rw [slice_to Hl rfl]
    wp_auto
    wp_apply wp_string_len as -
    rw [slice_from Hl]
    wp_auto
    wp_apply wp_readEscaped as %text %rest %ok %Htext
    wp_for_post
    iapply HΦ $$ %_ %_ %_
    ipureintro
    exact Hread.trans Htext
  rw [decide_false_of hescape]
  wp_auto
  have Hnext : Rfc8259.stringAt (b :: post) = _ := Rfc8259.stringAt_unescaped hquote hescape
  have Hsize := Rfc8259.characterSize_le (b :: post)
  rw [Hnext] at Hread
  by_cases hcontrol : b.toNat < 0x20
  · rw [byte_lt b (W8 32) hcontrol]
    wp_auto
    wp_for_post
    iapply HΦ $$ %_ %_ %false
    ipureintro
    rw [Hread, ite_eq_left (.inr hcontrol)]; rfl
  rw [byte_not_lt b (W8 32) hcontrol]
  wp_auto
  by_cases hascii : b.toNat < 0x80
  · rw [byte_lt b (W8 128) hascii]
    wp_auto
    rw [next_index pre b]
    wp_for_post
    iframe
    iexists pre ++ [b], post
    iframe
    ipureintro
    refine ⟨by simp, ?_⟩
    rw [Hread, Rfc8259.characterSize_ascii hascii, ite_eq_right (not_or.2 ⟨by decide, hcontrol⟩),
      Option.map_map]
    congr 1
    funext ⟨text, rest⟩
    simp [prepend]
  rw [byte_not_lt b (W8 128) hascii]
  wp_auto
  wp_apply wp_string_len as -
  rw [slice_from Hl]
  wp_auto
  wp_apply wp_characterSize
  generalize Rfc3629.characterSize (b :: post) = size at *
  by_cases hzero : size = 0
  · subst hzero
    rw [decide_true_of (show W64 ((0 : Nat) : Int) = W64 0 from rfl)]
    wp_auto
    wp_for_post
    iapply HΦ $$ %_ %_ %false
    ipureintro
    rw [Hread, ite_eq_left (.inl rfl)]; rfl
  rw [decide_false_of (by clear Hread Hnext Hl; word)]
  wp_auto
  rw [ite_eq_right (not_or.2 ⟨hzero, hcontrol⟩), Option.map_map] at Hread
  generalize b :: post = s at *
  obtain ⟨first, rest, rfl, rfl⟩ : ∃ first rest : GoString, s = first ++ rest ∧ size = first.length :=
    ⟨s.take size, s.drop size, by simp, by rw [List.length_take]; omega⟩
  rw [List.take_left, List.drop_left] at Hread
  wp_for_post
  iframe
  iexists pre ++ first, rest
  rw [show W64 (pre.length : Int) + W64 (first.length : Int) = W64 ((pre ++ first).length : Int) by
    rw [List.length_append]; clear Hread Hnext Hl; word]
  iframe
  ipureintro
  refine ⟨by simp, ?_⟩
  rw [Hread]
  congr 1
  funext ⟨text, rest⟩
  simp [prepend]

end github_com.iasakura.wandler.json

end proof

end Perennial
