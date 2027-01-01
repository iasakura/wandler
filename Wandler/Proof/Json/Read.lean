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
  obtain ⟨digits, rest, rfl, Hdigits⟩ : ∃ digits rest : GoString, s = digits ++ rest ∧ digits.length = 4 :=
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

end github_com.iasakura.wandler.json

end proof

end Perennial
