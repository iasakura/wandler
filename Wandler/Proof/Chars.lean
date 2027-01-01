/-
The Go functions on bytes and byte strings compute the Lean ones (`Wandler/Http/Bytes.lean`).
-/
module

public import Wandler.Proof.Base

@[expose] public section

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

/-! ## Conditions

`decide_eq_true` and `decide_eq_false`, for rewriting whatever the instance is: some propositions have
two, and the one in the goal need not be the one that Lean finds. -/

theorem decide_true_of {P : Prop} {inst : Decidable P} (h : P) : @decide P inst = true :=
  _root_.decide_eq_true h

theorem decide_false_of {P : Prop} {inst : Decidable P} (h : ¬ P) : @decide P inst = false :=
  _root_.decide_eq_false h

/-! ## Loops over the bytes of a string

A loop with the index `i` has read `pre`, and `post` is left: the string is `pre ++ post`, and `i` is
the length of `pre`. -/

section loop
variable [GooseExts] [GoGlobalContext] [GoLocalContext] [GoSemanticsFunctions] [go.PreSemantics]

omit [GoLocalContext] [GoSemanticsFunctions] [go.PreSemantics] in
/-- A loop's condition that is known to be true. -/
theorem loop_true {A : Type _} (x y : A) : (if decide ((#true : val) = #true) then x else y) = x := by
  simp

/-- A loop's condition that is known to be false. -/
theorem loop_false {A : Type _} (x y z : A) :
    (if decide ((#false : val) = #true) then x
      else if decide ((#false : val) = #false) then y else z) = y := by
  simp [false_neq_true]

omit [GooseExts] [GoGlobalContext] [GoLocalContext] [GoSemanticsFunctions] [go.PreSemantics] in
theorem not_index_lt (pre : GoString) :
    ¬ uint.Z (W64 (pre.length : Int)) < uint.Z (W64 ((pre ++ []).length : Int)) := by simp

omit [GooseExts] [GoGlobalContext] [GoLocalContext] [GoSemanticsFunctions] [go.PreSemantics] in
theorem index_lt {pre post : GoString} {b : w8} (h : (pre ++ b :: post).length < 2 ^ 63) :
    uint.Z (W64 (pre.length : Int)) < uint.Z (W64 ((pre ++ b :: post).length : Int)) := by
  simp only [List.length_append, List.length_cons] at h ⊢
  word

theorem loop_end (pre : GoString) {A : Type _} (x y z : A) :
    (if decide ((#(decide (uint.Z (W64 (pre.length : Int)) <
        uint.Z (W64 ((pre ++ []).length : Int)))) : val) = #true) then x
      else if decide ((#(decide (uint.Z (W64 (pre.length : Int)) <
        uint.Z (W64 ((pre ++ []).length : Int)))) : val) = #false) then y else z) = y := by
  rw [decide_eq_false (not_index_lt pre), loop_false]

omit [GoLocalContext] [GoSemanticsFunctions] [go.PreSemantics] in
theorem loop_body {pre post : GoString} {b : w8} (h : (pre ++ b :: post).length < 2 ^ 63)
    {A : Type _} (x y : A) :
    (if decide ((#(decide (uint.Z (W64 (pre.length : Int)) <
        uint.Z (W64 ((pre ++ b :: post).length : Int)))) : val) = #true) then x else y) = x := by
  rw [decide_eq_true (index_lt h), loop_true]

omit [GooseExts] [GoGlobalContext] [GoLocalContext] [GoSemanticsFunctions] [go.PreSemantics] in
/-- When the condition has no call, `wp_for` leaves it as a proposition. -/
theorem loop_on {P : Prop} [Decidable P] (h : P) {A : Type _} (x y : A) :
    (if decide P then x else y) = x := by
  simp [h]

omit [GooseExts] [GoGlobalContext] [GoLocalContext] [GoSemanticsFunctions] [go.PreSemantics] in
theorem loop_off {P : Prop} [Decidable P] (h : ¬ P) {A : Type _} (x y z : A) :
    (if decide P then x else if decide P then y else z) = z := by
  simp [h]

omit [GoLocalContext] [GoSemanticsFunctions] [go.PreSemantics] in
/-- `s[i:j]`, where `s` is `a ++ (m ++ c)`, `i` is where `m` starts and `j` where it ends. -/
theorem slice_eq {a m c : GoString} {i j : Nat} {e : Expr} (h : (a ++ (m ++ c)).length < 2 ^ 63)
    (hi : i = a.length := by rfl) (hj : j = (a ++ m).length := by rfl) :
    (if 0 ≤ sint.Z (W64 (i : Int)) ∧ sint.Z (W64 (i : Int)) ≤ sint.Z (W64 (j : Int)) ∧
        sint.Z (W64 (j : Int)) ≤ ((a ++ (m ++ c)).length : Int) then
      Val #(((a ++ (m ++ c)).drop (sint.nat (W64 (i : Int)))).take
        (sint.nat (W64 (j : Int)) - sint.nat (W64 (i : Int))))
      else e) = Val #m := by
  subst hi hj
  simp only [List.length_append] at h ⊢
  have ha : sint.nat (W64 (a.length : Int)) = a.length := by word
  have hm : sint.nat (W64 ((a.length + m.length : Nat) : Int)) = a.length + m.length := by word
  rw [ite_eq_left (by refine ⟨?_, ?_, ?_⟩ <;> word), ha, hm, List.drop_left,
    show a.length + m.length - a.length = m.length by omega, List.take_left]

omit [GoLocalContext] [GoSemanticsFunctions] [go.PreSemantics] in
/-- `s[i:]`, for any `i`. -/
theorem slice_from_word {s r : GoString} {i : w64} {k : Nat} {e : Expr} (h : s.length < 2 ^ 63)
    (hi : sint.Z i = (k : Int)) (hk : k ≤ s.length) (hr : s.drop k = r) :
    (if 0 ≤ sint.Z i ∧ sint.Z i ≤ sint.Z (W64 (s.length : Int)) ∧
        sint.Z (W64 (s.length : Int)) ≤ (s.length : Int) then
      Val #((s.drop (sint.nat i)).take (sint.nat (W64 (s.length : Int)) - sint.nat i))
      else e) = Val #r := by
  have hs : sint.Z (W64 (s.length : Int)) = (s.length : Int) := by word
  rw [ite_eq_left (by omega), show sint.nat i = k by word, show sint.nat (W64 (s.length : Int)) =
    s.length by word, List.take_of_length_le (by simp), hr]

omit [GoLocalContext] [GoSemanticsFunctions] [go.PreSemantics] in
/-- `s[:j]`, where `s` is `a ++ c` and `j` is where `c` starts. -/
theorem slice_to {a c : GoString} {j : Nat} {e : Expr} (h : (a ++ c).length < 2 ^ 63)
    (hj : j = a.length := by rfl) :
    (if 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (W64 (j : Int)) ∧
        sint.Z (W64 (j : Int)) ≤ ((a ++ c).length : Int) then
      Val #(((a ++ c).drop 0).take (sint.nat (W64 (j : Int)) - 0)) else e) = Val #a :=
  slice_eq (a := []) (i := 0) h rfl hj

omit [GoLocalContext] [GoSemanticsFunctions] [go.PreSemantics] in
/-- `s[i:]`, where `s` is `a ++ c` and `i` is where `c` starts. -/
theorem slice_from {a c : GoString} {i : Nat} {e : Expr} (h : (a ++ c).length < 2 ^ 63)
    (hi : i = a.length := by rfl) :
    (if 0 ≤ sint.Z (W64 (i : Int)) ∧
        sint.Z (W64 (i : Int)) ≤ sint.Z (W64 ((a ++ c).length : Int)) ∧
        sint.Z (W64 ((a ++ c).length : Int)) ≤ ((a ++ c).length : Int) then
      Val #(((a ++ c).drop (sint.nat (W64 (i : Int)))).take
        (sint.nat (W64 ((a ++ c).length : Int)) - sint.nat (W64 (i : Int))))
      else e) = Val #c := by
  have := slice_eq (a := a) (m := c) (c := []) (i := i) (j := (a ++ c).length) (e := e)
    (by simpa using h) hi rfl
  simpa only [List.append_nil] using this

end loop

/-- `s[i]`, for any `i`. -/
theorem byte_at_word {s : GoString} {i : w64} {k : Nat} {b : w8} (hi : sint.Z i = (k : Int))
    (hb : s[k]? = some b) : (if 0 ≤ sint.Z i then s[sint.nat i]? else none) = some b := by
  rw [ite_eq_left (by omega), show sint.nat i = k by word, hb]

theorem byte_at {pre post : GoString} {b : w8} {i : Nat} (h : (pre ++ b :: post).length < 2 ^ 63)
    (hi : i = pre.length := by rfl) :
    (if 0 ≤ sint.Z (W64 (i : Int)) then
      (pre ++ b :: post)[sint.nat (W64 (i : Int))]? else none) = some b := by
  subst hi
  simp only [List.length_append, List.length_cons] at h
  rw [ite_eq_left (by word), show sint.nat (W64 (pre.length : Int)) = pre.length by word]
  simp

/-- What `trim` returns, given what its two loops passed. -/
theorem trim_eq {pre mid after : GoString} (hpre : pre.all Byte.isBlank)
    (hfirst : (mid ++ after).head?.any Byte.isBlank = false) (hafter : after.all Byte.isBlank)
    (hlast : mid.getLast?.any Byte.isBlank = false) :
    Bytes.trim (pre ++ (mid ++ after)) = mid := by
  have stop : ∀ l : GoString, l.head?.any Byte.isBlank = false → l.dropWhile Byte.isBlank = l := by
    intro l h
    cases l with
    | nil => rfl
    | cons b l => rw [List.dropWhile_cons_of_neg]; simpa using h
  rw [Bytes.trim, List.dropWhile_append_of_pos (by simpa using hpre), stop _ hfirst,
    List.reverse_append, List.dropWhile_append_of_pos (by simpa using hafter),
    stop _ (by rwa [List.head?_reverse]), List.reverse_reverse]

theorem next_index (pre : GoString) (b : w8) :
    W64 (pre.length : Int) + W64 1 = W64 ((pre ++ [b]).length : Int) := by
  simp only [List.length_append, List.length_cons, List.length_nil]
  word

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.Assumptions]

namespace github_com.iasakura.wandler

/-- The two cases of `lo <= b && b <= hi`, for the join of both. -/
local macro "byte_range" : tactic => `(tactic| (
  wp_if_destruct
  · iframe
    ipureintro
    exact congrArg _ (decide_eq_decide.2 (by constructor <;> intro <;> word))
  · iframe
    ipureintro
    exact congrArg _ (_root_.decide_eq_false (by word)).symm))

theorem wp_isBlank (b : w8) :
    {{ (True : IProp GF) }} (App (Val (@! isBlank)) (Val #b))
    {{ RET #(Byte.isBlank b); True }} := by
  wp_start
  generalize h : Byte.isBlank b = r
  wp_auto
  wp_if_destruct
  · obtain rfl : r = true := by rw [← h]; decide
    iapply HΦ; itrivial
  · obtain rfl : r = decide (b = W8 9) := by
      rw [← h, Byte.isBlank]
      exact (congrArg (· || _) (_root_.decide_eq_false Hif)).trans (Bool.false_or _)
    iapply HΦ; itrivial

theorem wp_toLower (b : w8) :
    {{ (True : IProp GF) }} (App (Val (@! toLower)) (Val #b))
    {{ RET #(Byte.toLower b); True }} := by
  wp_start
  generalize h : Byte.toLower b = r
  wp_auto
  wp_join (v := #(decide (65 ≤ b.toNat ∧ b.toNat ≤ 90))) at
    (if: #(decide (uint.Z (W8 65) ≤ uint.Z b)) then _ else #false) with [b]
  · byte_range
  have h : (if 65 ≤ b.toNat && b.toNat ≤ 90 then b + W8 32 else b) = r := h
  wp_if_destruct
  · rw [ite_eq_left (by simpa using Hif)] at h
    subst h
    iapply HΦ; itrivial
  · rw [ite_eq_right (by simpa using Hif)] at h
    subst h
    iapply HΦ; itrivial

theorem wp_isTokenByte (b : w8) :
    {{ (True : IProp GF) }} (App (Val (@! isTokenByte)) (Val #b))
    {{ RET #(Byte.isToken b); True }} := by
  wp_start
  generalize h : Byte.isToken b = r
  wp_auto
  wp_join (v := #(decide (48 ≤ b.toNat ∧ b.toNat ≤ 57))) at
    (if: #(decide (uint.Z (W8 48) ≤ uint.Z b)) then _ else #false) with [b]
  · byte_range
  wp_if_destruct
  · obtain rfl : r = true := by rw [← h]; simp [Byte.isToken, Byte.isDigit, Hif]
    iapply HΦ; itrivial
  wp_join (v := #(decide (65 ≤ b.toNat ∧ b.toNat ≤ 90))) at
    (if: #(decide (uint.Z (W8 65) ≤ uint.Z b)) then _ else #false) with [b]
  · byte_range
  wp_if_destruct
  · obtain rfl : r = true := by rw [← h]; simp [Byte.isToken, Byte.isAlpha, Hif]
    iapply HΦ; itrivial
  wp_join (v := #(decide (97 ≤ b.toNat ∧ b.toNat ≤ 122))) at
    (if: #(decide (uint.Z (W8 97) ≤ uint.Z b)) then _ else #false) with [b]
  · byte_range
  wp_if_destruct
  · obtain rfl : r = true := by rw [← h]; simp [Byte.isToken, Byte.isAlpha, Hif]
    iapply HΦ; itrivial
  have h : (ascii "!#$%&'*+-.^_`|~").contains b = r := by
    rw [← h, Byte.isToken, show Byte.isDigit b = false by simp [Byte.isDigit]; omega,
      show Byte.isAlpha b = false by simp [Byte.isAlpha]; omega]
    rfl
  repeat' wp_if_destruct
  case neg =>
    obtain rfl : r = false := by rw [← h]; simp only [ascii]; simp; simp_all
    iapply HΦ; itrivial
  all_goals
    obtain rfl : r = true := by rw [← h]; decide
    iapply HΦ; itrivial

theorem wp_isToken (s : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! isToken)) (Val #s))
    {{ RET #(decide (s ≠ []) && s.all Byte.isToken); True }} := by
  wp_start
  generalize Hr : (decide (s ≠ []) && s.all Byte.isToken) = r
  wp_auto
  ihave HI : (∃ (pre post : GoString), "i" ∷ i_ptr ↦ W64 (pre.length : Int) ∗
      "%Hs" ∷ ⌜s = pre ++ post⌝ ∗ "%Hpre" ∷ ⌜pre.all Byte.isToken⌝ : IProp GF) $$ [i]
  · iexists [], s
    iframe i
    ipureintro; simp
  wp_for HI
  subst Hs
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hl
  cases post with
  | nil =>
    rw [loop_end]
    wp_auto
    obtain rfl : (!decide (pre ++ [] = [])) = r := by rw [← Hr]; simp [Hpre]
    iapply HΦ; itrivial
  | cons b post =>
    rw [loop_body Hl]
    wp_auto
    rw [byte_at Hl]
    wp_auto
    wp_apply wp_isTokenByte
    cases Hb : Byte.isToken b
    · obtain rfl : false = r := by rw [← Hr]; simp [Hb]
      wp_auto
      wp_for_post
      iapply HΦ; itrivial
    · wp_auto
      wp_for_post
      iframe
      iexists pre ++ [b], post
      rw [next_index]
      iframe
      ipureintro
      simp_all

theorem wp_isDigit (b : w8) :
    {{ (True : IProp GF) }} (App (Val (@! isDigit)) (Val #b))
    {{ RET #(Byte.isDigit b); True }} := by
  wp_start
  generalize h : Byte.isDigit b = r
  wp_auto
  wp_if_destruct
  · obtain rfl : decide (uint.Z b ≤ uint.Z (W8 57)) = r := by
      rw [← h, Byte.isDigit, Bool.eq_iff_iff]; simp; word
    iapply HΦ; itrivial
  · obtain rfl : false = r := by
      rw [← h, Byte.isDigit, Bool.eq_iff_iff]; simp; word
    iapply HΦ; itrivial

theorem wp_isAlpha (b : w8) :
    {{ (True : IProp GF) }} (App (Val (@! isAlpha)) (Val #b))
    {{ RET #(Byte.isAlpha b); True }} := by
  wp_start
  generalize h : Byte.isAlpha b = r
  wp_auto
  wp_join (v := #(decide (65 ≤ b.toNat ∧ b.toNat ≤ 90))) at
    (if: #(decide (uint.Z (W8 65) ≤ uint.Z b)) then _ else #false) with [b]
  · byte_range
  wp_if_destruct
  · obtain rfl : true = r := by rw [← h]; simp [Byte.isAlpha, Hif]
    iapply HΦ; itrivial
  wp_if_destruct
  · obtain rfl : decide (uint.Z b ≤ uint.Z (W8 122)) = r := by
      rw [← h, Byte.isAlpha, Bool.eq_iff_iff]; simp; word
    iapply HΦ; itrivial
  · obtain rfl : false = r := by
      rw [← h, Byte.isAlpha, Bool.eq_iff_iff]; simp; word
    iapply HΦ; itrivial

theorem wp_isHex (b : w8) :
    {{ (True : IProp GF) }} (App (Val (@! isHex)) (Val #b))
    {{ RET #(Byte.isHex b); True }} := by
  wp_start
  generalize h : Byte.isHex b = r
  wp_auto
  wp_apply wp_isDigit
  cases hd : Byte.isDigit b with
  | true =>
    wp_auto
    obtain rfl : true = r := by rw [← h]; simp [Byte.isHex, hd]
    iapply HΦ; itrivial
  | false =>
  wp_auto
  wp_join (v := #(decide (65 ≤ b.toNat ∧ b.toNat ≤ 70))) at
    (if: #(decide (uint.Z (W8 65) ≤ uint.Z b)) then _ else #false) with [b]
  · byte_range
  wp_if_destruct
  · obtain rfl : true = r := by rw [← h]; simp [Byte.isHex, Hif]
    iapply HΦ; itrivial
  wp_if_destruct
  · obtain rfl : decide (uint.Z b ≤ uint.Z (W8 102)) = r := by
      rw [← h, Byte.isHex, hd, Bool.eq_iff_iff]; simp; word
    iapply HΦ; itrivial
  · obtain rfl : false = r := by
      rw [← h, Byte.isHex, hd, Bool.eq_iff_iff]; simp; word
    iapply HΦ; itrivial

theorem wp_isUnreserved (b : w8) :
    {{ (True : IProp GF) }} (App (Val (@! isUnreserved)) (Val #b))
    {{ RET #(Byte.isUnreserved b); True }} := by
  wp_start
  generalize h : Byte.isUnreserved b = r
  wp_auto
  wp_apply wp_isDigit
  cases hd : Byte.isDigit b with
  | true =>
    wp_auto
    obtain rfl : true = r := by rw [← h]; simp [Byte.isUnreserved, hd]
    iapply HΦ; itrivial
  | false =>
  wp_auto
  wp_apply wp_isAlpha
  cases ha : Byte.isAlpha b with
  | true =>
    wp_auto
    obtain rfl : true = r := by rw [← h]; simp [Byte.isUnreserved, ha]
    iapply HΦ; itrivial
  | false =>
  wp_auto
  have h : (ascii "-._~").contains b = r := by
    rw [← h, Byte.isUnreserved, hd, ha]; rfl
  repeat' wp_if_destruct
  case neg =>
    obtain rfl : r = false := by rw [← h]; simp only [ascii]; simp; simp_all
    iapply HΦ; itrivial
  all_goals
    obtain rfl : r = true := by rw [← h]; decide
    iapply HΦ; itrivial

theorem wp_isSubDelim (b : w8) :
    {{ (True : IProp GF) }} (App (Val (@! isSubDelim)) (Val #b))
    {{ RET #(Byte.isSubDelim b); True }} := by
  wp_start
  generalize h : Byte.isSubDelim b = r
  wp_auto
  have h : (ascii "!$&'()*+,;=").contains b = r := h
  repeat' wp_if_destruct
  case neg =>
    obtain rfl : r = false := by rw [← h]; simp only [ascii]; simp; simp_all
    iapply HΦ; itrivial
  all_goals
    obtain rfl : r = true := by rw [← h]; decide
    iapply HΦ; itrivial

theorem wp_isSchemeByte (b : w8) :
    {{ (True : IProp GF) }} (App (Val (@! isSchemeByte)) (Val #b))
    {{ RET #(Byte.isScheme b); True }} := by
  wp_start
  generalize h : Byte.isScheme b = r
  wp_auto
  wp_apply wp_isDigit
  cases hd : Byte.isDigit b with
  | true =>
    wp_auto
    obtain rfl : true = r := by rw [← h]; simp [Byte.isScheme, hd]
    iapply HΦ; itrivial
  | false =>
  wp_auto
  wp_apply wp_isAlpha
  cases ha : Byte.isAlpha b with
  | true =>
    wp_auto
    obtain rfl : true = r := by rw [← h]; simp [Byte.isScheme, ha]
    iapply HΦ; itrivial
  | false =>
  wp_auto
  have h : (ascii "+-.").contains b = r := by
    rw [← h, Byte.isScheme, hd, ha]; rfl
  repeat' wp_if_destruct
  case neg =>
    obtain rfl : r = false := by rw [← h]; simp only [ascii]; simp; simp_all
    iapply HΦ; itrivial
  all_goals
    obtain rfl : r = true := by rw [← h]; decide
    iapply HΦ; itrivial

theorem wp_hasByte (s : GoString) (b : w8) :
    {{ (True : IProp GF) }} (App (App (Val (@! hasByte)) (Val #s)) (Val #b))
    {{ RET #(s.contains b); True }} := by
  wp_start
  generalize Hr : s.contains b = r
  wp_auto
  ihave HI : (∃ (pre post : GoString), "i" ∷ i_ptr ↦ W64 (pre.length : Int) ∗
      "%Hs" ∷ ⌜s = pre ++ post⌝ ∗ "%Hpre" ∷ ⌜pre.contains b = false⌝ : IProp GF) $$ [i]
  · iexists [], s
    iframe i
    ipureintro; simp
  wp_for HI
  subst Hs
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hl
  cases post with
  | nil =>
    rw [loop_end]
    wp_auto
    obtain rfl : false = r := by rw [← Hr]; simpa using Hpre
    iapply HΦ; itrivial
  | cons c post =>
    rw [loop_body Hl]
    wp_auto
    rw [byte_at Hl]
    wp_auto
    wp_if_destruct
    · obtain rfl : true = r := by rw [← Hr]; simp [Hif]
      wp_for_post
      iapply HΦ; itrivial
    · wp_for_post
      iframe
      iexists pre ++ [c], post
      rw [next_index]
      iframe
      ipureintro
      have Hne : ¬ b = c := fun h => Hif h.symm
      simp_all

theorem wp_isDigits (s : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! isDigits)) (Val #s))
    {{ RET #(s.all Byte.isDigit); True }} := by
  wp_start
  generalize Hr : s.all Byte.isDigit = r
  wp_auto
  ihave HI : (∃ (pre post : GoString), "i" ∷ i_ptr ↦ W64 (pre.length : Int) ∗
      "%Hs" ∷ ⌜s = pre ++ post⌝ ∗ "%Hpre" ∷ ⌜pre.all Byte.isDigit⌝ : IProp GF) $$ [i]
  · iexists [], s
    iframe i
    ipureintro; simp
  wp_for HI
  subst Hs
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hl
  cases post with
  | nil =>
    rw [loop_end]
    wp_auto
    obtain rfl : true = r := by rw [← Hr]; simp [Hpre]
    iapply HΦ; itrivial
  | cons b post =>
    rw [loop_body Hl]
    wp_auto
    rw [byte_at Hl]
    wp_auto
    wp_apply wp_isDigit
    cases Hb : Byte.isDigit b
    · obtain rfl : false = r := by rw [← Hr]; simp [Hb]
      wp_auto
      wp_for_post
      iapply HΦ; itrivial
    · wp_auto
      wp_for_post
      iframe
      iexists pre ++ [b], post
      rw [next_index]
      iframe
      ipureintro
      simp_all

theorem wp_isFieldValue (s : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! isFieldValue)) (Val #s))
    {{ RET #(s.all Byte.isFieldValue); True }} := by
  wp_start
  generalize Hr : (s.all Byte.isFieldValue) = r
  wp_auto
  ihave HI : (∃ (pre post : GoString), "i" ∷ i_ptr ↦ W64 (pre.length : Int) ∗
      "%Hs" ∷ ⌜s = pre ++ post⌝ ∗ "%Hpre" ∷ ⌜pre.all Byte.isFieldValue⌝ : IProp GF) $$ [i]
  · iexists [], s
    iframe i
    ipureintro; simp
  wp_for HI
  subst Hs
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hl
  cases post with
  | nil =>
    rw [loop_end]
    wp_auto
    obtain rfl : true = r := by rw [← Hr]; simp [Hpre]
    iapply HΦ; itrivial
  | cons b post =>
    rw [loop_body Hl]
    wp_auto
    rw [byte_at Hl]
    wp_auto
    wp_join (v := #(!Byte.isFieldValue b)) at (if: _ then _ else #false) with [s i]
    · by_cases h9 : b = W8 9
      · subst h9
        rw [_root_.decide_eq_true rfl]
        wp_auto
        iframe; ipureintro; rfl
      have hb : Byte.isFieldValue b = (decide (32 ≤ b.toNat) && decide (b.toNat ≠ 127)) := by
        rw [Byte.isFieldValue, _root_.decide_eq_false (show ¬ b = 9 from h9),
          Bool.false_or]
      rw [_root_.decide_eq_false h9]
      wp_auto
      rw [byte_at Hl]
      wp_auto
      wp_if_destruct
      · iframe; ipureintro
        exact congrArg _ (by rw [hb, Bool.eq_iff_iff]; simp; word)
      · rw [byte_at Hl]
        wp_auto
        iframe; ipureintro
        refine congrArg _ ?_
        rw [hb, _root_.decide_eq_true (show 32 ≤ b.toNat by word)]
        simp only [Bool.true_and, ne_eq, _root_.decide_not, Bool.not_not]
        exact decide_eq_decide.2 (by constructor <;> intro <;> word)
    cases Hb : Byte.isFieldValue b
    · obtain rfl : false = r := by rw [← Hr]; simp [Hb]
      wp_auto
      wp_for_post
      iapply HΦ; itrivial
    · wp_auto
      wp_for_post
      iframe
      iexists pre ++ [b], post
      rw [next_index]
      iframe
      ipureintro
      simp_all

theorem wp_equalLower (s lower : GoString) :
    {{ (True : IProp GF) }} (App (App (Val (@! equalLower)) (Val #s)) (Val #lower))
    {{ RET #(decide (Bytes.toLower s = lower)); True }} := by
  wp_start
  generalize Hr : decide (Bytes.toLower s = lower) = r
  wp_auto
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hs
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hlower
  by_cases Hlen : ¬ s.length = lower.length
  · rw [_root_.decide_eq_false (show ¬ W64 (s.length : Int) = W64 (lower.length : Int) by word)]
    obtain rfl : false = r := by
      rw [← Hr]; symm; apply _root_.decide_eq_false
      rintro rfl; apply Hlen; simp [Bytes.toLower]
    wp_auto
    iapply HΦ; itrivial
  have Hlen := Decidable.not_not.1 Hlen
  rw [_root_.decide_eq_true (show W64 (s.length : Int) = W64 (lower.length : Int) by rw [Hlen])]
  wp_auto
  ihave HI : (∃ (pre post post' : GoString), "i" ∷ i_ptr ↦ W64 (pre.length : Int) ∗
      "%Hsplit" ∷ ⌜s = pre ++ post⌝ ∗ "%Hsplit'" ∷ ⌜lower = Bytes.toLower pre ++ post'⌝ :
      IProp GF) $$ [i]
  · iexists [], s, lower
    iframe i
    ipureintro; simp [Bytes.toLower]
  wp_for HI
  subst Hsplit Hsplit'
  have Hpost : post.length = post'.length := by simp [Bytes.toLower] at Hlen; exact Hlen
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %-
  cases post with
  | nil =>
    obtain rfl : post' = [] := List.length_eq_zero_iff.1 Hpost.symm
    rw [loop_end]
    wp_auto
    obtain rfl : true = r := by rw [← Hr]; simp
    iapply HΦ; itrivial
  | cons b post =>
    obtain ⟨b', post', rfl⟩ : ∃ b' p, post' = b' :: p := by
      cases post' with
      | nil => simp at Hpost
      | cons b' p => exact ⟨b', p, rfl⟩
    rw [loop_body Hs]
    wp_auto
    rw [byte_at Hs]
    wp_auto
    wp_apply wp_toLower
    rw [byte_at Hlower (by simp [Bytes.toLower])]
    wp_auto
    by_cases hb : Byte.toLower b = b'
    · subst hb
      rw [_root_.decide_eq_true rfl]
      wp_auto
      wp_for_post
      iframe
      iexists pre ++ [b], post, post'
      rw [next_index]
      iframe
      ipureintro
      simp [Bytes.toLower]
    · rw [_root_.decide_eq_false hb]
      wp_auto
      wp_for_post
      obtain rfl : false = r := by
        rw [← Hr]; symm; apply _root_.decide_eq_false
        simp [Bytes.toLower, hb]
      iapply HΦ; itrivial

theorem wp_lower (s : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! lower)) (Val #s))
    {{ RET #(Bytes.toLower s); True }} := by
  wp_start
  wp_auto
  wp_apply wp_string_to_bytes as %out₀ ⟨Hout, Hcap⟩
  ihave HI : (∃ (pre post : GoString) (o : GoSlice), "i" ∷ i_ptr ↦ W64 (pre.length : Int) ∗
      "out" ∷ out_ptr ↦ o ∗ "Hout" ∷ o ↦* Bytes.toLower pre ∗
      "Hcap" ∷ ownSliceCap w8 o (DFrac.own 1) ∗ "%Hsplit" ∷ ⌜s = pre ++ post⌝ : IProp GF)
      $$ [i out Hout Hcap]
  · iexists [], s, out₀
    iframe
    ipureintro; rfl
  wp_for HI
  subst Hsplit
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hs
  cases post with
  | nil =>
    rw [loop_end]
    wp_auto
    wp_apply wp_bytes_to_string $$ Hout as -
    rw [List.append_nil]
    iapply HΦ; itrivial
  | cons b post =>
    rw [loop_body Hs]
    wp_auto
    rw [byte_at Hs]
    wp_auto
    wp_apply wp_toLower
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %s1 ⟨Hs1, -⟩
    wp_auto
    wp_apply wp_slice_append $$ [$Hout $Hcap $Hs1] as %o' ⟨Hout, Hcap, -⟩
    wp_for_post
    iframe
    iexists pre ++ [b], post, o'
    rw [next_index, show Bytes.toLower (pre ++ [b]) = Bytes.toLower pre ++ [Byte.toLower b] by
      simp [Bytes.toLower]]
    iframe
    ipureintro
    simp

theorem wp_trim (s : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! trim)) (Val #s))
    {{ RET #(Bytes.trim s); True }} := by
  wp_start
  generalize Hr : Bytes.trim s = r
  wp_auto
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hl
  irename «end» => Hend
  ihave HI : (∃ (pre post : GoString), "start" ∷ start_ptr ↦ W64 (pre.length : Int) ∗
      "%Hs" ∷ ⌜s = pre ++ post⌝ ∗ "%Hpre" ∷ ⌜pre.all Byte.isBlank⌝ : IProp GF) $$ [start]
  · iexists [], s
    iframe start
    ipureintro; simp
  wp_for HI
  subst Hs
  wp_join (v := #(post.head?.any Byte.isBlank)) at (if: _ then _ else #false) with [start s Hend]
  · cases post with
    | nil =>
      rw [_root_.decide_eq_false (not_index_lt pre)]
      wp_auto
      iframe; ipureintro; rfl
    | cons b post =>
      rw [_root_.decide_eq_true (index_lt Hl)]
      wp_auto
      rw [byte_at Hl]
      wp_auto
      wp_apply wp_isBlank
      iframe; ipureintro; rfl
  cases Hblank : post.head?.any Byte.isBlank with
  | true =>
    obtain ⟨b, post, rfl⟩ : ∃ b rest, post = b :: rest := by
      cases post with
      | nil => cases Hblank
      | cons b post => exact ⟨b, post, rfl⟩
    rw [loop_true]
    wp_auto
    wp_for_post
    iframe
    iexists pre ++ [b], post
    rw [next_index]
    iframe
    ipureintro
    simp_all
  | false =>
    rw [loop_false]
    wp_auto
    ihave HI : (∃ (mid after : GoString), "Hend" ∷ end_ptr ↦ W64 ((pre ++ mid).length : Int) ∗
        "%Hs" ∷ ⌜post = mid ++ after⌝ ∗ "%Hafter" ∷ ⌜after.all Byte.isBlank⌝ : IProp GF) $$ [Hend]
    · iexists post, []
      iframe Hend
      ipureintro; simp
    wp_for HI
    subst Hs
    wp_join (v := #(mid.getLast?.any Byte.isBlank)) at (if: _ then _ else #false)
      with [start s Hend]
    · rcases List.eq_nil_or_concat mid with rfl | ⟨mid, b, rfl⟩
      · rw [_root_.decide_eq_false (not_index_lt pre)]
        wp_auto
        iframe; ipureintro; rfl
      · rw [List.concat_eq_append] at *
        have Hl' : (pre ++ mid ++ b :: after).length < 2 ^ 63 := by simpa using Hl
        rw [_root_.decide_eq_true (by
          simp only [List.length_append, List.length_cons, List.length_nil] at Hl' ⊢; word)]
        wp_auto
        rw [show W64 ((pre ++ (mid ++ [b])).length : Int) - W64 1 =
            W64 ((pre ++ mid).length : Int) by rw [← List.append_assoc, ← next_index]; word,
          show pre ++ (mid ++ [b] ++ after) = pre ++ mid ++ b :: after by simp, byte_at Hl']
        wp_auto
        wp_apply wp_isBlank
        iframe; ipureintro; simp
    cases Hlast : mid.getLast?.any Byte.isBlank with
    | true =>
      rcases List.eq_nil_or_concat mid with rfl | ⟨mid, b, rfl⟩
      · cases Hlast
      rw [List.concat_eq_append] at *
      rw [loop_true]
      wp_auto
      wp_for_post
      iframe
      iexists mid, b :: after
      rw [show W64 ((pre ++ (mid ++ [b])).length : Int) - W64 1 =
        W64 ((pre ++ mid).length : Int) by rw [← List.append_assoc, ← next_index]; word]
      iframe
      ipureintro
      simp_all
    | false =>
      obtain rfl : mid = r := by rw [← Hr, trim_eq Hpre Hblank Hafter Hlast]
      rw [loop_false]
      wp_auto
      rw [slice_eq Hl]
      wp_auto
      iapply HΦ; itrivial

end github_com.iasakura.wandler

end proof

end Perennial
