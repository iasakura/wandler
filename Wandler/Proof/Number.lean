/-
The functions of number.go, with which handlers write and read numbers in decimal.
-/
module

public import Wandler.Proof.Parse
public import Wandler.Proof.Render
public import Wandler.Proof.Uri

@[expose] public section

noncomputable section

namespace Wandler

/-- The number that decimal digits say. -/
def decimalOf (digits : Bytes) : Nat := digitsFrom 0 digits

/-- What `FormatUint` writes is read as the same number. -/
theorem decimalOf_ofNat (n : Nat) : decimalOf (Bytes.ofNat n) = n := by
  have h := Bytes.toNat?_ofNat n
  unfold Bytes.toNat? at h
  split at h
  · exact Option.some.inj h
  · cases h

theorem ofNat_all_digits (n : Nat) : (Bytes.ofNat n).all Byte.isDigit = true := by
  rw [List.all_eq_true]; exact fun _ => Bytes.ofNat_digit

end Wandler

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

/-- `ParseUint` with the largest limit reads the number that is there. -/
theorem parsed_number {digits : GoString} {number : w64} {ok : Bool}
    (parsed : if ok then digits ≠ [] ∧ digits.all Byte.isDigit = true ∧
        uint.nat number = decimalOf digits ∧ uint.nat number ≤ uint.nat (W64 18446744073709551615)
      else digits = [] ∨ digits.all Byte.isDigit = false ∨
        uint.nat (W64 18446744073709551615) < decimalOf digits)
    {n : Nat} (isNumber : digits = Bytes.ofNat n) (fits : n < 2 ^ 64) : uint.nat number = n := by
  subst isNumber
  rw [decimalOf_ofNat, ofNat_all_digits] at parsed
  cases ok with
  | true => exact parsed.2.2.1
  | false =>
    have limit : uint.nat (W64 18446744073709551615) = 2 ^ 64 - 1 := by decide
    rcases parsed with none | notDigits | over
    · exact absurd none (Bytes.ofNat_ne_nil n)
    · cases notDigits
    · rw [limit] at over; omega

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.Assumptions]

namespace github_com.iasakura.wandler

theorem wp_FormatUint (n : w64) :
    {{ (True : IProp GF) }} (App (Val (@! FormatUint)) (Val #n))
    {{ RET #(Bytes.ofNat (uint.nat n)); (True : IProp GF) }} := by
  wp_start
  wp_auto
  wp_apply wp_decimal
  iapply HΦ
  ipureintro; trivial

/-- `Cut` cuts around the first `separator`. -/
theorem wp_Cut (s : GoString) (separator : w8) :
    {{ (True : IProp GF) }} (App (App (Val (@! Cut)) (Val #s)) (Val #separator))
    {{ (before after : GoString) (found : Bool), RET (PairV (PairV #before #after) #found);
        ⌜Wandler.cutByte separator s = if found then some (before, after) else none⌝ }} := by
  wp_start
  wp_auto
  wp_apply wp_cutByte as %before %after %found %cut
  iapply HΦ
  ipureintro; exact cut

/-- `ParseUint` reads the number of one or more digits, if it is at most `limit`. -/
theorem wp_ParseUint (s : GoString) (limit : w64) :
    {{ (True : IProp GF) }} (App (App (Val (@! ParseUint)) (Val #s)) (Val #limit))
    {{ (n : w64) (ok : Bool), RET (PairV #n #ok);
        ⌜if ok then s ≠ [] ∧ s.all Byte.isDigit = true ∧ uint.nat n = decimalOf s ∧
            uint.nat n ≤ uint.nat limit
          else s = [] ∨ s.all Byte.isDigit = false ∨ uint.nat limit < decimalOf s⌝ }} := by
  wp_start
  wp_auto
  by_cases isEmpty : s = []
  · rw [decide_true_of isEmpty]
    wp_auto
    iapply HΦ
    ipureintro; exact .inl isEmpty
  rw [decide_false_of isEmpty]
  wp_auto
  wp_apply wp_isDigits
  cases digits : s.all Byte.isDigit with
  | false =>
    wp_auto
    iapply HΦ
    ipureintro; exact .inr (.inl rfl)
  | true =>
    wp_auto
    wp_apply wp_parseLength s limit digits as %n %ok %is
    iapply HΦ
    ipureintro
    unfold decimalOf
    cases ok with
    | true => exact ⟨isEmpty, rfl, is.1, by rw [← is.1] at is; exact is.2⟩
    | false => exact .inr (.inr is)

end github_com.iasakura.wandler

end proof

end Perennial
