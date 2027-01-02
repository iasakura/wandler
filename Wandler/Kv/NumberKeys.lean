/-
Numbers as keys of a table. A database lists keys in the order of their bytes, and `10` comes before
`9`. Of decimal numbers with equally many digits, the order of the bytes is that of the numbers
(`Bytes.ofNat_lt_ofNat`). So a program that lists by number may add a power of ten to all its numbers:
`numberKey` is the key of a number up to `10 ^ 16`.
-/
module

public import Wandler.Http.DateFacts
public import Wandler.Http.Render

@[expose] public section

namespace Wandler

/-- The number that the digits are, after digits that are `start`. -/
private abbrev numberFrom (start : Nat) (digits : Bytes) : Nat :=
  digits.foldl (fun n digit => 10 * n + (digit.toNat - 48)) start

private theorem numberFrom_start (start : Nat) (digits : Bytes) :
    numberFrom start digits = start * 10 ^ digits.length + numberFrom 0 digits := by
  induction digits generalizing start with
  | nil => simp [numberFrom]
  | cons digit digits ih =>
    simp only [numberFrom, List.foldl_cons, List.length_cons] at ih ⊢
    rw [ih, ih (10 * 0 + (digit.toNat - 48)), Nat.pow_succ]
    simp only [Nat.add_mul, Nat.mul_zero, Nat.zero_add, Nat.add_assoc]
    rw [Nat.mul_comm 10 start, Nat.mul_assoc, Nat.mul_comm 10]

private theorem numberFrom_lt {digits : Bytes} (all : ∀ digit ∈ digits, Byte.isDigit digit) :
    numberFrom 0 digits < 10 ^ digits.length := by
  induction digits with
  | nil => simp [numberFrom]
  | cons digit digits ih =>
    have isDigit := all digit List.mem_cons_self
    simp only [Byte.isDigit, Bool.and_eq_true, decide_eq_true_eq] at isDigit
    have rest := ih fun digit mem => all digit (List.mem_cons_of_mem _ mem)
    show numberFrom (10 * 0 + (digit.toNat - 48)) digits < _
    rw [numberFrom_start, List.length_cons, Nat.pow_succ]
    have : (10 * 0 + (digit.toNat - 48)) * 10 ^ digits.length ≤ 9 * 10 ^ digits.length :=
      Nat.mul_le_mul_right _ (by omega)
    omega

private theorem numberFrom_lt_of_lt {a b : Bytes} (before : a < b) (same : a.length = b.length)
    (digitsA : ∀ digit ∈ a, Byte.isDigit digit) (digitsB : ∀ digit ∈ b, Byte.isDigit digit)
    (start : Nat) : numberFrom start a < numberFrom start b := by
  change List.Lex _ a b at before
  induction before generalizing start with
  | nil => cases same
  | cons _ ih =>
    exact ih (Nat.succ.inj same) (fun digit mem => digitsA digit (List.mem_cons_of_mem _ mem))
      (fun digit mem => digitsB digit (List.mem_cons_of_mem _ mem)) _
  | @rel first a first' b less =>
    have isDigit := digitsA first List.mem_cons_self
    have isDigit' := digitsB first' List.mem_cons_self
    simp only [Byte.isDigit, Bool.and_eq_true, decide_eq_true_eq] at isDigit isDigit'
    have less := BitVec.lt_def.1 less
    have rest := numberFrom_lt fun digit mem => digitsA digit (List.mem_cons_of_mem _ mem)
    show numberFrom (10 * start + (first.toNat - 48)) a < numberFrom (10 * start + (first'.toNat - 48)) b
    rw [numberFrom_start _ a, numberFrom_start _ b, ← Nat.succ.inj same]
    have : (10 * start + (first.toNat - 48) + 1) * 10 ^ a.length ≤
        (10 * start + (first'.toNat - 48)) * 10 ^ a.length := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at this
    omega

theorem Bytes.ofNat_injective {n m : Nat} (same : Bytes.ofNat n = Bytes.ofNat m) : n = m :=
  Option.some.inj ((Bytes.toNat?_ofNat n).symm.trans (same ▸ Bytes.toNat?_ofNat m))

/-- Of numbers with equally many digits, the order of the bytes is that of the numbers. -/
theorem Bytes.ofNat_lt_ofNat {n m : Nat} (same : (Bytes.ofNat n).length = (Bytes.ofNat m).length) :
    Bytes.ofNat n < Bytes.ofNat m ↔ n < m := by
  have value (n : Nat) : numberFrom 0 (Bytes.ofNat n) = n := by
    have h := Bytes.toNat?_ofNat n
    unfold Bytes.toNat? at h
    split at h
    · exact Option.some.inj h
    · cases h
  have forward {n m : Nat} (same : (Bytes.ofNat n).length = (Bytes.ofNat m).length)
      (before : Bytes.ofNat n < Bytes.ofNat m) : n < m := by
    have := numberFrom_lt_of_lt before same (fun _ => Bytes.ofNat_digit) (fun _ => Bytes.ofNat_digit) 0
    rwa [value, value] at this
  refine ⟨forward same, fun less => ?_⟩
  by_cases before : Bytes.ofNat n < Bytes.ofNat m
  · exact before
  by_cases after : Bytes.ofNat m < Bytes.ofNat n
  · have := forward same.symm after; omega
  · have := Bytes.ofNat_injective (List.le_antisymm (List.not_lt.1 after) (List.not_lt.1 before))
    omega

/-- The key of a number: the digits of `10 ^ 16 + number`. Up to the number `10 ^ 16` all keys have 17 digits, so they are
in the order of the numbers (`numberKey_lt`). -/
def numberKey (number : Nat) : Bytes := Bytes.ofNat (10 ^ 16 + number)

theorem numberKey_injective {n m : Nat} (same : numberKey n = numberKey m) : n = m := by
  have := Bytes.ofNat_injective same; omega

theorem numberKey_lt {n m : Nat} (hn : n ≤ 10 ^ 16) (hm : m ≤ 10 ^ 16) :
    numberKey n < numberKey m ↔ n < m := by
  have length {n : Nat} (hn : n ≤ 10 ^ 16) : (Bytes.ofNat (10 ^ 16 + n)).length = 17 :=
    ofNat_length (k := 16) (by omega) (by omega) (by omega)
  unfold numberKey
  rw [Bytes.ofNat_lt_ofNat (by rw [length hn, length hm])]
  omega

end Wandler
