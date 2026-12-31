/-
Lemmas on the words of the Go code, for the proofs of the package `hpack`.
-/
module

public import Wandler.Proof.Chars

@[expose] public section

namespace Perennial

open Wandler

theorem word_nat {n : Nat} (h : n < 2 ^ 64) : uint.nat (W64 (n : Int)) = n := by word

theorem word_mul (a b : Nat) : W64 (a : Int) * W64 (b : Int) = W64 ((a * b : Nat) : Int) := by
  simp [BitVec.ofInt_mul]

theorem word_add (a b : Nat) : W64 (a : Int) + W64 (b : Int) = W64 ((a + b : Nat) : Int) := by
  simp [BitVec.ofInt_add]

theorem slice_tail [GooseExts] [GoGlobalContext] {b : w8} {s : GoString} {e : Expr}
    (h : (b :: s).length < 2 ^ 63) :
    (if 0 ≤ sint.Z (W64 1) ∧ sint.Z (W64 1) ≤ sint.Z (W64 ((b :: s).length : Int)) ∧
        sint.Z (W64 ((b :: s).length : Int)) ≤ ((b :: s).length : Int) then
      Val #(((b :: s).drop 1).take (sint.nat (W64 ((b :: s).length : Int)) - 1))
      else e) = Val #s :=
  slice_from_word (i := W64 1) (k := 1) h rfl (by simp) rfl

end Perennial
