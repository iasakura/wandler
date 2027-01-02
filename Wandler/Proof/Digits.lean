/-
Decimal numbers that are written out.

`ofNat_literal` is a step of `simp`: `Bytes.ofNat 100` becomes `ascii "100"`. Use `simp only [ofNat_literal]`.
-/
module

public import Wandler.Proof.Render
public meta import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat

@[expose] public section

namespace Wandler

/-- The digits of `n`, for the kernel: `fuel` is at least the number of digits. -/
def digitsOf : (fuel n : Nat) → (after : Bytes) → Bytes
  | 0, _, after => after
  | fuel + 1, n, after =>
    if n < 10 then BitVec.ofNat 8 (48 + n) :: after
    else digitsOf fuel (n / 10) (BitVec.ofNat 8 (48 + n % 10) :: after)

theorem digitsOf_eq (fuel n : Nat) (after : Bytes) (enough : n < fuel) :
    digitsOf fuel n after = Bytes.ofNat n ++ after := by
  have digit (k : Nat) (h : k < 10) : Bytes.ofNat k = [BitVec.ofNat 8 (48 + k)] := by
    rw [← digit_eq k h]
    revert k; decide
  induction fuel generalizing n after with
  | zero => omega
  | succ fuel ih =>
    unfold digitsOf
    split
    · rw [digit n ‹_›]; rfl
    · rw [ih _ _ (by omega), ofNat_step n (by omega), digit (n % 10) (by omega), List.append_assoc]
      rfl

theorem ofNat_eq {n : Nat} {text : Bytes} (same : digitsOf (n + 1) n [] = text) :
    Bytes.ofNat n = text := by
  rw [← same, digitsOf_eq _ _ _ (Nat.lt_succ_self n), List.append_nil]

open Lean Meta in
/-- `Bytes.ofNat 100` is `ascii "100"`. -/
simproc_decl ofNat_literal (Bytes.ofNat _) := fun e => do
  let_expr Bytes.ofNat n := e | return .continue
  let some number ← Nat.fromExpr? n | return .continue
  let text := mkApp (mkConst ``ascii) (toExpr (toString number))
  let same ← mkExpectedTypeHint (← mkEqRefl text)
    (← mkEq (mkApp3 (mkConst ``digitsOf) (toExpr (number + 1)) (toExpr number) (← mkListLit (mkConst ``Byte) []))
      text)
  return .done { expr := text, proof? := some (mkApp3 (mkConst ``ofNat_eq) (toExpr number) text same) }

end Wandler
