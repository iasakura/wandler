/-
Steps that the code of applications often needs, and that `wp_auto` of Perennial does not take alone.

* `wp_if h` goes on at `if: #(decide P)`, where `h` is a proof of `P` or of `¬ P`. `wp_if` without `h` finds it,
  from the hypotheses or by `word`, and says what `P` is if it cannot.
* `goose_const` is a step of `wp_auto`: a constant of a Go package, such as in `return resultDone`, becomes its
  value.
* `kv.wp_rows_index`, `kv.wp_rows_key` and `kv.wp_rows_value`: the rules for `rows[i]`, `rows[i].Key` and
  `rows[i].Value`, where `rows` are the rows that the database gave.
-/
module

public import Wandler.Proof.Chars
public import Wandler.Proof.Kv
public meta import Perennial.Golang.Theory.Auto

@[expose] public section

noncomputable section

namespace Wandler

open Perennial

/-! ## Conditions -/

section conditions
open Lean Elab Tactic Meta Iris.ProofMode

/-- A proof of `p` by the tactic, if it proves it. -/
meta def proofBy? (p : Lean.Expr) (tactic : TSyntax `tactic) : TacticM (Option Lean.Expr) := do
  let saved ← saveState
  let proof ← mkFreshExprMVar p
  try
    let left ← Tactic.run proof.mvarId! (Term.withoutErrToSorry <| withoutRecover <| evalTactic tactic)
    let proof ← instantiateMVars proof
    if left.isEmpty && !proof.hasSorry && !proof.hasExprMVar then return some proof
  catch _ => Pure.pure ()
  saved.restore
  return none

/-- `wp_if h` goes on at the next `if: #(decide P)`, where `h` is a proof of `P` or of `¬ P`. `wp_if` finds a proof
of one of them, from the hypotheses, by `decide` or by `word`. To look at both cases, use `wp_if_destruct`. -/
elab "wp_if" h:(ppSpace colGt term)? : tactic => withMainContext do
  let some g := parseIrisGoal? (← instantiateMVars (← getMainTarget))
    | throwError "wp_if: not in the Iris proof mode"
  let some wp ← parseGooseWp? g.goal | throwError "wp_if: the goal is not about a program"
  let some c ← findHeadIf wp.e | throwError "wp_if: the program is not at an `if`"
  let some (.inl p) ← findIfCond c
    | throwError "wp_if: the condition of the `if` is not `decide P` for a `P`:{indentExpr c}"
  let P ← Term.exprToSyntax p
  let proofs : Array (TSyntax `tactic) ← match h with
    | some h => Pure.pure #[← `(tactic| exact $h)]
    | none => Pure.pure #[← `(tactic| assumption), ← `(tactic| decide), ← `(tactic| word)]
  for proof in proofs do
    if let some holds ← proofBy? p proof then
      let holds ← Term.exprToSyntax holds
      evalTactic (← `(tactic| (rw [decide_true_of (P := $P) $holds]; wp_auto)))
      return
    if let some fails ← proofBy? (mkNot p) proof then
      let fails ← Term.exprToSyntax fails
      evalTactic (← `(tactic| (rw [decide_false_of (P := $P) $fails]; wp_auto)))
      return
  match h with
  | some h => throwError "wp_if: `{h}` proves neither the condition of the `if` nor its negation:{indentExpr p}"
  | none => throwError "wp_if: give a proof of the condition of the `if` or of its negation, as in `wp_if h`:{indentExpr p}"

end conditions

/-! ## Constants -/

section constants
open Lean Meta

/-- A constant of a Go package, as in `return resultDone`, becomes its value. -/
simproc_decl goose_const (@Expr.Val ?_ _) := fun e => do
  let_expr Expr.Val ext c := e | return .continue
  let .const name _ := c.getAppFn | return .continue
  unless (← getReducibilityStatus name) matches .reducible do return .continue
  if (← getEnv).isProjectionFn name then return .continue
  let some value ← unfoldDefinition? c | return .continue
  unless value.consumeMData.isAppOf ``GoGlobalContext.intoVal do return .continue
  return .visit { expr := mkApp2 (mkConst ``Expr.Val) ext value }

attribute [goose_wp_simp_extra] goose_const

end constants

end Wandler

/-! ## Rows of the database -/

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.iasakura.wandler.kv

section rows
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
set_option linter.unusedSectionVars false
variable [package_sem : github_com.iasakura.wandler.kv.Assumptions]

/-- `rows[i]` -/
theorem wp_rows_index (rows : GoSlice) (i : Int) (found : List KvRow) (dq : DFrac) (row : KvRow)
    (natural : 0 ≤ i) :
    {{ (rows ↦*{dq} found.map KvRow.toGo ∗ ⌜found[i.toNat]? = some row⌝ : IProp GF) }}
      (App (Val (GoInstruction (GoLoad Row.ty))) (Val #(sliceIndexRef Row i rows)))
    {{ RET #row.toGo; rows ↦*{dq} found.map KvRow.toGo }} := by
  iintro %Φ ⟨Hrows, %here⟩ HΦ
  wp_apply wp_load_slice_index rows i _ dq row.toGo natural $$ [$Hrows] as Hrows
  · ipureintro; rw [List.getElem?_map, here]; rfl
  iapply HΦ $$ Hrows

/-- `rows[i].Key` -/
theorem wp_rows_key (rows : GoSlice) (i : Int) (found : List KvRow) (dq : DFrac) (row : KvRow)
    (natural : 0 ≤ i) :
    {{ (rows ↦*{dq} found.map KvRow.toGo ∗ ⌜found[i.toNat]? = some row⌝ : IProp GF) }}
      (App (Val (GoInstruction (GoLoad go.string)))
        (Val #(structFieldRef Row go!"Key" (sliceIndexRef Row i rows))))
    {{ RET #row.1; rows ↦*{dq} found.map KvRow.toGo }} := by
  iintro %Φ ⟨Hrows, %here⟩ HΦ
  icases ownSlice_elem_acc i row.toGo rows dq (found.map KvRow.toGo) natural
    (by rw [List.getElem?_map, here]; rfl) $$ Hrows with ⟨Hrow, Hrows⟩
  have load := (Row.Row_access_load_Key (GF := GF) (sliceIndexRef Row i rows) row.toGo dq).access_strict
  icases load $$ Hrow with ⟨Hfield, Hrow⟩
  wp_apply IntoValTyped.wp_load (t := go.string) _ _ _ $$ Hfield as Hfield
  rw [show row.toGo.Key' = row.1 from rfl]
  ihave Hrows := Hrows $$ [Hrow Hfield]
  · iapply Hrow $$ Hfield
  rw [list_set_lookup_self _ i.toNat row.toGo (by rw [List.getElem?_map, here]; rfl)]
  iapply HΦ $$ Hrows

/-- `rows[i].Value` -/
theorem wp_rows_value (rows : GoSlice) (i : Int) (found : List KvRow) (dq : DFrac) (row : KvRow)
    (natural : 0 ≤ i) :
    {{ (rows ↦*{dq} found.map KvRow.toGo ∗ ⌜found[i.toNat]? = some row⌝ : IProp GF) }}
      (App (Val (GoInstruction (GoLoad go.string)))
        (Val #(structFieldRef Row go!"Value" (sliceIndexRef Row i rows))))
    {{ RET #row.2; rows ↦*{dq} found.map KvRow.toGo }} := by
  iintro %Φ ⟨Hrows, %here⟩ HΦ
  icases ownSlice_elem_acc i row.toGo rows dq (found.map KvRow.toGo) natural
    (by rw [List.getElem?_map, here]; rfl) $$ Hrows with ⟨Hrow, Hrows⟩
  have load := (Row.Row_access_load_Value (GF := GF) (sliceIndexRef Row i rows) row.toGo dq).access_strict
  icases load $$ Hrow with ⟨Hfield, Hrow⟩
  wp_apply IntoValTyped.wp_load (t := go.string) _ _ _ $$ Hfield as Hfield
  rw [show row.toGo.Value' = row.2 from rfl]
  ihave Hrows := Hrows $$ [Hrow Hfield]
  · iapply Hrow $$ Hfield
  rw [list_set_lookup_self _ i.toNat row.toGo (by rw [List.getElem?_map, here]; rfl)]
  iapply HΦ $$ Hrows

end rows

end github_com.iasakura.wandler.kv

end Perennial
