/-
Steps for a function that makes a page with package html.

* `wp_html` runs the calls `html.Text`, `html.Attr`, `html.Element`, `html.Void`, `html.TextArea` and `html.Group` that are
  next, with the slices of attributes and of contents that they get. `wp_html [spec, …]` also runs the calls of functions of
  the application, with their specifications `{{ True }} f(…) {{ RET #(goContent …); True }}`.
* `html_done [definition, …]` ends the proof of such a specification: what the function has made is the content that the
  definition says, up to the order in which the parts were put together.
-/
module

public import Wandler.Proof.Html
public meta import Perennial.Golang.Theory.Auto

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.iasakura.wandler.html

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.html.Assumptions]

theorem content_same (Φ : val → IProp GF) {is other : Html.Content} (same : is = other) :
    ⊢ (True -∗ Φ #(goContent other)) -∗ Φ #(goContent is) := by
  subst same
  iintro HΦ
  iapply HΦ; itrivial

theorem document_same (Φ : val → IProp GF) {is other : Html.Document} (same : is = other) :
    ⊢ (True -∗ Φ #(goDocument other)) -∗ Φ #(goDocument is) := by
  subst same
  iintro HΦ
  iapply HΦ; itrivial

theorem document_made (Φ : val → IProp GF) {language title : GoString} {head body : Html.Content} {other : Html.Document}
    (same : (⟨language, title, head, body⟩ : Html.Document) = other) :
    ⊢ (True -∗ Φ #(goDocument other)) -∗ Φ #(⟨language, title, goContent head, goContent body⟩ : Document) := by
  subst same
  rw [show (⟨language, title, goContent head, goContent body⟩ : Document) = goDocument ⟨language, title, head, body⟩ from rfl]
  iintro HΦ
  iapply HΦ; itrivial

/-! ## Slices with their elements -/

theorem index_1 : sint.nat (W64 (0 + 1)) = 1 := by decide
theorem index_2 : sint.nat (W64 (0 + 1 + 1)) = 2 := by decide
theorem index_3 : sint.nat (W64 (0 + 1 + 1 + 1)) = 3 := by decide
theorem index_4 : sint.nat (W64 (0 + 1 + 1 + 1 + 1)) = 4 := by decide
theorem index_5 : sint.nat (W64 (0 + 1 + 1 + 1 + 1 + 1)) = 5 := by decide
theorem index_6 : sint.nat (W64 (0 + 1 + 1 + 1 + 1 + 1 + 1)) = 6 := by decide
theorem index_7 : sint.nat (W64 (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1)) = 7 := by decide
theorem index_8 : sint.nat (W64 (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1)) = 8 := by decide

open Lean in
/-- `slices name Type value Item` states and proves, for each length from 1 to 9, the rule `name_LENGTH` for a literal of a
slice whose elements are `value` of something of the type `Item`. -/
local macro "slices " name:ident typeName:ident value:ident item:ident : command => do
  let commands ← (Array.range 9).mapM fun n => do
    let ids := (Array.range (n + 1)).map fun i => mkIdent (.mkSimple s!"x{i}")
    let ruleName := mkIdent (name.getId.appendAfter s!"_{n + 1}")
    let parts ← ids.mapM fun id => `(KeyedElement none (ElementExpression $typeName (Val #($value $id))))
    let post := mkIdent `HΦ
    `(theorem $ruleName ($ids* : $item) :
        {{ (True : IProp GF) }}
          (App (Val (GoInstruction (CompositeLiteral (go.GoType.SliceType $typeName))))
            (Val (LiteralValueV [$parts,*])))
        {{ (sl : GoSlice), RET #sl; sl ↦* ([$ids,*] : List $item).map $value }} := by
      wp_start
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      simp only [index_1, index_2, index_3, index_4, index_5, index_6, index_7, index_8, List.set_cons_succ,
        List.set_cons_zero, List.map_cons, List.map_nil]
      iintro %sl ⟨Hsl, -⟩
      iapply $post:ident $$ Hsl)
  return ⟨mkNullNode commands⟩

slices wp_attributes Attribute.ty goAttribute Html.Attribute
slices wp_contents Content.ty goContent Html.Content

theorem wp_Element_plain (name : GoString) (childrenSl : GoSlice) (children : List Html.Content) (dq : DFrac)
    (isElement : name ∈ Html.normalElements.drop 3) :
    {{ (childrenSl ↦*{dq} children.map goContent : IProp GF) }}
      (App (App (App (Val (@! Element)) (Val #name)) (Val #slice.nil)) (Val #childrenSl))
    {{ RET #(goContent (Html.element name [] children.flatten)); True }} := by
  iintro %Φ Hchildren HΦ
  iapply wp_Element name slice.nil childrenSl [] children (.own 1) dq isElement $$ [$Hchildren] HΦ
  rw [List.map_nil]
  iapply ownSlice_nil

theorem wp_Group_nil :
    {{ (True : IProp GF) }} (App (Val (@! Group)) (Val #slice.nil)) {{ RET #(goContent []); True }} := by
  iintro %Φ - HΦ
  rw [show ([] : Html.Content) = List.flatten [] from rfl]
  iapply wp_Group slice.nil [] (.own 1) $$ [] HΦ
  rw [List.map_nil]
  iapply ownSlice_nil

end proof

/-! ## The tactics -/

section meta_part
open Lean Meta Elab Tactic

/-- What `e` evaluates next, if that is the call of a function of Go or a literal of a slice. -/
meta partial def nextCall (e : Lean.Expr) : MetaM Lean.Expr := do
  let e := e.consumeMData
  let isValue (e : Lean.Expr) := e.consumeMData.isAppOf ``Perennial.Expr.Val
  let_expr Perennial.Expr.App _ function argument := e |
    match ← unfoldDefinition? e with
    | some unfolded => nextCall unfolded.headBeta
    | none => return e
  if !isValue argument then nextCall argument
  else if !isValue function then nextCall function
  else return e

/-- The steps that may run the call `e`, with the number of slices that each takes, which are the ones that were made
last. -/
meta def htmlSteps (e : Lean.Expr) (slices : List String) : List (Nat × String) :=
  let isKnown := "(by decide +kernel)"
  let calls (name : Name) := (e.find? (·.isConstOf name)).isSome
  let last := slices.headD "?"
  let before := (slices.drop 1).headD "?"
  if calls ``Text then [(0, "wp_Text")]
  else if calls ``Attr then [(0, s!"wp_Attr _ _ {isKnown}")]
  else if calls ``Element then
    [(1, s!"wp_Element_plain _ _ _ _ {isKnown} $$ [${last}]"),
     (2, s!"wp_Element _ _ _ _ _ _ _ {isKnown} $$ [${before} ${last}]")]
  else if calls ``Void then [(1, s!"wp_Void _ _ _ _ {isKnown} $$ [${last}]")]
  else if calls ``TextArea then [(1, s!"wp_TextArea $$ [${last}]")]
  else if calls ``Group then [(1, s!"wp_Group $$ [${last}]"), (0, "wp_Group_nil")]
  else []

/-- Runs the calls of package html that are next, and those of functions with the specifications `specs`. -/
meta def runHtml (specs : Array Ident) : TacticM Unit := do
  let attempt (step : String) : TacticM Bool := do
    let .ok step := Parser.runParserCategory (← getEnv) `tactic s!"wp_apply {step}" | throwError "wp_html: cannot read {step}"
    let saved ← saveState
    try
      Term.withoutErrToSorry <| withoutRecover <| evalTactic step
      return true
    catch _ => saved.restore; return false
  let package := "Perennial.github_com.iasakura.wandler.html"
  -- The slices that no call has got so far, the last one first.
  let mut slices : List String := []
  let mut count := 0
  repeat
    let target ← instantiateMVars (← getMainTarget)
    let some wp := target.find? (·.isAppOfArity ``Iris.Wp.wp 9) | break
    let call ← nextCall (wp.getArg! 7)
    let mut isDone := false
    if let some literal := call.find? (·.isAppOf ``Perennial.val.LiteralValueV) then
      let length := (literal.getAppArgs.back!.listLit?.map (·.2.length)).getD 0
      for rule in ["wp_attributes", "wp_contents"] do
        unless isDone do
          if ← attempt s!"{package}.{rule}_{length} as %_ Hslice{count}" then
            slices := s!"Hslice{count}" :: slices
            count := count + 1
            isDone := true
    else
      for (used, step) in htmlSteps call slices do
        unless isDone do
          if used ≤ slices.length then
            if ← attempt s!"{package}.{step}" then
              slices := slices.drop used
              isDone := true
      for spec in specs do
        unless isDone do isDone ← attempt spec.getId.eraseMacroScopes.toString
    unless isDone do break

@[inherit_doc runHtml] elab "wp_html" : tactic => runHtml #[]
@[inherit_doc runHtml] elab "wp_html" " [" specs:ident,* "]" : tactic => runHtml specs.getElems

/-- `html_done [definition, …]` ends the proof of `{{ True }} f(…) {{ RET #(goContent (definition …)); True }}`, or of the
same with `goDocument`. -/
macro "html_done" " [" names:ident,* "]" : tactic => do
  let simps ← names.getElems.mapM fun name => `(Lean.Parser.Tactic.simpLemma| $name:ident)
  `(tactic| (
    first
      | iapply content_same _ ?_ $$ $(mkIdent `HΦ):ident
      | iapply document_same _ ?_ $$ $(mkIdent `HΦ):ident
      | iapply document_made _ ?_ $$ $(mkIdent `HΦ):ident
    first
      | rfl
      | simp only [$simps,*, ↓reduceIte, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
        try rfl))

end meta_part

end github_com.iasakura.wandler.html

end Perennial
