/-
A whole program in Go: the initialization of its packages, and then `main`.

A package has a fact `isPkgInit` that holds from its initialization on. The commands and the theorem here make
what depends only on the imports:

* `package_initialization package` states and proves, for a package without variables of its own, that its
  initialization ends and gives `isPkgInit package`. It is written in the namespace of the package.
* `wp_goProgram` is about `goProgram`, what Go runs.
-/
module

public meta import Perennial.Golang.Theory.Pkg
public import Perennial.Golang.Theory.Auto
public meta import Perennial.Golang.Theory.Auto
public import Perennial.Proof.sync.Link

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

/-- What Go runs: `initialize'`, which initializes the packages that the program imports and its own, and then
the function with the name `main`. -/
def goProgram [GooseExts] [GoGlobalContext] (initialize' : val) (main : GoString) : Expr :=
  Seq (App (Val initialize') (Val #()))
    (App (App (Val (GoInstruction (FuncResolve main []))) (Val #())) (Val #()))

/-! ## The facts of all packages -/

section meta_part
open Lean Elab Meta Tactic Command Term

/-- The theorem about the initialization of the package `pkg_id.X` is `X.wp_initialize'`. -/
meta def initializationTheorem (package : Lean.Expr) : MetaM Name := do
  let .const name _ := package.consumeMData.getAppFn | throwError "{package} is not the name of a package"
  let theoremName := ((name.components.filter (· != `pkg_id)).foldl (· ++ ·) Name.anonymous).str "wp_initialize'"
  unless (← getEnv).contains theoremName do
    throwError "the initialization of an imported package is not proved here: there is no theorem \
      `{theoremName}`. Import the module that has it, or write `package_initialization {package}` in the \
      namespace of that package."
  return theoremName

/-- `package` and all that it imports, also indirectly, each once. -/
meta partial def importClosure (package : Lean.Expr) (found : Array Lean.Expr := #[]) :
    TermElabM (Array Lean.Expr) := do
  if found.contains package then return found
  (← importedPkgs package).foldlM (fun found p => importClosure p found) (found.push package)

/-- Proves `∃ table, GetIsPkgInitProp package table`: there is a table with the fact of `package` and of all
packages that it imports. -/
elab "init_table" : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← whnfR (← instantiateMVars (← goal.getType))
  unless target.isAppOfArity ``Exists 2 do throwError "init_table: the goal is not `∃ table, …`"
  let wf := (← instantiateMVars (target.getArg! 1)).bindingBody!
  unless wf.isAppOfArity ``GetIsPkgInitProp 5 do
    throwError "init_table: the goal is not `∃ table, GetIsPkgInitProp package table`"
  let (prop, bi, package) := (wf.getArg! 0, wf.getArg! 1, wf.getArg! 2)
  let fact (p : Lean.Expr) : TermElabM Lean.Expr := do
    let inst ← synthInstance (← mkAppOptM ``IsPkgInit #[some prop, some bi, some p])
    mkAppOptM ``isPkgInit #[some prop, some bi, some p, some inst]
  let table ← withLocalDeclD `package (Lean.mkConst ``GoString) fun x => do
    let mut body ← mkAppOptM ``BIBase.pure #[some prop, none, some (Lean.mkConst ``True)]
    for p in (← importClosure package).reverse do
      body ← mkAppM ``ite #[← mkEq x p, ← fact p, body]
    mkLambdaFVars #[x] body
  let proofs ← IO.mkRef ({} : Std.HashMap Lean.Expr Lean.Expr)
  let rec prove (p : Lean.Expr) (fuel : Nat) : TermElabM Lean.Expr := do
    if let some proof := (← proofs.get)[p]? then return proof
    match fuel with
    | 0 => throwError "init_table: too many packages"
    | fuel + 1 =>
      let mut acc : Lean.Expr := Lean.mkConst ``True.intro
      for d in (← importedPkgs p).reverse do
        acc ← mkAppM ``And.intro #[← prove d fuel, acc]
      let own ← mkEqRefl (← fact p)
      let own ← mkExpectedTypeHint own (← mkEq (mkApp table p) (← fact p))
      let inst ← synthInstance (← mkAppOptM ``GetIsPkgInitWf #[some prop, some bi, some p])
      let statement ← mkAppOptM ``GetIsPkgInitProp #[some prop, some bi, some p, some inst, some table]
      let proof ← mkExpectedTypeHint (← mkAppM ``And.intro #[own, acc]) statement
      proofs.modify (·.insert p proof)
      return proof
  goal.assign (← mkAppOptM ``Exists.intro
    #[none, some (target.getArg! 1), some table, some (← prove package 1000)])

/-- Proves the theorem of `package_initialization`: runs the initialization of each import, in the order of the
program, by its theorem. -/
elab "initialize_package " table:ident wf:ident : tactic => withMainContext do
  let some decl := (← getLCtx).findFromUserName? wf.getId | throwError "no hypothesis {wf}"
  let type ← instantiateMVars decl.type
  unless type.isAppOfArity ``GetIsPkgInitProp 5 do throwError "{wf} is not `GetIsPkgInitProp _ _`"
  let imports ← importedPkgs (type.getArg! 2)
  let Hown := mkIdent `Hown
  evalTactic (← `(tactic| (
    wp_start as $Hown:ident
    iapply wp_package_init (heq := ($wf).1) $$ [$Hown:ident] $(mkIdent `HΦ):ident
    iframe $Hown:ident
    iintro $Hown:ident
    wp_auto)))
  for (p, i) in imports.toArray.zipIdx.reverse do
    let byTheorem := mkIdent (← initializationTheorem p)
    let mut rest : TSyntax `term := wf
    for _ in [0:i + 1] do rest ← `(($rest).2)
    let spec ← `(term| $byTheorem $table ($rest).1)
    evalTactic (← `(tactic|
      wp_apply $spec:term $$ $Hown:ident as ⟨$Hown:ident, #$(mkIdent (.mkSimple s!"Himport{i}")):ident⟩))
  evalTactic (← `(tactic| (iframe $Hown:ident; is_pkg_init_finish)))

end meta_part

/-- `package_initialization package`, in the namespace of the package and in a section with the variables of its
proofs: the instances for `isPkgInit package`, and the theorem `wp_initialize'`, that the initialization ends and
gives `isPkgInit package`. Each package that it imports has its own such theorem, of which the module must be
imported. It is for packages that have no variables and no function `init`. -/
macro "package_initialization " package:ident : command => do
  let initialize' := Lean.mkIdent `initialize'
  let GF := Lean.mkIdent `GF
  `(instance $(Lean.mkIdent `isPkgInit_inst):ident : IsPkgInit (IProp $GF) $package :=
      define_is_pkg_init iprop(True)
    instance $(Lean.mkIdent `get_isPkgInit_wf_inst):ident : GetIsPkgInitWf (IProp $GF) $package :=
      build_get_is_pkg_init_wf
    set_option linter.unusedSectionVars false in
    theorem $(Lean.mkIdent `wp_initialize'):ident (table : GoString → IProp $GF)
        (Hinit : GetIsPkgInitProp $package table) :
        {{ ownInitializing table }} (App (Val $initialize') (Val #()))
        {{ RET #(); ownInitializing table ∗ isPkgInit (PROP := IProp $GF) $package }} := by
      initialize_package table Hinit)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- A program runs without a panic if its initialization gives the facts of its packages and `main` runs with
them. `table_ok` is by `init_table`, and `initialized` is the theorem of `package_initialization`. -/
theorem wp_goProgram {package : GoString} [IsPkgInit (IProp GF) package]
    [GetIsPkgInitWf (IProp GF) package] {initialize' : val} (main : GoString)
    (table_ok : ∃ table, GetIsPkgInitProp (PROP := IProp GF) package table)
    (initialized : ∀ table, GetIsPkgInitProp (PROP := IProp GF) package table →
      {{ ownInitializing table }} (App (Val initialize') (Val #()))
      {{ RET #(); ownInitializing table ∗ isPkgInit (PROP := IProp GF) package }}) :
    ⊢@{IProp GF} ownGoState ∅ -∗
      (isPkgInit (PROP := IProp GF) package -∗
        WP (App (Val (@! main)) (Val #())) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }}) -∗
      WP (goProgram initialize' main) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  obtain ⟨table, table_ok⟩ := table_ok
  iintro Hgs Hmain
  unfold goProgram
  wp_apply initialized table table_ok $$ [Hgs] as ⟨_, #Hpkg⟩
  · rw [ownInitializing_unseal]
    unfold ownInitializingDef
    iexists ∅
    iframe Hgs
    iintro !>
    iapply BigSepM.bigSepM_empty.2
    iempintro
  wp_pures
  iapply Hmain $$ Hpkg

end proof

end Perennial
