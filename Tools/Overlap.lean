/-
Fails if two rules about the translated code can speak of the same thing and say something different.
Run it with `lake env lean Tools/Overlap.lean`.

The theorems have the hypotheses `[go.Semantics]` and `[cmd.X.Assumptions]`. These are type classes whose fields are
rules: which code a function has (`FuncUnfold`), which code and which methods a type has (`MethodUnfold`,
`MethodSetIs`), what a named type stands for (`UnderlyingDirectedEq`, `IsUnderlying`), and what an instruction does in
one step (`IsGoStepPureDet`). If two rules contradicted each other, every theorem would hold and say nothing. This looks
for the simplest way in which they could: the left sides of two rules can be made equal, and the right sides are not.

At the end it adds two wrong rules to the others, and checks that it finds them. It is no proof that the rules are
consistent.

* Two rules inside `go.Semantics` are not compared. They are Perennial's, and many have the same left side and differ in
  their hypotheses, such as `len` of an array and `len` of a map.
* Rules of other kinds, such as how a type is represented, are not compared. Their number is printed.
* More than two rules together are not looked at.
-/
import Lean
import Wandler

open Lean Meta Elab Command

namespace Overlap

/-- How many of the last arguments of the conclusion belong to a rule of this kind: the left side, and the right side,
which is the last one. Rules of one group can speak of the same thing. -/
def kinds : List (Name × Nat × Nat) :=
  [ (``Perennial.FuncUnfold, 3, 0), (``Perennial.MethodUnfold, 3, 1), (``Perennial.go.MethodSetIs, 2, 2),
    (``Perennial.go.UnderlyingDirectedEq, 2, 3), (``Perennial.go.IsUnderlying, 2, 3),
    (``Perennial.go.IsGoStepPureDet, 3, 4), (``Perennial.go.IsGoStepPureDetTagged, 3, 4) ]

/-- The classes that say what the meaning of a rule depends on. They are the same for two rules. -/
def contexts : List Name :=
  [``Perennial.GooseExts, ``Perennial.GoGlobalContext, ``Perennial.GoLocalContext, ``Perennial.GoSemanticsFunctions]

/-- The names and the types of Go are constants. Two constants may have one value, so the values are compared. -/
def withValues (e : Expr) : MetaM Expr := do
  let env ← getEnv
  Meta.transform e (pre := fun e => do
    let some (.defnInfo d) := e.getAppFn.constName?.bind env.find? | return .continue
    let isNameOrType ← forallTelescope d.type fun _ result =>
      pure (result.isConstOf ``Perennial.GoString || result.isConstOf ``Perennial.go.GoType)
    if isNameOrType && (d.value.find? (·.isLit)).isSome then
      return .visit (d.value.instantiateLevelParams d.levelParams e.getAppFn.constLevels! |>.beta e.getAppArgs)
    return .continue)

structure Rule where
  field : Name
  group : Nat
  /-- How many of the last arguments of the conclusion are the rule. -/
  arity : Nat
  /-- It is a rule of `go.Semantics`. -/
  ofGo : Bool
deriving Inhabited

/-- All rules of a class, also those of the classes that are its fields. -/
partial def collect (ofGo : Bool) (cls : Name) (seen : NameSet × Array Rule × Nat) :
    MetaM (NameSet × Array Rule × Nat) := do
  let env ← getEnv
  if seen.1.contains cls then return seen
  let mut (classes, rules, others) := (seen.1.insert cls, seen.2.1, seen.2.2)
  for f in getStructureFields env cls do
    let some info := getFieldInfo? env cls f | continue
    let head ← forallTelescope (← getConstInfo info.projFn).type fun _ body => pure body.getAppFn.constName?
    let some head := head | others := others + 1; continue
    if let some (_, arity, group) := kinds.find? (·.1 == head) then
      rules := rules.push { field := info.projFn, group, arity, ofGo }
    else if head.getString!.endsWith "Assumptions" || head.getString!.endsWith "Semantics" then
      (classes, rules, others) ← collect ofGo head (classes, rules, others)
    else others := others + 1
  return (classes, rules, others)

/-- A rule for the things that it is stated for all of, which are unknown. -/
structure Sides where
  /-- The left side as one expression, with the group. -/
  left : Expr
  right : Expr
  /-- The hypotheses, such as `NotNamed t`. -/
  hypotheses : Array Expr

def sides (rule : Rule) (shared : Array Expr) : MetaM Sides := do
  let (unknown, kinds, body) ← forallMetaTelescope (← getConstInfo rule.field).type
  let mut hypotheses := #[]
  for (m, kind) in unknown.zip kinds do
    if contexts.any (some · == (← inferType m).getAppFn.constName?) then
      for s in shared do
        if ← isDefEq (← inferType s) (← inferType m) then discard <| isDefEq m s
    -- the class that the rule is a field of is not a hypothesis of the rule
    else if kind.isInstImplicit && (← inferType m).getAppFn.constName? != some rule.field.getPrefix then
      hypotheses := hypotheses.push (← inferType m)
  let args := (← instantiateMVars body).getAppArgs
  let rule' := args.extract (args.size - rule.arity) args.size
  let left ← rule'.pop.mapM withValues
  let left ← left.foldrM (fun a b => mkAppM ``Prod.mk #[a, b]) (mkConst ``Unit.unit)
  return { left := ← mkAppM ``Prod.mk #[mkNatLit rule.group, left], right := rule'.back!, hypotheses }

/-- A hypothesis in which nothing is unknown, and that has no instance, such as `NotNamed t` where `t` is a named type.
What a generic type is applied to may be unknown: these hypotheses ask only whether it is a named type. -/
def Sides.cannotHold (sides : Sides) : MetaM Bool :=
  sides.hypotheses.anyM fun h => do
    let h := (← instantiateMVars h).replace fun e =>
      if e.isAppOfArity ``Perennial.go.GoType.Named 2 then
        some (mkApp e.appFn! (mkApp (mkConst ``List.nil [0]) (mkConst ``Perennial.go.GoType)))
      else none
    if h.hasExprMVar then return false
    return (← trySynthInstance h) matches .none

/-- With variables for the classes that all rules share. -/
def withShared {α : Type} (k : Array Expr → MetaM α) : MetaM α :=
  withLocalDecl `e .instImplicit (mkConst ``Perennial.GooseExts) fun e => do
    withLocalDecl `g .instImplicit (← mkAppOptM ``Perennial.GoGlobalContext #[e]) fun g => do
    withLocalDecl `l .instImplicit (← mkAppOptM ``Perennial.GoLocalContext #[e]) fun l => do
    withLocalDecl `s .instImplicit (← mkAppOptM ``Perennial.GoSemanticsFunctions #[e]) fun s => k #[e, g, l, s]

/-- The pairs of rules of the classes `classes` and of `go.Semantics` that contradict each other, or may. -/
def find (classes : List Name) : MetaM (Array (Name × Name) × Nat × Nat × Nat) := withShared fun shared => do
  let (seen, rules, _) ← collect true ``Perennial.go.Semantics ({}, #[], 0)
  let mut all := (seen, rules, 0)
  for cls in classes do all ← collect false cls all
  let rules := all.2.1
  let mut tree : DiscrTree Nat := {}
  let mut found := #[]
  let mut pairs := 0
  for i in [0:rules.size] do
    let rule := rules[i]!
    let one ← sides rule shared
    for j in ← tree.getUnify one.left do
      let other := rules[j]!
      if rule.ofGo && other.ofGo then continue
      pairs := pairs + 1
      let differ ← withoutModifyingState do
        let two ← sides other shared
        unless ← withReducibleAndInstances (isDefEq one.left two.left) do return false
        if ← isDefEq one.right two.right then return false
        return !(← one.cannotHold) && !(← two.cannotHold)
      if differ then found := found.push (other.field, rule.field)
    tree ← tree.insert one.left i
  return (found, rules.size, all.2.2, pairs)

/-- The classes of the translated packages of Wandler. -/
def packages (env : Environment) : List Name := Id.run do
  let mut names := []
  for (mod, data) in env.header.moduleNames.zip env.header.moduleData do
    unless (`Wandler.Code).isPrefixOf mod do continue
    for name in data.constNames do
      if name.getString! == "Assumptions" && isStructure env name then names := name :: names
  return names

open Perennial in
/-- Rules that contradict those of `cmd/starter`: other code for a function, and another type for a name. -/
class Wrong [GooseExts] [GoGlobalContext] [GoLocalContext] [GoSemanticsFunctions] : Prop where
  function : FuncUnfold github_com.iasakura.wandler.examples.starter.New []
    github_com.iasakura.wandler.examples.starter.get.impl
  type : github_com.iasakura.wandler.examples.starter.server.ty <u go.StructType []

end Overlap

run_cmd do
  let packages := Overlap.packages (← getEnv)
  if packages.isEmpty then throwError "no translated packages were found"
  let (found, rules, others, pairs) ← liftTermElabM (Overlap.find packages)
  unless found.isEmpty do
    throwError MessageData.joinSep (found.toList.map fun (a, b) => m!"{a} and {b} contradict each other, or may") "\n"
  let (wrong, _) ← liftTermElabM (Overlap.find (packages ++ [``Overlap.Wrong]))
  unless wrong.map (·.2) == #[``Overlap.Wrong.function, ``Overlap.Wrong.type] do
    throwError "the two wrong rules were not found, or others were: {wrong}"
  logInfo m!"{packages.length} packages, {rules} rules, {pairs} pairs compared: none contradict each other. \
    {others} rules of other kinds were not compared."
