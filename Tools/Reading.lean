/-
Lists what one has to read to know what a theorem says: the theorem, and all definitions of Wandler that its statement
uses, directly or through other definitions, with their files and lines. Run it with

    lake env lean --run Tools/Reading.lean Wandler.Rooms.no_double_booking

after `lake build Wandler`. It takes the names of one or more theorems.

Proofs are not followed: Lean checks them. Three things are only counted, or left out:

* The translated Go code (`Wandler/Code`). A theorem about a program contains its code. CI translates the Go code again
  and compares, so one can read the Go code instead.
* Definitions of Perennial, Iris and Lean, such as `GMap` and the execution of a Go program.
* Notations, as Lean does not keep in a statement which of them it was written with.
-/
import Lean

open Lean

namespace Reading

/-- What has to be known to understand a constant: what its type uses and, for a definition, what its value uses. -/
def uses : ConstantInfo → Array Name
  | .defnInfo d => d.type.getUsedConstants ++ d.value.getUsedConstants
  | .opaqueInfo d => d.type.getUsedConstants ++ d.value.getUsedConstants
  | .inductInfo d => d.type.getUsedConstants ++ d.ctors
  | .ctorInfo c => c.type.getUsedConstants.push c.induct
  | c => c.type.getUsedConstants

def moduleOf (env : Environment) (name : Name) : Option Name :=
  (env.getModuleIdxFor? name).map fun i => env.header.moduleNames[i.toNat]!

/-- `found` with the constants of Wandler that the names in the list use. A theorem that a definition uses is a proof in
it, and is not followed. -/
partial def reach (env : Environment) (found : NameSet) : List Name → NameSet
  | [] => found
  | name :: rest =>
    if found.contains name || !(moduleOf env name).any (`Wandler).isPrefixOf then reach env found rest else
    match env.find? name with
    | none | some (.thmInfo _) => reach env found rest
    | some info => reach env (found.insert name) ((uses info).toList ++ rest)

/-- The lines of the sources that belong to these names: for each file, the first and the last line of each of them. -/
def lines (env : Environment) (names : List Name) : CoreM (Std.TreeMap String (List (Nat × Nat × Name))) := do
  let mut files := {}
  for name in names do
    let some module := moduleOf env name | continue
    let some ranges ← findDeclarationRanges? name | continue
    let file := "/".intercalate (module.components.map (·.toString (escape := false))) ++ ".lean"
    files := files.insert file ((ranges.range.pos.line, ranges.range.endPos.line, name) :: files.getD file [])
  return files

/-- Without the names whose lines lie inside those of another one, such as the fields of a structure. Of several names
with the same lines, the shortest stays: a type, and not the functions that Lean makes for it. -/
def outermost (ranges : List (Nat × Nat × Name)) : List (Nat × Nat × Name) :=
  let length (name : Name) := name.toString.length
  let sorted := ranges.toArray.qsort fun (a, b, m) (c, d, n) =>
    a < c || (a == c && (b > d || (b == d && length m < length n)))
  (sorted.foldl (init := ([], 0)) fun (kept, last) (first, stop, name) =>
    if stop ≤ last then (kept, last) else ((first, stop, name) :: kept, stop)).1.reverse

def isCode (file : String) : Bool := file.startsWith "Wandler/Code/"

def report (theorems : List Name) : CoreM Unit := do
  let env ← getEnv
  for name in theorems do
    unless (env.find? name).any (· matches .thmInfo _) do throwError "there is no theorem {name}"
  let start := theorems.flatMap fun name => ((env.find? name).map (·.type.getUsedConstants.toList)).getD []
  let files ← lines env (theorems ++ (reach env {} start).toList)
  let mut total := 0
  let mut code := 0
  for (file, ranges) in files do
    let kept := outermost ranges
    let count := kept.foldl (init := 0) fun n (first, stop, _) => n + (stop + 1 - first)
    if isCode file then code := code + count
    else
      total := total + count
      IO.println s!"{file}: {count} lines"
      for (first, stop, name) in kept do IO.println s!"  {first}-{stop} {name}"
  IO.println s!"{total} lines in all, and {code} lines of translated Go code, which are not listed"

end Reading

unsafe def main (args : List String) : IO Unit := do
  if args.isEmpty then throw <| IO.userError "give the name of a theorem, such as Wandler.Rooms.no_double_booking"
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `Wandler }] {} (loadExts := true)
  let context := { fileName := "Reading", fileMap := default }
  discard <| (Reading.report (args.map String.toName)).toIO context { env }
