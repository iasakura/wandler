/-
Fails if anything in `Wandler` depends on `sorry` or on an axiom other than Lean's three.
Run it with `lake env lean Tools/Audit.lean`.
-/
import Lean
import Wandler

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  let mut failures : Array MessageData := #[]
  for (mod, data) in env.header.moduleNames.zip env.header.moduleData do
    unless (`Wandler).isPrefixOf mod do continue
    for name in data.constNames do
      count := count + 1
      for ax in ← liftCoreM (collectAxioms name) do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
          failures := failures.push m!"{name} depends on {ax}"
  if count = 0 then throwError "no declarations of Wandler were found"
  unless failures.isEmpty do
    throwError MessageData.joinSep failures.toList "\n"
  logInfo m!"{count} declarations, no sorry, no extra axioms"
