/-
`json_wellFormed` proves `json.WellFormed depth` (`Wandler/Json/EncodeFacts.lean`) for a value that is written
out, such as the answer of an application, and leaves what it does not know.
-/
module

public import Wandler.Json.EncodeFacts

@[expose] public section

namespace Wandler

theorem Json.wellFormed_members {depth : Nat} {members : List (Bytes × Json)}
    (each : ∀ member ∈ members, Rfc3629.IsUtf8 member.1 ∧ member.2.WellFormed depth)
    (apart : (members.map fun member => member.1).Nodup) :
    (Json.object members).WellFormed (depth + 1) :=
  .object (fun member mem => (each member mem).2) (fun member mem => (each member mem).1) apart

/-- `json_wellFormed` proves `json.WellFormed depth`. Name the definitions that it has to unfold:
`json_wellFormed [entriesJson, Entry.toJson]`. It uses the hypotheses. It leaves a goal for each part that it
cannot prove, and for a list `list.map f` the goal is about `f x` for an `x ∈ list`. -/
syntax "json_wellFormed" (" [" ident,* "]")? : tactic

macro_rules
  | `(tactic| json_wellFormed) => `(tactic| json_wellFormed [])
  | `(tactic| json_wellFormed [$names,*]) => do
    let names : Lean.Syntax.TSepArray `ident "," := names
    let simps ← names.getElems.mapM fun name => `(Lean.Parser.Tactic.simpLemma| $name:ident)
    `(tactic| (
      try dsimp only [$simps,*]
      repeat' first
        | assumption
        | exact Json.int_wellFormed _ _
        | exact Json.WellFormed.null
        | exact Json.WellFormed.bool
        | refine Json.wellFormed_members (List.forall_mem_cons.2 ⟨⟨?_, ?_⟩, ?_⟩)
            (by simp only [List.map_cons, List.map_nil]; decide)
        | refine List.forall_mem_cons.2 ⟨⟨?_, ?_⟩, ?_⟩
        | exact fun _ mem => nomatch mem
        | refine Json.WellFormed.array (List.forall_mem_map.2 fun _ _ => ?_)
        | refine Json.WellFormed.array (List.forall_mem_cons.2 ⟨?_, ?_⟩)
        | refine List.forall_mem_cons.2 ⟨?_, ?_⟩
        | refine Json.WellFormed.array fun _ _ => ?_
        | refine Json.WellFormed.string ?_
        | exact Rfc3629.isUtf8_of_ascii (by first | decide | (dsimp only; decide))
        -- the last choice of `first` may log an error, so it is not the one above
        | fail))

end Wandler
