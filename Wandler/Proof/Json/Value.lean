/-
Values of the Go package `json`: `isValue` says which JSON value a Go value is.
-/
module

public import Wandler.GeneratedProof.github_com.iasakura.wandler.json
public import Wandler.Json.Value
public import Wandler.Proof.Chars

@[expose] public section

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.json.Assumptions]

namespace github_com.iasakura.wandler.json

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.github_com.iasakura.wandler.json :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.github_com.iasakura.wandler.json :=
  build_get_is_pkg_init_wf

end github_com.iasakura.wandler.json
end proof

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.json.Assumptions]

namespace github_com.iasakura.wandler.json

mutual

/-- The Go value `v` is the JSON value. Nothing in it changes, so this is persistent: a value can be
shared. -/
def isValue (v : Value) : Json → IProp GF
  | .null => iprop(⌜v.kind' = W64 0⌝)
  | .bool b => iprop(⌜v.kind' = if b then W64 2 else W64 1⌝)
  | .number text => iprop(⌜v.kind' = W64 3 ∧ v.text' = text⌝)
  | .string text => iprop(⌜v.kind' = W64 4 ∧ v.text' = text⌝)
  | .array elements => iprop(⌜v.kind' = W64 5⌝ ∗
      ∃ (p : parts) (vs : List Value), v.parts' ↦□ p ∗ p.elements' ↦*□ vs ∗ areElements vs elements)
  | .object members => iprop(⌜v.kind' = W64 6⌝ ∗
      ∃ (p : parts) (vs : List Member), v.parts' ↦□ p ∗ p.members' ↦*□ vs ∗ areMembers vs members)

/-- `isValue` of each element. -/
def areElements (vs : List Value) : List Json → IProp GF
  | [] => iprop(⌜vs = []⌝)
  | element :: elements =>
    iprop(∃ v rest, ⌜vs = v :: rest⌝ ∗ isValue v element ∗ areElements rest elements)

/-- Each Go member has the name, and `isValue` of the value. -/
def areMembers (vs : List Member) : List (Bytes × Json) → IProp GF
  | [] => iprop(⌜vs = []⌝)
  | (name, value) :: members =>
    iprop(∃ v rest, ⌜vs = Member.mk name v :: rest⌝ ∗ isValue v value ∗ areMembers rest members)

end

section persistent
omit package_sem

mutual

theorem isValue_persistent : (json : Json) → (v : Value) → Persistent (isValue (GF := GF) v json)
  | .null, _ | .bool _, _ | .number _, _ | .string _, _ => by rw [isValue]; infer_instance
  | .array elements, v => by
    have := fun vs => areElements_persistent elements vs
    rw [isValue]; infer_instance
  | .object members, v => by
    have := fun vs => areMembers_persistent members vs
    rw [isValue]; infer_instance

theorem areElements_persistent :
    (elements : List Json) → (vs : List Value) → Persistent (areElements (GF := GF) vs elements)
  | [], _ => by rw [areElements]; infer_instance
  | element :: elements, vs => by
    have := fun v => isValue_persistent element v
    have := fun vs => areElements_persistent elements vs
    rw [areElements]; infer_instance

theorem areMembers_persistent :
    (members : List (Bytes × Json)) → (vs : List Member) → Persistent (areMembers (GF := GF) vs members)
  | [], _ => by rw [areMembers]; infer_instance
  | (_, value) :: members, vs => by
    have := fun v => isValue_persistent value v
    have := fun vs => areMembers_persistent members vs
    rw [areMembers]; infer_instance

end

instance (v : Value) (json : Json) : Persistent (isValue (GF := GF) v json) := isValue_persistent json v
instance (vs : List Value) (elements : List Json) : Persistent (areElements (GF := GF) vs elements) :=
  areElements_persistent elements vs
instance (vs : List Member) (members : List (Bytes × Json)) :
    Persistent (areMembers (GF := GF) vs members) :=
  areMembers_persistent members vs

/-- The field `kind` of a value. -/
def kindOf : Json → w64
  | .null => W64 0
  | .bool false => W64 1
  | .bool true => W64 2
  | .number _ => W64 3
  | .string _ => W64 4
  | .array _ => W64 5
  | .object _ => W64 6

theorem isValue_kind (v : Value) (json : Json) :
    isValue (GF := GF) v json ⊢ ⌜v.kind' = kindOf json⌝ := by
  cases json with
  | bool b => cases b <;> (rw [isValue]; exact BIBase.Entails.rfl)
  | null => rw [isValue]; exact BIBase.Entails.rfl
  | number | string => rw [isValue]; exact pure_mono fun h => h.1
  | array | object => rw [isValue]; exact sep_elim_left

theorem areElements_length : (elements : List Json) → (vs : List Value) →
    areElements (GF := GF) vs elements ⊢ ⌜vs.length = elements.length⌝
  | [], vs => by
    rw [areElements]
    exact pure_mono fun h => by rw [h]; rfl
  | element :: elements, vs => by
    rw [areElements]
    iintro ⟨%v, %rest, %Hvs, -, H⟩
    ihave %Hrest := areElements_length elements rest $$ H
    ipureintro
    rw [Hvs, List.length_cons, List.length_cons, Hrest]

theorem areMembers_length : (members : List (Bytes × Json)) → (vs : List Member) →
    areMembers (GF := GF) vs members ⊢ ⌜vs.length = members.length⌝
  | [], vs => by
    rw [areMembers]
    exact pure_mono fun h => by rw [h]; rfl
  | (name, value) :: members, vs => by
    rw [areMembers]
    iintro ⟨%v, %rest, %Hvs, -, H⟩
    ihave %Hrest := areMembers_length members rest $$ H
    ipureintro
    rw [Hvs, List.length_cons, List.length_cons, Hrest]

end persistent

end github_com.iasakura.wandler.json

end proof

end Perennial
