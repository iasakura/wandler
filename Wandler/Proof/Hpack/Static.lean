/-
The static table of the Go code (`staticField` in `hpack/tables.go`) is the one of the RFC.
-/
module

public import Wandler.Http.Hpack.Spec
public import Wandler.Proof.Chars
public import Wandler.Code.github_com.iasakura.wandler.hpack
public import Wandler.GeneratedProof.github_com.iasakura.wandler.hpack

@[expose] public section

noncomputable section

namespace Wandler

/-- A field, as the Go code has it. -/
def Field.toHpack [Perennial.GooseExts] (f : Field) :
    Perennial.github_com.iasakura.wandler.hpack.Field :=
  ⟨f.name, f.value⟩

end Wandler

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.hpack.Assumptions]

namespace github_com.iasakura.wandler.hpack

open github_com.mit_pdos.perennial.goose.model.strings (wp_string_len)

theorem wp_staticField (index : w64) :
    {{ (True : IProp GF) }} (App (Val (@! staticField)) (Val #index))
    {{ (field : Field) (ok : Bool), RET (PairV #field #ok);
        ⌜(if uint.nat index = 0 then none else Hpack.staticTable[uint.nat index - 1]?) =
          if ok then some ⟨field.Name', field.Value'⟩ else none⌝ }} := by
  wp_start
  wp_auto
  iterate 61
    wp_if_destruct
    · iapply HΦ
      ipureintro
      dsimp only
      decide +kernel
  iapply HΦ
  ipureintro
  have h : uint.nat index = 0 ∨ 61 < uint.nat index := by word
  rcases h with h | h
  · rw [h]; rfl
  · rw [ite_eq_right (by omega), List.getElem?_eq_none]
    · rfl
    · rw [Hpack.staticTable, List.length_map, show Hpack.staticStrings.length = 61 from rfl]
      omega

end github_com.iasakura.wandler.hpack

end proof

end Perennial
