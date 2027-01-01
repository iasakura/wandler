/-
`Health` (`health.go`): whether a server wants requests, which one goroutine changes while others read
it.

`Serving` returns any boolean here: the proofs say that the three functions may be used by any number
of goroutines, and not when the answer changes.
-/
module

public import Perennial.Proof.sync.Results
public import Wandler.Proof.Base

@[expose] public section

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.iasakura.wandler

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.Assumptions]

/-- What the lock of `h` protects. -/
def healthInv (h : Loc) : IProp GF :=
  iprop(∃ stopping : Bool, structFieldRef Health go!"stopping" h ↦ stopping)

/-- `h` is a `Health` that `NewHealth` made. Any number of goroutines may use it. -/
def isHealth (h : Loc) : IProp GF :=
  iprop(∃ lock : internal.sync.LockNames,
    sync.isMutex lock (structFieldRef Health go!"mu" h) (healthInv h))

instance isHealth_persistent (h : Loc) : Persistent (isHealth (GF := GF) h) := by
  unfold isHealth; infer_instance

omit [HasExt tcpExt] in
theorem wp_NewHealth :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler }}
      (App (Val (@! NewHealth)) (Val #()))
    {{ (h : Loc), RET #h; isHealth h }} := by
  wp_start as -
  iapply wp_fupd
  wp_auto
  irename «$r0» => Hh
  generalize «$r0_ptr» = h at *
  iStructNamed Hh
  imod sync.init_Mutex (healthInv h) ⊤ (structFieldRef Health go!"mu" h) $$ mu [stopping]
    with ⟨%lock, #Hlock⟩
  · inext
    unfold healthInv
    iexists _
    iframe
  imodintro
  iapply HΦ
  unfold isHealth
  iexists lock
  iframe #

omit [HasExt tcpExt] in
theorem wp_Health_Stop (h : Loc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler ∗ isHealth h }}
      (App (Val (h @!! go.GoType.PointerType Health.ty @!! go!"Stop")) (Val #()))
    {{ RET #(); True }} := by
  wp_start as #Hhealth
  unfold isHealth
  icases Hhealth with ⟨%lock, #Hlock⟩
  wp_auto
  wp_apply sync.Mutex.wp_Lock $$ [$Hlock] as ⟨Hlocked, Hinv⟩
  unfold healthInv
  icases Hinv with ⟨%stopping, Hstopping⟩
  wp_auto
  wp_apply sync.Mutex.wp_Unlock $$ [$Hlock $Hlocked Hstopping]
  · inext
    iexists _
    iframe
  iapply HΦ; itrivial

omit [HasExt tcpExt] in
theorem wp_Health_Serving (h : Loc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler ∗ isHealth h }}
      (App (Val (h @!! go.GoType.PointerType Health.ty @!! go!"Serving")) (Val #()))
    {{ (serving : Bool), RET #serving; True }} := by
  wp_start as #Hhealth
  unfold isHealth
  icases Hhealth with ⟨%lock, #Hlock⟩
  wp_auto
  wp_apply sync.Mutex.wp_Lock $$ [$Hlock] as ⟨Hlocked, Hinv⟩
  unfold healthInv
  icases Hinv with ⟨%stopping, Hstopping⟩
  wp_auto
  wp_apply sync.Mutex.wp_Unlock $$ [$Hlock $Hlocked Hstopping]
  · inext
    iexists _
    iframe
  iapply HΦ; itrivial

end proof

end github_com.iasakura.wandler

end Perennial
