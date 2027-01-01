/-
The function of package settings, for the proofs of programs that read their settings.

`Get(name)` returns the value of `name` in `nodeSettings GF`, the settings of the node that the
proof is about (`Wandler/Settings/Specs.lean`).
-/
module

public import Perennial.Proof.ProofPrelude
public import Wandler.Settings.Specs
public import Wandler.GeneratedProof.github_com.iasakura.wandler.settings

@[expose] public section

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt settingsExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.settings.Assumptions]

namespace github_com.iasakura.wandler.settings

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.github_com.iasakura.wandler.settings :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.github_com.iasakura.wandler.settings :=
  build_get_is_pkg_init_wf

omit [HasExt settingsExt] package_sem in
theorem wp_initialize' (get_is_pkg_init : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.github_com.iasakura.wandler.settings get_is_pkg_init) :
    {{ ownInitializing get_is_pkg_init }}
      (App (Val initialize') (Val #()))
    {{ RET #(); ownInitializing get_is_pkg_init ∗
        isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.settings }} := by
  wp_start as Hown
  iapply wp_package_init (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  iframe Hown
  is_pkg_init_finish

/-- `Get(name)` returns the value of `name` in the settings of the node. -/
theorem wp_Get (name : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! Get)) (Val #name))
    {{ RET #(nodeSettings GF name); True }} := by
  wp_start
  iapply wp_settingsGet
  iapply HΦ
  itrivial

end github_com.iasakura.wandler.settings

end proof

end Perennial
