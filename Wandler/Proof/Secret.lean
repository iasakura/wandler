/-
The function of package secret, for the proofs of programs that check passwords.

`Fits(stored, password)` returns `Secret.fits stored password` (`Wandler/Secret/Impl.lean`).
-/
module

public import Perennial.Proof.ProofPrelude
public import Wandler.Secret.Specs
public import Wandler.GeneratedProof.github_com.iasakura.wandler.secret

@[expose] public section

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt secretExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.secret.Assumptions]

namespace github_com.iasakura.wandler.secret

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.github_com.iasakura.wandler.secret :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.github_com.iasakura.wandler.secret :=
  build_get_is_pkg_init_wf

omit [HasExt secretExt] package_sem in
theorem wp_initialize' (get_is_pkg_init : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.github_com.iasakura.wandler.secret get_is_pkg_init) :
    {{ ownInitializing get_is_pkg_init }}
      (App (Val initialize') (Val #()))
    {{ RET #(); ownInitializing get_is_pkg_init ∗
        isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.secret }} := by
  wp_start as Hown
  iapply wp_package_init (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  iframe Hown
  is_pkg_init_finish

theorem wp_Fits (stored password : GoString) :
    {{ (True : IProp GF) }} (App (App (Val (@! Fits)) (Val #stored)) (Val #password))
    {{ RET #(Secret.fits stored password); True }} := by
  wp_start
  iapply wp_secretFits
  iapply HΦ
  itrivial

theorem wp_Digest (token : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! Digest)) (Val #token))
    {{ RET #(Secret.digest token); True }} := by
  wp_start
  iapply wp_secretDigest
  iapply HΦ
  itrivial

end github_com.iasakura.wandler.secret

end proof

end Perennial
