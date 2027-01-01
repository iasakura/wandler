/-
What the proofs of the Go packages share: the state of an initialized package. None of these
packages has any: `isPkgInit` is trivial.
-/
module

public import Perennial.Proof.ProofPrelude
public import Perennial.Proof.sync.Base
public import Wandler.Net.Specs
public import Wandler.Code.github_com.iasakura.wandler
public import Wandler.GeneratedProof.github_com.iasakura.wandler

@[expose] public section

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std

section base
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.Assumptions]

namespace github_com.iasakura.wandler.tcp

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.github_com.iasakura.wandler.tcp :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.github_com.iasakura.wandler.tcp :=
  build_get_is_pkg_init_wf

end github_com.iasakura.wandler.tcp

namespace github_com.iasakura.wandler.hpack

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.github_com.iasakura.wandler.hpack :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.github_com.iasakura.wandler.hpack :=
  build_get_is_pkg_init_wf

end github_com.iasakura.wandler.hpack

namespace github_com.iasakura.wandler.h2

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.github_com.iasakura.wandler.h2 :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.github_com.iasakura.wandler.h2 :=
  build_get_is_pkg_init_wf

end github_com.iasakura.wandler.h2

namespace github_com.iasakura.wandler

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.github_com.iasakura.wandler :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.github_com.iasakura.wandler :=
  build_get_is_pkg_init_wf

end github_com.iasakura.wandler

end base

end Perennial
