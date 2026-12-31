/-
The specification of `wandler.Serve`, the theorem this project is for. It is proved in
`Wandler/Proof/Serve.lean`.
-/
module

public import Wandler.Framework.Contract
public import Wandler.Proof.Base

@[expose] public section

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.Assumptions]

/-- `Serve(l, h)`, for any application `C` that `h` implements, keeps `httpInv C` and never
returns. By `httpInv_good`, every history of the server is then well-formed and has whatever
property `C.inv` implies.

`Serve` speaks only HTTP/1.1, so `C` may rely on its order (`OrderedContract`). An application
with a `Contract`, which does not, is served as `C.toOrdered`.

It is a safety property. It does not say that a request is ever answered. -/
abbrev github_com.iasakura.wandler.Serve.spec : Prop :=
  ∀ (C : OrderedContract GF) (l : w64) (h : GoInterfaceOk),
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler ∗
        isHandler C.pre C.post h ∗ httpInv C }}
      (App (App (Val (@! Serve)) (Val #l)) (Val #(interface.ok h)))
    {{ RET #(); False }}

end spec

end Perennial
