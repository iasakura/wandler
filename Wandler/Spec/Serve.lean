/-
The specification of `wandler.Serve`, the theorem this project is for. It is proved in
`Wandler/Proof/Serve.lean`.
-/
module

public import Wandler.Framework.Wire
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

/-- `Serve(l, h)`, for any application `C` that `h` implements, keeps `httpInv C.onWire` and never
returns. `C` is about what the handlers answer, and `C.onWire` is `C` for the history that clients
see: the server sends the response to a `HEAD` request without its body
(`Wandler/Framework/Wire.lean`). By `httpInv_good`, every history of the server is then well-formed
and is the history on the wire of one that `C.inv` accepts.

It is a safety property. It does not say that a request is ever answered. -/
abbrev github_com.iasakura.wandler.Serve.spec : Prop :=
  ∀ (C : Contract GF) (l : w64) (h : GoInterfaceOk),
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler ∗
        isHandler C h ∗ httpInv C.onWire }}
      (App (App (Val (@! Serve)) (Val #l)) (Val #(interface.ok h)))
    {{ RET #(); False }}

end spec

end Perennial
