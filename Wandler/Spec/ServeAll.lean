/-
The specification of `wandler.ServeAll`, which is `Serve` for clients that speak HTTP/1.1 or HTTP/2.
It is proved in `Wandler/Proof/ServeAll.lean`.

It is the specification of `Serve` (`Wandler/Spec/Serve.lean`) with two differences: the application
picks a `Contract`, which does not rely on the order of HTTP/1.1, and the invariant is
`httpInvAll`, which is about `historyOf`. The handlers are the same.
-/
module

public import Wandler.Framework.All
public import Wandler.Spec.Serve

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

/-- `ServeAll(l, h, config)`, for any application `C` that `h` implements, keeps
`httpInvAll (limitsOf config) C.onWire`: at every step while it runs, and also after it has
returned, as `httpInvAll` is an invariant. By `httpInvAll_good`, every history of the server, in
which each connection is read in the version that its client speaks (`historyOf`), is then
well-formed and is the history on the wire of one that `C.inv` accepts.

`C`, `C.onWire` and `isLog` are as for `Serve`. But `C` is a `Contract`: on a connection of HTTP/2 the
responses may leave in any order, so an application may not rely on the order of HTTP/1.1.

It is a safety property. It does not say that a request is ever answered, or that `ServeAll` ever
returns. -/
abbrev github_com.iasakura.wandler.ServeAll.spec : Prop :=
  ∀ (C : Contract GF) (l : w64) (h : GoInterfaceOk) (config : Config),
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler ∗
        isHandler C.pre C.post h ∗ isLog config.Log' ∗ httpInvAll (limitsOf config) C.onWire }}
      (App (App (App (Val (@! ServeAll)) (Val #l)) (Val #(interface.ok h))) (Val #config))
    {{ RET #(); True }}

/-- No handler runs after `ServeAll` has returned: `Serve.returns_spec`, for `ServeAll`. The caller
hands over all of `R`, what the handlers use, and has all of it again when `ServeAll` returns. -/
abbrev github_com.iasakura.wandler.ServeAll.returns_spec : Prop :=
  ∀ (R : Qp → IProp GF) [Fractional R] (C : Contract GF) (l : w64) (h : GoInterfaceOk)
      (config : Config),
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler ∗
        isHandlerUsing R C.pre C.post h ∗ isLog config.Log' ∗
        httpInvAll (limitsOf config) C.onWire ∗ R 1 }}
      (App (App (App (Val (@! ServeAll)) (Val #l)) (Val #(interface.ok h))) (Val #config))
    {{ RET #(); R 1 }}

/-- `ServeAll` for handlers that may call `Flush` (`isStreamHandler`). It keeps `C.inv` for the
history with the parts of responses, on connections of both versions (`streamAllOf`). So by
`streamInvAll_good`, whatever a client has of a response at any moment is something that `C`
accepted when it left, also if the handler is still running, or the connection was lost.

`C` is a `PartsContract`: on a connection of HTTP/2 the parts of several responses may be mixed, so
an application may not rely on the order of HTTP/1.1. -/
abbrev github_com.iasakura.wandler.ServeAll.stream_spec : Prop :=
  ∀ (R : Qp → IProp GF) [Fractional R] (C : PartsContract GF) (l : w64) (h : GoInterfaceOk)
      (config : Config),
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler ∗
        isStreamHandler R C.pre C.toStream.mayGive h ∗ isLog config.Log' ∗
        streamInvAll (limitsOf config) C ∗ R 1 }}
      (App (App (App (Val (@! ServeAll)) (Val #l)) (Val #(interface.ok h))) (Val #config))
    {{ RET #(); R 1 }}

end spec

end Perennial
