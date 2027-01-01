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

/-- The limits that a server with this `Config` keeps on requests. A field that is 0 stands for its
default. So `Config{}` gives `Limits.default` (`limitsOf_zero`), and no program has the limit 0. -/
def limitsOf (config : github_com.iasakura.wandler.Config) : Limits where
  head := if config.MaxHead' = W64 0 then Limits.default.head else config.MaxHead'.toNat
  body := if config.MaxBody' = W64 0 then Limits.default.body else config.MaxBody'.toNat
  overhead :=
    if config.MaxOverhead' = W64 0 then Limits.default.overhead else config.MaxOverhead'.toNat

theorem limitsOf_zero :
    limitsOf (zero_val github_com.iasakura.wandler.Config) = Limits.default := rfl

/-- What the server needs of `config.Log`, the function that hears of each response. It may be nil.
Otherwise a call of it needs nothing and promises nothing, whatever it gets: it does not panic, and if
it returns, all that the caller knows still holds. So it changes nothing that anybody else relies on,
such as the memory of the handlers, and sends nothing on the connections of the server. -/
def isLog (log : GoFunc) : IProp GF :=
  iprop(⌜log = func.nil⌝ ∨
    □ ∀ e : github_com.iasakura.wandler.LogEntry,
      {{ True }} (App (Val #log) (Val #e)) {{ RET #(); True }})

instance isLog_persistent (log : GoFunc) : Persistent (isLog (GF := GF) log) := by
  unfold isLog; infer_instance

/-- A program that sets no `Log` has nothing to prove. -/
theorem isLog_nil : ⊢ isLog (GF := GF) func.nil := by
  unfold isLog; ileft; ipureintro; rfl

/-- `Serve(l, h, config)`, for any application `C` that `h` implements, keeps
`httpInv (limitsOf config) C.onWire`: at every step while it runs, and also after it has returned,
as `httpInv` is an invariant. `limitsOf config` says which requests the server refuses because they
are too long. `isLog` is what the function `config.Log` has to satisfy, and nothing is said of what
it hears. The other fields of `config` say how many connections and how much time there are, and
nothing here is about them.

`C` is about what the handlers answer, and `C.onWire` is `C` for the history that clients see: the
server adds the type `text/plain` to a response without one, and sends the response to a `HEAD`
request without its body (`Wandler/Framework/Wire.lean`). By
`httpInv_good`, every history of the server is then well-formed and is the history on the wire of
one that `C.inv` accepts. By `httpInv_good_parts`, a response of which only a part has left, because
the connection was lost or the server crashed, was one that `C.inv` would have accepted then.

`Serve` speaks only HTTP/1.1, so `C` may rely on its order (`OrderedContract`). An application
with a `Contract`, which does not, is served as `C.toOrdered`.

It is a safety property. It does not say that a request is ever answered, or that `Serve` ever
returns. -/
abbrev github_com.iasakura.wandler.Serve.spec : Prop :=
  ∀ (C : OrderedContract GF) (l : w64) (h : GoInterfaceOk) (config : Config),
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler ∗
        isHandler C.pre C.post h ∗ isLog config.Log' ∗ httpInv (limitsOf config) C.onWire }}
      (App (App (App (Val (@! Serve)) (Val #l)) (Val #(interface.ok h))) (Val #config))
    {{ RET #(); True }}

/-! ## No handler runs after `Serve` has returned

`R` stands for something that the handlers use. `R 1` is all of it, and `R q` is a share. With
`R q := p ↦{q} v`, for example, whoever has a share may read the memory at `p`, and whoever has all of
it may also write there. -/

example (p : Loc) (v : w64) : Fractional fun q => (p ↦{DFrac.own q} v : IProp GF) :=
  ⟨typedPointsto_frac_add p v⟩

/-- As `isHandler pre post h`, but `h.ServeHTTP` may use `R` while it runs: each call gets a share, and
gives it back when it returns. -/
def isHandlerUsing (R : Qp → IProp GF) (pre : ReqId → Wandler.Request → IProp GF)
    (post : ReqId → Wandler.Request → Response → IProp GF) (h : GoInterfaceOk) : IProp GF :=
  iprop(□ ∀ (w : Loc) (p : Loc) (i : ReqId) (r : Wandler.Request) (q : Qp),
    {{ ownRequest p r ∗ ownWriter w .initial ∗ pre i r ∗ R q }}
      (App (App (Val #(methods h.ty go!"ServeHTTP" h.v)) (Val #w)) (Val #p))
    {{ (v : Response), RET #(); ownWriter w v ∗ ⌜v.Valid⌝ ∗ post i r v ∗ R q }})

instance isHandlerUsing_persistent (R : Qp → IProp GF) (pre : ReqId → Wandler.Request → IProp GF)
    (post : ReqId → Wandler.Request → Response → IProp GF) (h : GoInterfaceOk) :
    Persistent (isHandlerUsing R pre post h) := by
  unfold isHandlerUsing; infer_instance

/-- The caller of `Serve` hands over all of `R`, and has all of it again when `Serve` returns. So no
call of the handler still has a share: all calls have returned, and there will be no other. The caller
may then close what the handlers used. -/
abbrev github_com.iasakura.wandler.Serve.returns_spec : Prop :=
  ∀ (R : Qp → IProp GF) [Fractional R] (C : OrderedContract GF) (l : w64) (h : GoInterfaceOk)
      (config : Config),
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler ∗
        isHandlerUsing R C.pre C.post h ∗ isLog config.Log' ∗ httpInv (limitsOf config) C.onWire ∗
        R 1 }}
      (App (App (App (Val (@! Serve)) (Val #l)) (Val #(interface.ok h))) (Val #config))
    {{ RET #(); R 1 }}

/-! ## Handlers that send their response in parts -/

/-- What a handler must have to give `response` to the request `i`. `C` is about what clients get of
it (`Response.onWire`): the server adds the type `text/plain` to a response without one, and sends
the response to a `HEAD` request without its body. -/
def _root_.Wandler.StreamContract.mayGive (C : StreamContract GF) (i : ReqId) (r : Wandler.Request)
    (response : Response) (ended : Bool) : IProp GF :=
  C.progress i r (response.onWire r.method) ended

/-- `Serve` for handlers that may call `Flush` (`isStreamHandler`). It keeps `C.inv` for the history
with the parts of responses (`streamOf`). So by `streamInv_good`, whatever a client has of a
response at any moment is something that `C` accepted when it left, also if the handler is still
running, or the connection was lost. -/
abbrev github_com.iasakura.wandler.Serve.stream_spec : Prop :=
  ∀ (R : Qp → IProp GF) [Fractional R] (C : StreamContract GF) (l : w64) (h : GoInterfaceOk)
      (config : Config),
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler ∗
        isStreamHandler R C.pre C.mayGive h ∗ isLog config.Log' ∗ streamInv (limitsOf config) C ∗
        R 1 }}
      (App (App (App (Val (@! Serve)) (Val #l)) (Val #(interface.ok h))) (Val #config))
    {{ RET #(); R 1 }}

end spec

end Perennial
