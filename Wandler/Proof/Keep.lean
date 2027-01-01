/-
The functions of `tcp/dial.go` that use a TCP connection for more than one request: `DialKept`,
`LostDialed` and `KeepDialed`.

`wp_KeepDialed` has a condition that the model of `KeepDialed` does not have, `LeavesOpen`
(`Wandler/Http/KeepAlive.lean`). Without it, what the history has as the answer on a later connection
could be what the server sent for an earlier one, and the model could not show it (`DialEvent` in
`Wandler/Dial/History.lean`).
-/
module

public import Wandler.App.AskHttp
public import Wandler.Http.KeepAlive
public import Wandler.Proof.Dial

@[expose] public section

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt dialExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.tcp.Assumptions]
variable {State Action Result : Type} [Pos.Countable State] [Pos.Countable Result]
variable {initial : State} {step : State → Action → Result → State → Prop}
  {procedure : Wandler.Request → Procedure (CallAction Action) (CallResult Result)}

namespace github_com.iasakura.wandler.tcp

/-- `DialKept(call.address, tls)` starts the call, if there is a TCP connection to use again. If not,
nothing has happened, and the call is still to be made. -/
theorem wp_DialKept [HasExt tcpExt] (names : CallNames) (requestId : ReqId) (call : Call) (tls : Bool)
    (next : Option Bytes → Procedure (CallAction Action) (CallResult Result)) :
    {{ callsInv (GF := GF) State names ∗
        (App.withCalls initial step procedure).isApp names.app ∗
        (App.withCalls initial step procedure).remaining names.app requestId (.ask call next) }}
      (App (App (Val (@! DialKept)) (Val #(call.address : GoString))) (Val #tls))
    {{ (c : w64) (ok : Bool), RET (PairV #c #ok);
        if ok then ∃ number : Nat, onCall names c call number [] [] ∗
          (App.withCalls initial step procedure).remaining names.app requestId
            (.await number next)
        else (App.withCalls initial step procedure).remaining names.app requestId
          (.ask call next) }} := by
  wp_start as ⟨#Hcalls, #Happ, Hleft⟩
  unfold Procedure.ask
  iapply App.wp_tryCall names requestId call _ Φ $$ Hcalls Happ Hleft
  isplit
  · iintro Hleft
    iapply HΦ $$ %(W64 0) %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    iexact Hleft
  · iintro %c %number Hcall Hleft
    iapply HΦ $$ %c %true
    simp only [↓reduceIte]
    iexists number
    iframe

omit [HasExt dialExt] in
/-- `LostDialed(c)` may say anything, as `EndedDialed(c)` may. -/
theorem wp_LostDialed (c : w64) :
    {{ (True : IProp GF) }} (App (Val (@! LostDialed)) (Val #c)) {{ (lost : Bool), RET #lost; True }} := by
  wp_start
  wp_apply wp_ArbitraryInt as %x _
  iapply HΦ; itrivial

/-- **The rule for `KeepDialed`.** A program may use the TCP connection of `c` again if `c` was for one
HTTP request, which was sent whole, and `received`, all that came back on it, is one whole response with
nothing after it, from a server that goes on with the connection (`LeavesOpen`). The request has its
answer then: this rule is also that of `App.answerCall`.

That `LeavesOpen` holds is not needed for the other resources here, and the semantics of `KeepDialed`, which
is that of `CloseDialed`, does not ask for it. It is there for what the history means. -/
theorem wp_KeepDialed [HasExt tcpExt] (names : CallNames) (requestId : ReqId) (c : w64) (address : Bytes)
    (request : Wandler.Request) (number : Nat) (received : Bytes)
    (next : Option Bytes → Procedure (CallAction Action) (CallResult Result))
    (leavesOpen : LeavesOpen request.method received) :
    {{ callsInv (GF := GF) State names ∗
        (App.withCalls initial step procedure).isApp names.app ∗
        onCall names c (httpCall address request) number (request.asSent address).bytes received ∗
        (App.withCalls initial step procedure).remaining names.app requestId (.await number next) }}
      (App (Val (@! KeepDialed)) (Val #c))
    {{ RET #(); (App.withCalls initial step procedure).remaining names.app requestId
        (next (some received)) }} := by
  wp_start as ⟨#Hcalls, #Happ, Hcall, Hleft⟩
  rw [show (request.asSent address).bytes = (httpCall address request).message from rfl]
  imod App.answerCall names requestId c (httpCall address request) number received next
    $$ Hcalls Happ Hcall Hleft with Hleft
  iapply wp_closeCall names c Φ $$ Hcalls
  iapply HΦ $$ Hleft

end github_com.iasakura.wandler.tcp

end proof

end Perennial
