/-
The functions of `tcp/dial.go`, for the proofs of applications that call other servers
(`Wandler/Dial/App.lean`).

`Dial` is the start of a call that the model makes with `Procedure.ask`. What is left to do then is
`Procedure.await`, which `App.answerCall` and `App.failCall` take. A proof that needs the
connections in another way uses the specifications of `Wandler/Dial/Specs.lean`.

`wp_DialAs` and `wp_DialTLSAs` are for whoever may ask other servers, a request or a job (`mayAsk`,
`Wandler/Dial/Asker.lean`).

`DialKept`, `LostDialed` and `KeepDialed` are in `Wandler/Proof/Keep.lean`.
-/
module

public import Perennial.Proof.ProofPrelude
public import Wandler.Dial.App
public import Wandler.Dial.Asker
public import Wandler.GeneratedProof.github_com.iasakura.wandler.tcp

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
  {environment : WithCalls State → WithCalls State → Prop}

namespace github_com.iasakura.wandler.tcp

/-- `Dial(call.address)` starts the call, or there is no connection. -/
theorem wp_Dial [HasExt tcpExt] (names : CallNames) (requestId : ReqId) (call : Call)
    (next : Option Bytes → Procedure (CallAction Action) (CallResult Result)) :
    {{ callsInv (GF := GF) State names ∗
        (App.withCalls initial step procedure environment).isApp names.app ∗
        (App.withCalls initial step procedure environment).remaining names.app requestId
          (.ask call next) }}
      (App (Val (@! Dial)) (Val #(call.address : GoString)))
    {{ (c : w64) (ok : Bool), RET (PairV #c #ok);
        if ok then ∃ number : Nat, onCall names c call number [] [] ∗
          (App.withCalls initial step procedure environment).remaining names.app requestId
            (.await number next)
        else (App.withCalls initial step procedure environment).remaining names.app requestId
          (next none) }} := by
  wp_start as ⟨#Hcalls, #Happ, Hleft⟩
  unfold Procedure.ask
  iapply App.wp_startCall names requestId call _ Φ $$ Hcalls Happ Hleft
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

/-- `DialTLS` is `Dial` in the model. -/
theorem wp_DialTLS [HasExt tcpExt] (names : CallNames) (requestId : ReqId) (call : Call)
    (next : Option Bytes → Procedure (CallAction Action) (CallResult Result)) :
    {{ callsInv (GF := GF) State names ∗
        (App.withCalls initial step procedure).isApp names.app ∗
        (App.withCalls initial step procedure).remaining names.app requestId (.ask call next) }}
      (App (Val (@! DialTLS)) (Val #(call.address : GoString)))
    {{ (c : w64) (ok : Bool), RET (PairV #c #ok);
        if ok then ∃ number : Nat, onCall names c call number [] [] ∗
          (App.withCalls initial step procedure).remaining names.app requestId
            (.await number next)
        else (App.withCalls initial step procedure).remaining names.app requestId (next none) }} := by
  wp_start as ⟨#Hcalls, #Happ, Hleft⟩
  unfold Procedure.ask
  iapply App.wp_startCall names requestId call _ Φ $$ Hcalls Happ Hleft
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

/-- `ReadDialed(c, max)` receives some bytes of the answer, or fails. -/
theorem wp_ReadDialed (names : CallNames) (c max : w64) (call : Call) (number : Nat)
    (sent received : Bytes) :
    {{ callsInv (GF := GF) State names ∗ onCall names c call number sent received }}
      (App (App (Val (@! ReadDialed)) (Val #c)) (Val #max))
    {{ (data : GoString) (ok : Bool), RET (PairV #data #ok);
        if ok then ⌜data ≠ [] ∧ data.length ≤ max.toNat⌝ ∗
          onCall names c call number sent (received ++ data)
        else onCall names c call number sent received }} := by
  wp_start as ⟨#Hcalls, Hcall⟩
  iapply wp_receiveCall names c max call number sent received Φ $$ Hcalls Hcall
  isplit
  · iintro Hcall
    iapply HΦ $$ %(go!"") %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    iexact Hcall
  · iintro %data %got Hcall
    iapply HΦ $$ %data %true
    simp only [↓reduceIte]
    iframe Hcall
    ipureintro; exact got

/-- `WriteDialed(c, data)` sends what comes next in the message, or a part of it if it fails. -/
theorem wp_WriteDialed (names : CallNames) (c : w64) (data : GoString) (call : Call)
    (number : Nat) (sent received : Bytes) (message : sent ++ data <+: call.message) :
    {{ callsInv (GF := GF) State names ∗ onCall names c call number sent received }}
      (App (App (Val (@! WriteDialed)) (Val #c)) (Val #data))
    {{ (ok : Bool), RET #ok; ∃ sent' : Bytes, ⌜ok = true → sent' = sent ++ data⌝ ∗
        onCall names c call number sent' received }} := by
  wp_start as ⟨#Hcalls, Hcall⟩
  iapply wp_sendCall names c data call number sent received message Φ $$ Hcalls Hcall
  isplit
  · iintro Hcall
    iapply HΦ $$ %true
    iexists sent ++ data
    iframe Hcall
    ipureintro; exact fun _ => rfl
  · iintro %sent' Hcall
    iapply HΦ $$ %false
    iexists sent'
    iframe Hcall
    ipureintro; exact fun h => nomatch h

/-- `CloseDialed(c)` is no action of the model. -/
theorem wp_CloseDialed (names : CallNames) (c : w64) :
    {{ callsInv (GF := GF) State names }}
      (App (Val (@! CloseDialed)) (Val #c))
    {{ RET #(); True }} := by
  wp_start as #Hcalls
  iapply wp_closeCall names c Φ $$ Hcalls
  iapply HΦ
  itrivial

omit [Pos.Countable Result] in
/-- `Dial(call.address)` starts the call of whoever may ask, or there is no connection. -/
theorem wp_DialAs (names : CallNames)
    (Left : Procedure (CallAction Action) (CallResult Result) → IProp GF) (call : Call)
    (next : Option Bytes → Procedure (CallAction Action) (CallResult Result)) :
    {{ mayAsk State names Left ∗ Left (.ask call next) }}
      (App (Val (@! Dial)) (Val #(call.address : GoString)))
    {{ (c : w64) (ok : Bool), RET (PairV #c #ok);
        if ok then ∃ number : Nat, onCall names c call number [] [] ∗ Left (.await number next)
        else Left (next none) }} := by
  wp_start as ⟨#Hasks, Hleft⟩
  iapply wp_fupd
  ihave #Hparts : mayAsk State names Left $$ []
  · iexact Hasks
  unfold mayAsk
  icases Hparts with ⟨-, #Htry, #Hskip, -, -⟩
  iapply Htry $$ %call %next %_ Hleft
  isplit
  · iintro Hleft
    imod Hskip $$ Hleft with Hleft
    imodintro
    iapply HΦ $$ %(W64 0) %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    iexact Hleft
  · iintro %c %number Hcall Hleft
    imodintro
    iapply HΦ $$ %c %true
    simp only [↓reduceIte]
    iexists number
    iframe

omit [Pos.Countable Result] in
/-- `DialTLS` does the same, with the data inside TLS. -/
theorem wp_DialTLSAs (names : CallNames)
    (Left : Procedure (CallAction Action) (CallResult Result) → IProp GF) (call : Call)
    (next : Option Bytes → Procedure (CallAction Action) (CallResult Result)) :
    {{ mayAsk State names Left ∗ Left (.ask call next) }}
      (App (Val (@! DialTLS)) (Val #(call.address : GoString)))
    {{ (c : w64) (ok : Bool), RET (PairV #c #ok);
        if ok then ∃ number : Nat, onCall names c call number [] [] ∗ Left (.await number next)
        else Left (next none) }} := by
  wp_start as ⟨#Hasks, Hleft⟩
  iapply wp_fupd
  ihave #Hparts : mayAsk State names Left $$ []
  · iexact Hasks
  unfold mayAsk
  icases Hparts with ⟨-, #Htry, #Hskip, -, -⟩
  iapply Htry $$ %call %next %_ Hleft
  isplit
  · iintro Hleft
    imod Hskip $$ Hleft with Hleft
    imodintro
    iapply HΦ $$ %(W64 0) %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    iexact Hleft
  · iintro %c %number Hcall Hleft
    imodintro
    iapply HΦ $$ %c %true
    simp only [↓reduceIte]
    iexists number
    iframe

end github_com.iasakura.wandler.tcp

end proof

end Perennial
