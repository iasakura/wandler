/-
The function `Dial` of `tcp/dial.go`, for a job (`Wandler/Service/Jobs.lean`).

It is `tcp.wp_Dial` (`Wandler/Proof/Dial.lean`) with what is left of a job where that has what is
left of a request. `wp_ReadDialed`, `wp_WriteDialed` and `wp_CloseDialed` are the same for both.
-/
module

public import Wandler.Proof.Dial
public import Wandler.Service.Jobs

@[expose] public section

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt dialExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.tcp.Assumptions]
variable {State Action Job Result : Type} [Pos.Countable State] [Pos.Countable Result]
  [Pos.Countable Job]
variable {initial : State} {step : State → Action → Result → State → Prop}
  {procedure : Wandler.Request → Procedure (CallAction Action) (CallResult Result)}
  {work : Job → Procedure (CallAction Action) (CallResult Result)}

namespace github_com.iasakura.wandler.tcp

/-- `Dial(call.address)` starts the call of a job, or there is no connection. -/
theorem wp_DialJob (names : JobNames) (Keeps : State → IProp GF)
    [∀ value, Timeless (Keeps value)] (number : Nat) (call : Call)
    (next : Option Bytes → Procedure (CallAction Action) (CallResult Result)) :
    {{ callsInv (GF := GF) (WithJobs State Job (CallResult Result)) names.calls ∗
        (App.withJobs initial step procedure work).isApp names.calls.app ∗
        jobsInv Job Result names Keeps ∗
        jobLeft work names number (.ask call next) }}
      (App (Val (@! Dial)) (Val #(call.address : GoString)))
    {{ (c : w64) (ok : Bool), RET (PairV #c #ok);
        if ok then ∃ callNumber : Nat, onCall names.calls c call callNumber [] [] ∗
          jobLeft work names number (.await callNumber next)
        else jobLeft work names number (next none) }} := by
  wp_start as ⟨#Hcalls, #Happ, #Hjobs, Hleft⟩
  unfold Procedure.ask
  iapply App.wp_startJobCall names Keeps number call _ Φ $$ Hcalls Happ Hjobs Hleft
  isplit
  · iintro Hleft
    iapply HΦ $$ %(W64 0) %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    iexact Hleft
  · iintro %c %callNumber Hcall Hleft
    iapply HΦ $$ %c %true
    simp only [↓reduceIte]
    iexists callNumber
    iframe

end github_com.iasakura.wandler.tcp

end proof

end Perennial
