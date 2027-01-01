/-
What a handler of a model uses to send its response in parts: `Flush` between its actions, and the
whole response at the end, for `StreamContract.ofApp` (`Wandler/App/StreamContract.lean`).
-/
module

public import Wandler.App.StreamContract
public import Wandler.Proof.StreamHandler

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.Assumptions]
variable (A : Wandler.App) [Pos.Countable A.State] [Pos.Countable A.Result] (names : AppNames)

namespace github_com.iasakura.wandler

/-- `w.Flush()` sends the response that the handler has written so far. `procedure` is left to do,
and it is still left to do afterwards. The handler shows that the client may have `response`
already. If the client is gone, `Flush` returns false, and it is enough to return. -/
theorem wp_Flush_ofApp (i : ReqId) (r : Wandler.Request) (taken : Option Response → IProp GF)
    (lost : IProp GF) (w : Loc) (flushed : Bool) (response : Response)
    (procedure : Procedure A.Action A.Result) (valid : response.Valid)
    (shows : A.MayShow procedure response) :
    {{ canFlush (StreamContract.ofApp A names).mayGive i r taken lost w ∗
        ownStreamWriter taken flushed w response ∗ A.remaining names i procedure }}
      (App (Val (w @!! go.GoType.PointerType ResponseWriter.ty @!! go!"Flush")) (Val #()))
    {{ (ok : Bool), RET #ok;
        if ok then ownStreamWriter taken true w response ∗ A.remaining names i procedure
        else lost }} := by
  iintro %Φ ⟨#Hflush, Hw, Hleft⟩ HΦ
  icases A.remaining_halves names i procedure $$ Hleft with ⟨Hmine, Hleft⟩
  unfold canFlush
  wp_apply Hflush $$ %response %flushed %false [$Hw Hleft] as %ok Hdone
  · isplitr
    · ipureintro; exact valid
    unfold StreamContract.mayGive StreamContract.ofApp PartsContract.toStream PartsContract.ofApp
      App.answering
    iexists response
    isplitr
    · ipureintro; rfl
    simp only [Bool.false_eq_true, ↓reduceIte]
    iexists procedure
    iframe Hleft
    ipureintro; exact shows
  iapply HΦ
  cases ok with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    iexact Hdone
  | true =>
    simp only [↓reduceIte]
    unfold StreamContract.mayGive StreamContract.ofApp PartsContract.toStream PartsContract.ofApp
      App.answering
    icases Hdone with ⟨Hw, %answer, -, Hleft⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    icases Hleft with ⟨%procedure', Hleft, -⟩
    iframe Hw
    iapply A.remaining_of_halves names i procedure procedure'
    iframe Hmine Hleft

/-- A handler that has nothing left to do but to respond may give its response. -/
theorem ofApp_mayGive (i : ReqId) (r : Wandler.Request) (response : Response) :
    A.remaining (GF := GF) names i (.respond response) ⊢
      (StreamContract.ofApp A names).mayGive i r response true := by
  unfold StreamContract.mayGive StreamContract.ofApp PartsContract.toStream PartsContract.ofApp
    App.answering
  iintro Hleft
  iexists response
  simp only [↓reduceIte]
  iframe Hleft

/-- A handler of the model that does not call `Flush` is one that may. -/
theorem ofApp_isStreamHandler (R : Qp → IProp GF) (h : GoInterfaceOk) :
    isHandlerUsing R (Contract.ofApp A names).pre (Contract.ofApp A names).post h ⊢
      isStreamHandler R (StreamContract.ofApp A names).pre
        (StreamContract.ofApp A names).mayGive h :=
  isStreamHandler_of R _ _ _ h fun i r v => ofApp_mayGive A names i r v

end github_com.iasakura.wandler

end proof

end Perennial
