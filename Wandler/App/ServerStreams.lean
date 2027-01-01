/-
Every execution of a program that calls `Serve` with handlers that may send their response in parts.

`App.adequacy_stream` is `App.adequacy` (`Wandler/App/Adequacy.lean`) with two differences: the
program is proved with the invariant that `Serve` keeps for such handlers, and the conclusion is
about `streamOf`, the history with the parts of responses. Both theorems come from one proof,
`HttpServer.adequacy`.
-/
module

public import Wandler.App.Adequacy
public import Wandler.App.StreamContract

@[expose] public section

noncomputable section

namespace Wandler

open Perennial Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

/-- The server of `Serve`, whose connections speak HTTP/1.1, for handlers that may send their
response in parts. -/
def HttpServer.streams [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
    [GoGlobalContext] {GF : BundledGFunctors} (A : App) [Pos.Countable A.State]
    [Pos.Countable A.Result] (limits : Limits) : HttpServer GF A where
  history := httpOf limits
  -- one run of `A` explains them, and the whole messages
  Parts history := A.ProducesStream (streamOf limits history)
  invariant names := streamInv limits (StreamContract.ofApp A names)
  persistent _ := inferInstance
  start names := by
    iintro Hh Hinv
    ihave Hinv := StreamContract.ofApp_start A names $$ Hinv
    iapply streamInv_alloc limits $$ Hh Hinv
  good names networkHistory := by
    iintro #Hinv #Happ Hnet
    imod ofApp_stream_good A names limits networkHistory $$ Hinv Happ Hnet with %good
    imodintro
    ipureintro
    exact ⟨⟨good.1, wholeOf_streamOf limits networkHistory ▸ good.2.onWire⟩, good.2⟩
  next _ _ _ := .rfl

/-! ## Adequacy -/

attribute [local instance] netExts netExtsSemantics netExtsInterp netExts_hasTcp

/-- If `program` is proved with the resources of the application `A` and the invariant that `Serve`
keeps for handlers that may send their response in parts, then in each of its executions one run of
`A` explains all that clients have: the whole responses, and the parts of those that are not
complete (`App.ProducesStream`). No thread has panicked, and none is stuck. -/
theorem App.adequacy_stream [GoGlobalContext] [lctx : GoLocalContext] (A : App)
    [Pos.Countable A.State] [Pos.Countable A.Result] (limits : Limits) (program : Expr)
    (proof : ∀ [hG : HeapGS .hasLC serverGF] (names : AppNames),
      hG.goose_localGS.goose_go_local_context = lctx →
      ⊢@{IProp serverGF} streamInv limits (StreamContract.ofApp A names) -∗
        A.isApp names -∗
        A.modelState names A.initial -∗
        ownGoState ∅ -∗ WP program @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }})
    {history : List NetEvent} {threads : List Expr} {machine : CfgState}
    (execution : Execution program history threads machine) :
    (Wf (httpOf limits history) ∧ A.ProducesStream (streamOf limits history)) ∧
      ∀ thread ∈ threads, RealNotStuck thread machine ∧ ¬ UnrecoveredPanic thread :=
  have all := (HttpServer.streams A limits).adequacy program proof execution
  ⟨⟨all.1.1.1, all.1.2⟩, all.2⟩

end Wandler
