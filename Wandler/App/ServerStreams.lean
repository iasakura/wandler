/-
Every execution of a program that calls `Serve` with handlers that may send their response in parts.

`App.adequacy_stream` is `App.adequacy` (`Wandler/App/Adequacy.lean`) with two differences: the
program is proved with the invariant that `Serve` keeps for such handlers, and the conclusion is
about `streamOf`, the history with the parts of responses. Both theorems come from one proof,
`HttpServer.adequacy`. `App.adequacy_stream_all` is the same for a program that calls `ServeAll`,
whose clients speak HTTP/1.1 or HTTP/2: the history with parts is then `streamAllOf`.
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

/-- The server of `ServeAll`, each of whose connections speaks HTTP/1.1 or HTTP/2, as its client
chooses, for handlers that may send their response in parts. -/
def HttpServer.streamsAll [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
    [GoGlobalContext] {GF : BundledGFunctors} (A : App) [Pos.Countable A.State]
    [Pos.Countable A.Result] (limits : Limits) : HttpServer GF A where
  history := historyOf limits H2.hpack
  -- one run of `A` explains them, and the whole messages
  Parts history := A.ProducesStream (streamAllOf limits H2.hpack history)
  invariant names := streamInvAll limits (PartsContract.ofApp A names)
  persistent _ := inferInstance
  start names := by
    iintro Hh Hinv
    ihave Hinv := PartsContract.ofApp_start A names $$ Hinv
    iapply streamInvAll_alloc limits (PartsContract.ofApp A names) $$ Hh Hinv
  good names networkHistory := by
    iintro #Hinv #Happ Hnet
    imod ofApp_stream_good_all A names limits networkHistory $$ Hinv Happ Hnet with %good
    imodintro
    ipureintro
    exact ⟨⟨good.1, wholeOf_streamAllOf limits H2.hpack networkHistory ▸ good.2.onWire⟩, good.2⟩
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

/-- `App.adequacy_stream`, for a program that calls `ServeAll`. Each client may speak HTTP/1.1 or
HTTP/2. -/
theorem App.adequacy_stream_all [GoGlobalContext] [lctx : GoLocalContext] (A : App)
    [Pos.Countable A.State] [Pos.Countable A.Result] (limits : Limits) (program : Expr)
    (proof : ∀ [hG : HeapGS .hasLC serverGF] (names : AppNames),
      hG.goose_localGS.goose_go_local_context = lctx →
      ⊢@{IProp serverGF} streamInvAll limits (PartsContract.ofApp A names) -∗
        A.isApp names -∗
        A.modelState names A.initial -∗
        ownGoState ∅ -∗ WP program @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }})
    {history : List NetEvent} {threads : List Expr} {machine : CfgState}
    (execution : Execution program history threads machine) :
    (Wf (historyOf limits H2.hpack history) ∧
        A.ProducesStream (streamAllOf limits H2.hpack history)) ∧
      ∀ thread ∈ threads, RealNotStuck thread machine ∧ ¬ UnrecoveredPanic thread :=
  have all := (HttpServer.streamsAll A limits).adequacy program proof execution
  ⟨⟨all.1.1.1, all.1.2⟩, all.2⟩

end Wandler
