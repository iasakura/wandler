/-
Every execution of a program that calls `ServeAll`, for clients that speak HTTP/1.1 or HTTP/2.

`App.adequacy_all` is `App.adequacy` (`Wandler/App/Adequacy.lean`) with two differences: the program
is proved with the invariant that `ServeAll` keeps, `httpInvAll`, and the conclusion is about
`historyOf`, which reads each connection in the version that its client speaks. Both theorems come
from one proof, `HttpServer.adequacy`. `App.adequacy_parts_all` is `App.adequacy_parts` in the same
way. `Wandler/Kv/ServerAll.lean` has the same for a machine with a
database, with crashes and with several nodes.
-/
module

public import Wandler.App.Adequacy
public import Wandler.Framework.All

@[expose] public section

noncomputable section

namespace Wandler

open Perennial Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

section server
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
variable [go_gctx : GoGlobalContext] {GF : BundledGFunctors}

/-- `ofApp_wire_good_parts`, for the invariant that `ServeAll` keeps. -/
theorem ofApp_wire_good_parts_all [hG : HeapGS .hasLC GF] (A : App) [Pos.Countable A.State]
    [Pos.Countable A.Result] (names : AppNames) (limits : Limits)
    (networkHistory : List NetEvent) :
    ⊢ httpInvAll (GF := GF) limits (Contract.ofApp A names).onWire -∗
      A.isApp names -∗
      tcpHalf (extGlobalGS tcpExt) networkHistory ={⊤, ∅}=∗
      ⌜(Wf (historyOf limits H2.hpack networkHistory) ∧
          A.ProducesOnWire (historyOf limits H2.hpack networkHistory)) ∧
        PartsFit A.ProducesOnWire (streamAllOf limits H2.hpack networkHistory)⌝ := by
  iintro #Hinv #Happ Hnet
  imod httpInvAll_good_parts limits _ A.ProducesOnWire ∅ networkHistory $$ Hinv [] Hnet with %good
  · rw [Contract.onWire_inv]
    iapply ofApp_wire_produces A names $$ Happ
  imodintro
  ipureintro
  exact ⟨good.1, good.2.mono fun _ => ofApp_wire_possible A names⟩

/-- The server of `ServeAll`, each of whose connections speaks HTTP/1.1 or HTTP/2, as its client
chooses. -/
def HttpServer.all (A : App) [Pos.Countable A.State] [Pos.Countable A.Result] (limits : Limits) :
    HttpServer GF A where
  history := historyOf limits H2.hpack
  -- each part belongs to a response that `A` could have given when it left
  Parts history := PartsFit A.ProducesOnWire (streamAllOf limits H2.hpack history)
  invariant names := httpInvAll limits (Contract.ofApp A names).onWire
  persistent _ := inferInstance
  start names := by
    iintro Hh Hinv
    ihave Hinv := Contract.onWire_start (Contract.ofApp A names) $$ Hinv
    iapply httpInvAll_alloc limits $$ Hh Hinv
  good names := ofApp_wire_good_parts_all A names limits
  next _ _ _ := .rfl

end server

/-! ## Adequacy -/

attribute [local instance] netExts netExtsSemantics netExtsInterp netExts_hasTcp

/-- If `program` is proved with the resources of the application `A` and the invariant that
`ServeAll` keeps, then in each of its executions the HTTP history is what clients see of a history
that `A` produces (`App.ProducesOnWire`), no thread has panicked, and none is stuck. Each client may
speak HTTP/1.1 or HTTP/2. -/
theorem App.adequacy_all [GoGlobalContext] [lctx : GoLocalContext] (A : App)
    [Pos.Countable A.State] [Pos.Countable A.Result] (limits : Limits) (program : Expr)
    (proof : ∀ [hG : HeapGS .hasLC serverGF] (names : AppNames),
      hG.goose_localGS.goose_go_local_context = lctx →
      ⊢@{IProp serverGF} httpInvAll limits (Contract.ofApp A names).onWire -∗
        A.isApp names -∗
        A.modelState names A.initial -∗
        ownGoState ∅ -∗ WP program @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }})
    {history : List NetEvent} {threads : List Expr} {machine : CfgState}
    (execution : Execution program history threads machine) :
    (Wf (historyOf limits H2.hpack history) ∧
        A.ProducesOnWire (historyOf limits H2.hpack history)) ∧
      ∀ thread ∈ threads, RealNotStuck thread machine ∧ ¬ UnrecoveredPanic thread :=
  have all := (HttpServer.all A limits).adequacy program proof execution
  ⟨all.1.1, all.2⟩

/-- `App.adequacy_all`, for the parts of responses. Whatever a client has of a response, also of one
that never becomes complete, is the beginning of a response that `A` could have given when the last
of it left. -/
theorem App.adequacy_parts_all [GoGlobalContext] [lctx : GoLocalContext] (A : App)
    [Pos.Countable A.State] [Pos.Countable A.Result] (limits : Limits) (program : Expr)
    (proof : ∀ [hG : HeapGS .hasLC serverGF] (names : AppNames),
      hG.goose_localGS.goose_go_local_context = lctx →
      ⊢@{IProp serverGF} httpInvAll limits (Contract.ofApp A names).onWire -∗
        A.isApp names -∗
        A.modelState names A.initial -∗
        ownGoState ∅ -∗ WP program @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }})
    {history : List NetEvent} {threads : List Expr} {machine : CfgState}
    (execution : Execution program history threads machine) :
    PartsFit A.ProducesOnWire (streamAllOf limits H2.hpack history) :=
  ((HttpServer.all A limits).adequacy program proof execution).1.2

end Wandler
