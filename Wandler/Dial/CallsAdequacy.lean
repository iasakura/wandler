/-
From proofs in Iris to runs of a program whose model calls other servers.

`App.adequacy_calls` is `App.adequacy_dial` with more in its conclusion. It is about the two records
of an execution together: there is one run of the model from which both come, what clients see and
what the program sent to other servers (`App.ProducesWithCalls`). An execution need not have ended,
so this holds at any moment, for example when a response has just left.
-/
module

public import Wandler.Dial.Adequacy
public import Wandler.Dial.App

@[expose] public section

noncomputable section

namespace Wandler

open Perennial Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

theorem callN_sub : (↑callN : CoPset) ⊆ (⊤ ∖ ↑httpN) ∖ ↑appN := by
  unfold callN httpN appN; solve_ndisj

section app
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt dialExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable {State Action Result : Type} [Pos.Countable State] [Pos.Countable Result]
variable {initial : State} {step : State → Action → Result → State → Prop}
  {procedure : Request → Procedure (CallAction Action) (CallResult Result)}
  {environment : WithCalls State → WithCalls State → Prop}

/-- At any moment, the two records are those of one run of the model. -/
theorem App.calls_good (names : CallNames) (limits : Limits) (networkHistory : List NetEvent)
    (dialed : List DialEvent) :
    ⊢ httpInv (GF := GF) limits
        (Contract.ofApp
          (App.withCalls initial step procedure environment) names.app).toOrdered.onWire -∗
      (App.withCalls initial step procedure environment).isApp names.app -∗ callsInv State names -∗
      tcpHalf (extGlobalGS tcpExt) networkHistory -∗
      dialHalf (extGlobalGS dialExt) dialed ={⊤, ∅}=∗
      ⌜Wf (httpOf limits networkHistory) ∧
        (App.withCalls initial step procedure environment).ProducesWithCalls WithCalls.calls
          (httpOf limits networkHistory) (exchanges dialed)⌝ := by
  iintro #Hinv #Happ #Hcalls Hnet Hdial
  iapply httpInv_good limits _ (fun history =>
    (App.withCalls initial step procedure environment).ProducesWithCalls WithCalls.calls history
      (exchanges dialed)) ∅ networkHistory $$ Hinv [Hdial] Hnet
  rw [onWire_inv]
  iintro ⟨%answers, Hanswers, >%Hwire⟩
  rw [Contract.toOrdered_inv, ofApp_inv]
  icases Hanswers with ⟨>Hh, -⟩
  unfold App.isApp callsInv
  imod inv_acc (E := ⊤ ∖ ↑httpN) (N := appN) appN_sub $$ Happ with ⟨>Hbody, -⟩
  imod inv_acc (E := (⊤ ∖ ↑httpN) ∖ ↑appN) (N := callN) callN_sub $$ Hcalls with ⟨>Hmade, -⟩
  unfold App.body callsBody
  icases Hbody with ⟨%H, %stream, %state, %log, Hh', -, Hstate, -, ⟨%trace, %Hrun, %HT, -⟩, -⟩
  icases Hmade with ⟨%value, %calls, %dialed', %unfinished, Hdial', Hstate', -, -, %agree⟩
  icases ghostVar_agree _ _ _ _ _ $$ Hh Hh' with %Heq
  subst Heq
  icases ghostVar_agree _ _ _ _ _ $$ Hstate Hstate' with %Heq
  subst Heq
  icases dialHalf_agree _ _ _ $$ Hdial Hdial' with %Heq
  subst Heq
  iapply fupd_mask_intro_discard Std.LawfulSet.empty_subset
  ipureintro
  exact ⟨trace, _, _, Hrun, by rw [HT]; exact Hwire, agree.carried⟩

end app

section adequacy
attribute [local instance] dialExts dialExtsSemantics dialExtsInterp dialExts_hasTcp dialExts_hasDial

variable [GoGlobalContext] [lctx : GoLocalContext]

omit [GoGlobalContext] lctx in
theorem dialRecords_of_ctx {GF : BundledGFunctors} [G : GooseGlobalGS .hasLC GF]
    (g : ExtsGlobalState exts) :
    extsGlobalCtx (GF := GF) g ⊢
      tcpHalf (extGlobalGS tcpExt) (extGlobal tcpExt g) ∗
      dialHalf (extGlobalGS dialExt) (extGlobal dialExt g) := by
  show iprop(tcpHalf (extGlobalGS tcpExt) (extGlobal tcpExt g) ∗
    (dialHalf (extGlobalGS dialExt) (extGlobal dialExt g) ∗ emp)) ⊢ _
  iintro ⟨Hh, Hs, -⟩
  iframe Hh Hs

/-- If `program` is proved with the resources of a model that calls other servers, then in each of its
executions the HTTP history and the connections that the program opened are those of one run of the
model, no thread has panicked, and none is stuck. -/
theorem App.adequacy_calls {State Action Result : Type} [Pos.Countable State]
    [Pos.Countable Result] (initial : State) (step : State → Action → Result → State → Prop)
    (procedure : Request → Procedure (CallAction Action) (CallResult Result))
    (limits : Limits) (program : Expr)
    (proof : ∀ [hG : HeapGS .hasLC serverGF] (names : CallNames),
      hG.goose_localGS.goose_go_local_context = lctx →
      ⊢@{IProp serverGF} httpInv limits
          (Contract.ofApp (App.withCalls initial step procedure) names.app).toOrdered.onWire -∗
        (App.withCalls initial step procedure).isApp names.app -∗
        callsInv State names -∗ ownState names initial -∗
        ownGoState ∅ -∗ WP program @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }})
    {history : List NetEvent} {dialed : List DialEvent} {threads : List Expr} {machine : CfgState}
    (execution : DialExecution program history dialed threads machine) :
    (Wf (httpOf limits history) ∧
      (App.withCalls initial step procedure).ProducesWithCalls WithCalls.calls
        (httpOf limits history) (exchanges dialed)) ∧
      ∀ thread ∈ threads, RealNotStuck thread machine ∧ ¬ UnrecoveredPanic thread := by
  refine ⟨?_, ?_⟩
  · obtain ⟨σ, g, n, κs, start, steps, rfl, rfl⟩ := execution
    have oneThread := start.threads
    have below : RealThreadsBelow (n + 2) n ([program], ((σ, g) : CfgState)) := by
      intro k κs ρ hk h
      have := real_nsteps_threads h
      simp only at *
      omega
    refine goose_invariance (GF := serverGF) (n + 1) (n + 2) program σ g
      (fun w => Wf (httpOf limits (extGlobal tcpExt w)) ∧
        (App.withCalls initial step procedure).ProducesWithCalls WithCalls.calls
          (httpOf limits (extGlobal tcpExt w)) (exchanges (extGlobal dialExt w)))
      ⟨trivial, trivial, trivial⟩ ⟨trivial, trivial, trivial⟩ ?_ steps (by omega) oneThread below
    intro hG _ _ sameContext
    iintro Hg - Hgs -
    rw [start.packageState]
    icases dialStart g.globalWorld $$ Hg with ⟨Hh, Hdial⟩
    rw [show extGlobal tcpExt g.globalWorld = [] from start.history,
      show extGlobal dialExt g.globalWorld = [] from start.dialed]
    imod (App.withCalls initial step procedure).start with ⟨%app, Hstate, #Happ, Hinv⟩
    rw [← Contract.toOrdered_inv]
    ihave Hinv := onWire_start (Contract.ofApp (App.withCalls initial step procedure)
      app).toOrdered $$ Hinv
    imod httpInv_alloc limits $$ Hh Hinv with #Hhttp
    unfold App.modelState
    imod callsInv_alloc app initial $$ Hdial Hstate with ⟨%names, %same, #Hcalls, Hown⟩
    subst same
    imodintro
    isplitl [Hgs Hown]
    · iapply wp_wand $$ [Hgs Hown]
      · iapply proof names (sameContext.trans start.goLctx) $$ Hhttp Happ Hcalls Hown Hgs
      · iintro %v _; itrivial
    · iintro %w Hw
      icases dialRecords_of_ctx w $$ Hw with ⟨Hh, Hdial⟩
      iapply App.calls_good names limits $$ Hhttp Happ Hcalls Hh Hdial
  · refine (App.adequacy_dial (App.withCalls initial step procedure) limits program
      (fun {hG} app sameContext => ?_) execution).2
    iintro #Hhttp #Happ Hstate Hdial Hgs
    unfold App.modelState
    imod callsInv_alloc app initial $$ Hdial Hstate with ⟨%names, %same, #Hcalls, Hown⟩
    subst same
    iapply proof names sameContext $$ Hhttp Happ Hcalls Hown Hgs

end adequacy

end Wandler
