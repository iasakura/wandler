/-
From proofs in Iris to runs of a program.

`Execution program history threads machine` says that `program` can run, from a fresh start, so that
the network's record is `history` and the threads are in the state `threads`. It is defined by the
operational semantics alone. `App.adequacy` turns a proof in Iris about a program that serves the
application `A` into statements about its executions.
-/
module

public import Perennial.GooseLang.CrashLang
public import Perennial.GooseLang.InitAdequacy
public import Wandler.App.Wire

@[expose] public section

noncomputable section

namespace Wandler

open Perennial Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

/-! ## The machine: a computer whose only extension is the network -/

@[reducible] def netExts : GooseExts := ⟨[tcpExt]⟩

attribute [local instance] netExts

@[reducible] def netExtsSemantics : GooseSemantics := ⟨(tcp_semantics, ⟨⟩)⟩

@[reducible] def netExtsInterp : GooseInterp := ⟨(tcp_interp, ⟨⟩)⟩

attribute [local instance] netExtsSemantics netExtsInterp

theorem netExts_hasTcp : HasExt tcpExt where
  registered := rfl
  sem_eq := rfl
  interp_eq := rfl

attribute [local instance] netExts_hasTcp

/-- The network's record. -/
def netHistory (g : GlobalState) : List NetEvent := extGlobal tcpExt g.globalWorld

/-- A fresh start: one thread, no package initialized, and nothing received or sent. The heap may
hold anything: a program that is proved does not look at what it did not allocate. -/
structure FreshStart [lctx : GoLocalContext] (σ : state) (g : GlobalState) : Prop where
  goLctx : σ.goState.goLctx = lctx
  threads : σ.threads = 1
  packageState : σ.goState.packageState = ∅
  history : netHistory g = []

/-- `program` can run from a fresh start until the network's record is `history`, and its threads
are at `threads`, on the machine `machine`. It need not have ended. -/
def Execution [GoGlobalContext] [GoLocalContext] (program : Expr) (history : List NetEvent)
    (threads : List Expr) (machine : CfgState) : Prop :=
  ∃ (σ : state) (g : GlobalState) (steps : Nat) (observations : List Observation),
    FreshStart σ g ∧
    RealNsteps steps ([program], ((σ, g) : CfgState)) observations (threads, machine) ∧
    netHistory machine.2 = history

/-! ## Adequacy -/

/-- One slot for each camera that the proofs use. -/
def serverGF : BundledGFunctors := fun
  | 0 => ⟨AllURF⟩
  | 1 => ⟨InvMapF⟩
  | 2 => ⟨constOF CoPsetDisjL⟩
  | 3 => ⟨constOF (DisjointLeibnizSet PosSet)⟩
  | 4 => ⟨Auth.AuthURF (constOF Credit)⟩
  | 5 => ⟨constOF (NaHeapUR Loc val)⟩
  | 6 => ⟨constOF (HeapView proph_id (Agree (DiscreteO (List val))) (GMap proph_id))⟩
  | 7 => ⟨GhostVarF (GMap GoString Bool)⟩
  | _ => ⟨constOF Unit⟩

instance serverGpreS : GooseGpreS serverGF where
  goose_preG_iris := ⟨⟨⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩⟩, ⟨⟨4, rfl⟩⟩⟩
  goose_preG_heap := ⟨⟨5, rfl⟩⟩
  goose_preG_proph := ⟨⟨⟨6, rfl⟩⟩⟩
  goosePreGExts := (allGOfSlot 0 rfl, PUnit.unit)
  goose_preG_go_state := ⟨@GhostVarG.mk _ _ ⟨7, rfl⟩⟩
  goosePreGAllG := allGOfSlot 0 rfl

section adequacy
variable [GoGlobalContext] [lctx : GoLocalContext]

omit [GoGlobalContext] lctx in
theorem netHistory_start {GF : BundledGFunctors} [G : GooseGlobalGS .hasLC GF]
    (g : ExtsGlobalState exts) :
    extsGlobalStart (GF := GF) g ⊢ tcpHalf (extGlobalGS tcpExt) (extGlobal tcpExt g) :=
  sep_elim_left

omit [GoGlobalContext] lctx in
theorem netHistory_ctx {GF : BundledGFunctors} [G : GooseGlobalGS .hasLC GF]
    (g : ExtsGlobalState exts) :
    extsGlobalCtx (GF := GF) g ⊢ tcpHalf (extGlobalGS tcpExt) (extGlobal tcpExt g) :=
  sep_elim_left

/-- If `program` is proved with the resources of the application `A`, then in each of its
executions the HTTP history is what clients see of a history that `A` produces
(`App.ProducesOnWire`), no thread has panicked, and none is stuck. -/
theorem App.adequacy (A : App) [Pos.Countable A.State] [Pos.Countable A.Result] (program : Expr)
    (proof : ∀ [hG : HeapGS .hasLC serverGF] (names : AppNames),
      hG.goose_localGS.goose_go_local_context = lctx →
      ⊢@{IProp serverGF} httpInv (Contract.ofApp A names).onWire -∗ A.isApp names -∗
        A.modelState names A.initial -∗
        ownGoState ∅ -∗ WP program @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }})
    {history : List NetEvent} {threads : List Expr} {machine : CfgState}
    (execution : Execution program history threads machine) :
    (Wf (httpOf history) ∧ A.ProducesOnWire (httpOf history)) ∧
      ∀ thread ∈ threads, RealNotStuck thread machine ∧ ¬ UnrecoveredPanic thread := by
  obtain ⟨σ, g, n, κs, start, steps, rfl⟩ := execution
  -- the resources of `A`, from the empty record of the network
  have resources [hG : HeapGS .hasLC serverGF] :
      ⊢@{IProp serverGF} extsGlobalStart (GF := serverGF) g.globalWorld ={⊤}=∗
        ∃ names : AppNames, httpInv (Contract.ofApp A names).onWire ∗ A.isApp names ∗
          A.modelState names A.initial := by
    iintro Hg
    ihave Hh := netHistory_start g.globalWorld $$ Hg
    rw [show extGlobal tcpExt g.globalWorld = [] from start.history]
    imod A.start with ⟨%names, Hstate, #Happ, Hinv⟩
    ihave Hinv := onWire_start (Contract.ofApp A names) $$ Hinv
    imod httpInv_alloc $$ Hh Hinv with Hhttp
    imodintro
    iexists names
    iframe # ∗
  have below : RealThreadsBelow (n + 2) n ([program], ((σ, g) : CfgState)) := by
    intro k κs ρ hk h
    have := real_nsteps_threads h
    have := start.threads
    simp only at *
    omega
  refine ⟨?_, ?_⟩
  · refine goose_invariance (GF := serverGF) (n + 1) (n + 2) program σ g
      (fun w => Wf (httpOf (extGlobal tcpExt w)) ∧
        A.ProducesOnWire (httpOf (extGlobal tcpExt w)))
      ⟨trivial, trivial⟩ ⟨trivial, trivial⟩ ?_ steps (by omega) start.threads below
    intro hG _ _ Hlctx
    iintro Hg _ Hgs _
    rw [start.packageState]
    imod resources $$ Hg with ⟨%names, #Hhttp, #Happ, Hstate⟩
    imodintro
    isplitl [Hgs Hstate]
    · iapply wp_wand $$ [Hgs Hstate]
      · iapply proof names (Hlctx.trans start.goLctx) $$ Hhttp Happ Hstate Hgs
      · iintro %v _; itrivial
    · iintro %w Hw
      ihave Hw := netHistory_ctx w $$ Hw
      iapply ofApp_wire_good A names $$ Hhttp Happ Hw
  · have := goose_adequacy (GF := serverGF) (n + 1) (n + 2) program σ g (fun v => v = #())
      (fun p h => intoVal_ne_PanicV () p h.symm)
      ⟨trivial, trivial⟩ ⟨trivial, trivial⟩ ?_ n κs threads machine steps (by omega)
      start.threads below
    · exact fun thread h => ⟨this.2.1 thread h, this.2.2 thread h⟩
    intro hG _ _ Hlctx
    iintro Hg _ Hgs _
    rw [start.packageState]
    imod resources $$ Hg with ⟨%names, #Hhttp, #Happ, Hstate⟩
    imodintro
    iapply proof names (Hlctx.trans start.goLctx) $$ Hhttp Happ Hstate Hgs

end adequacy

end Wandler
