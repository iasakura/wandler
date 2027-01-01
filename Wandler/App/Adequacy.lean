/-
From proofs in Iris to runs of a program.

`Execution program history threads machine` says that `program` can run, from a fresh start, so that
the network's record is `history` and the threads are in the state `threads`. It is defined by the
operational semantics alone. `App.adequacy` turns a proof in Iris about a program that serves the
application `A` into statements about its executions.

`Execution` and `App.adequacy` are for a machine whose only extension is the network.
`App.adequacy_on` is the same theorem for any machine that has the network, from which
`App.adequacy` follows; `Wandler/Kv/Adequacy.lean` uses it for a machine with a database.
-/
module

public import Perennial.GooseLang.CrashLang
public import Perennial.GooseLang.InitAdequacy
public import Wandler.App.Server

@[expose] public section

noncomputable section

namespace Wandler

open Perennial Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

/-- One slot for each camera that the proofs use, on any machine. -/
def serverGF [GooseExts] : BundledGFunctors := fun
  | 0 => ⟨AllURF⟩
  | 1 => ⟨InvMapF⟩
  | 2 => ⟨constOF CoPsetDisjL⟩
  | 3 => ⟨constOF (DisjointLeibnizSet PosSet)⟩
  | 4 => ⟨Auth.AuthURF (constOF Credit)⟩
  | 5 => ⟨constOF (NaHeapUR Loc val)⟩
  | 6 => ⟨constOF (HeapView proph_id (Agree (DiscreteO (List val))) (GMap proph_id))⟩
  | 7 => ⟨GhostVarF (GMap GoString Bool)⟩
  | _ => ⟨constOF Unit⟩

/-! ## Any machine that has the network

A machine is a list of extensions. The theorem of this section is for any list that has `tcp`:
the proof about the program gets, besides the resources of the application, whatever the other
extensions give a program when it starts (`Start`). -/

section machine
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
variable [GoGlobalContext] [lctx : GoLocalContext]
variable {GF : BundledGFunctors}

omit [GoGlobalContext] lctx in
theorem tcpHalf_of_ctx [G : GooseGlobalGS .hasLC GF] (w : ExtsGlobalState exts) :
    extsGlobalCtx (GF := GF) w ⊢ tcpHalf (extGlobalGS tcpExt) (extGlobal tcpExt w) := by
  iintro Hw
  icases HasExt.globalCtx_acc (X := tcpExt) w $$ Hw with ⟨Hh, -⟩
  iexact Hh

/-- `HttpServer.adequacy`, for a machine with more extensions: `program` starts in the state `σ`
of its machine and `g` of the world, where the extensions are in initial states, and runs to
`threads` and `machine`. `start` says what the start gives: the empty record of the network, and
`Start`. -/
theorem HttpServer.adequacy_on [GooseGpreS GF] {A : App} [Pos.Countable A.State]
    [Pos.Countable A.Result] (server : HttpServer GF A) (program : Expr) (σ : state)
    (g : GlobalState)
    (initGlobal : extsInitgP g.globalWorld) (initLocal : extsInitP σ.world g.globalWorld)
    (goLctx : σ.goState.goLctx = lctx) (oneThread : σ.threads = 1)
    (noPackage : σ.goState.packageState = ∅)
    (Start : ∀ [HeapGS .hasLC GF], IProp GF)
    (start : ∀ [HeapGS .hasLC GF],
      extsGlobalStart (GF := GF) g.globalWorld ∗ extsLocalStart (GF := GF) σ.world ⊢
        tcpHalf (extGlobalGS tcpExt) [] ∗ Start)
    (proof : ∀ [hG : HeapGS .hasLC GF] (names : AppNames),
      hG.goose_localGS.goose_go_local_context = lctx →
      ⊢@{IProp GF} server.invariant names -∗ A.isApp names -∗
        A.modelState names A.initial -∗ Start -∗
        ownGoState ∅ -∗ WP program @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }})
    {steps : Nat} {observations : List Observation} {threads : List Expr} {machine : CfgState}
    (run : RealNsteps steps ([program], ((σ, g) : CfgState)) observations (threads, machine)) :
    ((Wf (server.history (extGlobal tcpExt machine.2.globalWorld)) ∧
        A.ProducesOnWire (server.history (extGlobal tcpExt machine.2.globalWorld))) ∧
        PartsFit A.ProducesOnWire (server.stream (extGlobal tcpExt machine.2.globalWorld))) ∧
      ∀ thread ∈ threads, RealNotStuck thread machine ∧ ¬ UnrecoveredPanic thread := by
  -- the resources of `A`, from the empty record of the network
  have resources [hG : HeapGS .hasLC GF] :
      ⊢@{IProp GF} extsGlobalStart (GF := GF) g.globalWorld -∗
        extsLocalStart (GF := GF) σ.world ={⊤}=∗
        ∃ names : AppNames, server.invariant names ∗
          A.isApp names ∗ A.modelState names A.initial ∗ Start := by
    iintro Hg Hl
    icases start $$ [Hg Hl] with ⟨Hh, Hstart⟩
    · iframe Hg Hl
    imod A.start with ⟨%names, Hstate, #Happ, Hinv⟩
    imod server.start names $$ Hh Hinv with Hhttp
    imodintro
    iexists names
    iframe # ∗
  have below : RealThreadsBelow (steps + 2) steps ([program], ((σ, g) : CfgState)) := by
    intro k κs ρ hk h
    have := real_nsteps_threads h
    simp only at *
    omega
  refine ⟨?_, ?_⟩
  · refine goose_invariance (GF := GF) (steps + 1) (steps + 2) program σ g
      (fun w => (Wf (server.history (extGlobal tcpExt w)) ∧
        A.ProducesOnWire (server.history (extGlobal tcpExt w))) ∧
        PartsFit A.ProducesOnWire (server.stream (extGlobal tcpExt w)))
      initGlobal initLocal ?_ run (by omega) oneThread below
    intro hG _ _ Hlctx
    iintro Hg Hl Hgs _
    rw [noPackage]
    imod resources $$ Hg Hl with ⟨%names, #Hhttp, #Happ, Hstate, Hstart⟩
    imodintro
    isplitl [Hgs Hstate Hstart]
    · iapply wp_wand $$ [Hgs Hstate Hstart]
      · iapply proof names (Hlctx.trans goLctx) $$ Hhttp Happ Hstate Hstart Hgs
      · iintro %v _; itrivial
    · iintro %w Hw
      ihave Hw := tcpHalf_of_ctx w $$ Hw
      iapply server.good names $$ Hhttp Happ Hw
  · have := goose_adequacy (GF := GF) (steps + 1) (steps + 2) program σ g (fun v => v = #())
      (fun p h => intoVal_ne_PanicV () p h.symm)
      initGlobal initLocal ?_ steps observations threads machine run (by omega)
      oneThread below
    · exact fun thread h => ⟨this.2.1 thread h, this.2.2 thread h⟩
    intro hG _ _ Hlctx
    iintro Hg Hl Hgs _
    rw [noPackage]
    imod resources $$ Hg Hl with ⟨%names, #Hhttp, #Happ, Hstate, Hstart⟩
    imodintro
    iapply proof names (Hlctx.trans goLctx) $$ Hhttp Happ Hstate Hstart Hgs

/-- `App.adequacy`, for a machine with more extensions. -/
theorem App.adequacy_on [GooseGpreS GF] (A : App) [Pos.Countable A.State]
    [Pos.Countable A.Result] (limits : Limits) (program : Expr) (σ : state) (g : GlobalState)
    (initGlobal : extsInitgP g.globalWorld) (initLocal : extsInitP σ.world g.globalWorld)
    (goLctx : σ.goState.goLctx = lctx) (oneThread : σ.threads = 1)
    (noPackage : σ.goState.packageState = ∅)
    (Start : ∀ [HeapGS .hasLC GF], IProp GF)
    (start : ∀ [HeapGS .hasLC GF],
      extsGlobalStart (GF := GF) g.globalWorld ∗ extsLocalStart (GF := GF) σ.world ⊢
        tcpHalf (extGlobalGS tcpExt) [] ∗ Start)
    (proof : ∀ [hG : HeapGS .hasLC GF] (names : AppNames),
      hG.goose_localGS.goose_go_local_context = lctx →
      ⊢@{IProp GF} httpInv limits (Contract.ofApp A names).toOrdered.onWire -∗ A.isApp names -∗
        A.modelState names A.initial -∗ Start -∗
        ownGoState ∅ -∗ WP program @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }})
    {steps : Nat} {observations : List Observation} {threads : List Expr} {machine : CfgState}
    (run : RealNsteps steps ([program], ((σ, g) : CfgState)) observations (threads, machine)) :
    (Wf (httpOf limits (extGlobal tcpExt machine.2.globalWorld)) ∧
        A.ProducesOnWire (httpOf limits (extGlobal tcpExt machine.2.globalWorld))) ∧
      ∀ thread ∈ threads, RealNotStuck thread machine ∧ ¬ UnrecoveredPanic thread :=
  have all := (HttpServer.http1 A limits).adequacy_on program σ g initGlobal initLocal goLctx
    oneThread noPackage Start start proof run
  ⟨all.1.1, all.2⟩

end machine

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

/-- `App.adequacy`, for any kind of server. -/
theorem HttpServer.adequacy {A : App} [Pos.Countable A.State] [Pos.Countable A.Result]
    (server : HttpServer serverGF A) (program : Expr)
    (proof : ∀ [hG : HeapGS .hasLC serverGF] (names : AppNames),
      hG.goose_localGS.goose_go_local_context = lctx →
      ⊢@{IProp serverGF} server.invariant names -∗
        A.isApp names -∗
        A.modelState names A.initial -∗
        ownGoState ∅ -∗ WP program @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }})
    {history : List NetEvent} {threads : List Expr} {machine : CfgState}
    (execution : Execution program history threads machine) :
    ((Wf (server.history history) ∧ A.ProducesOnWire (server.history history)) ∧
        PartsFit A.ProducesOnWire (server.stream history)) ∧
      ∀ thread ∈ threads, RealNotStuck thread machine ∧ ¬ UnrecoveredPanic thread := by
  obtain ⟨σ, g, n, κs, start, steps, rfl⟩ := execution
  refine server.adequacy_on program σ g ⟨trivial, trivial⟩ ⟨trivial, trivial⟩
    start.goLctx start.threads start.packageState (fun {_} => iprop(True)) ?_
    (fun {hG} names sameContext => ?_) steps
  · intro hG
    iintro ⟨Hg, -⟩
    ihave Hh := netHistory_start g.globalWorld $$ Hg
    rw [show extGlobal tcpExt g.globalWorld = [] from start.history]
    iframe Hh
  · iintro Hhttp Happ Hstate - Hgs
    iapply proof names sameContext $$ Hhttp Happ Hstate Hgs

/-- If `program` is proved with the resources of the application `A`, then in each of its
executions the HTTP history is what clients see of a history that `A` produces
(`App.ProducesOnWire`), no thread has panicked, and none is stuck. -/
theorem App.adequacy (A : App) [Pos.Countable A.State] [Pos.Countable A.Result]
    (limits : Limits) (program : Expr)
    (proof : ∀ [hG : HeapGS .hasLC serverGF] (names : AppNames),
      hG.goose_localGS.goose_go_local_context = lctx →
      ⊢@{IProp serverGF} httpInv limits (Contract.ofApp A names).toOrdered.onWire -∗
        A.isApp names -∗
        A.modelState names A.initial -∗
        ownGoState ∅ -∗ WP program @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }})
    {history : List NetEvent} {threads : List Expr} {machine : CfgState}
    (execution : Execution program history threads machine) :
    (Wf (httpOf limits history) ∧ A.ProducesOnWire (httpOf limits history)) ∧
      ∀ thread ∈ threads, RealNotStuck thread machine ∧ ¬ UnrecoveredPanic thread :=
  have all := (HttpServer.http1 A limits).adequacy program proof execution
  ⟨all.1.1, all.2⟩

/-- `App.adequacy`, for the parts of responses. Whatever a client has of a response,
also of one that never becomes complete, is the beginning of a response that `A` could have given
when the last of it left. -/
theorem App.adequacy_parts (A : App) [Pos.Countable A.State] [Pos.Countable A.Result]
    (limits : Limits) (program : Expr)
    (proof : ∀ [hG : HeapGS .hasLC serverGF] (names : AppNames),
      hG.goose_localGS.goose_go_local_context = lctx →
      ⊢@{IProp serverGF} httpInv limits (Contract.ofApp A names).toOrdered.onWire -∗
        A.isApp names -∗
        A.modelState names A.initial -∗
        ownGoState ∅ -∗ WP program @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }})
    {history : List NetEvent} {threads : List Expr} {machine : CfgState}
    (execution : Execution program history threads machine) :
    PartsFit A.ProducesOnWire (streamOf limits history) :=
  ((HttpServer.http1 A limits).adequacy program proof execution).1.2

end adequacy

end Wandler
