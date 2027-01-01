/-
From proofs in Iris to runs of a program that uses the network and the clock.

`ClockExecution program history threads machine` says that `program` can run, from a fresh start, so
that the network's record is `history` and the threads are in the state `threads`. It is `Execution`
of `Wandler/App/Adequacy.lean` for a machine with three extensions: the network, the computer's
clocks, and the reflection that Go's package time uses through package errors.
`App.adequacy_clock` turns a proof in Iris about a program that serves the application `A` into
statements about these executions.

What the clocks do is up to the machine, within Perennial's model of them: the date may be anything
at any time, and the monotonic clock never goes back, but may stand still.
-/
module

public import Perennial.GooseLang.Ext.Clock.Specs
public import Perennial.GooseLang.Ext.Reflect.Specs
public import Wandler.App.Adequacy

@[expose] public section

noncomputable section

namespace Wandler

open Perennial Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

/-! ## The machine: a computer with the network and the clock -/

@[reducible] def clockExts : GooseExts := ⟨[tcpExt, clockExt, reflectExt]⟩

attribute [local instance] clockExts

@[reducible] def clockExtsSemantics : GooseSemantics :=
  ⟨(tcp_semantics, (clock_semantics, (reflect_semantics, ⟨⟩)))⟩

@[reducible] def clockExtsInterp : GooseInterp :=
  ⟨(tcp_interp, (clock_interp, (reflect_interp, ⟨⟩)))⟩

attribute [local instance] clockExtsSemantics clockExtsInterp

theorem clockExts_hasTcp : HasExt tcpExt where
  registered := rfl
  sem_eq := rfl
  interp_eq := rfl

theorem clockExts_hasClock : HasExt clockExt where
  registered := rfl
  sem_eq := rfl
  interp_eq := rfl

theorem clockExts_hasReflect : HasExt reflectExt where
  registered := rfl
  sem_eq := rfl
  interp_eq := rfl

attribute [local instance] clockExts_hasTcp clockExts_hasClock clockExts_hasReflect

/-- A fresh start: one thread, no package initialized, and nothing received or sent. The heap may
hold anything, and the clocks may show anything. -/
structure ClockFreshStart [lctx : GoLocalContext] (σ : state) (g : GlobalState) : Prop where
  goLctx : σ.goState.goLctx = lctx
  threads : σ.threads = 1
  packageState : σ.goState.packageState = ∅
  history : extGlobal tcpExt g.globalWorld = []

/-- `program` can run from a fresh start until the network's record is `history`, and its threads
are at `threads`, on the machine `machine`. It need not have ended. -/
def ClockExecution [GoGlobalContext] [GoLocalContext] (program : Expr) (history : List NetEvent)
    (threads : List Expr) (machine : CfgState) : Prop :=
  ∃ (σ : state) (g : GlobalState) (steps : Nat) (observations : List Observation),
    ClockFreshStart σ g ∧
    RealNsteps steps ([program], ((σ, g) : CfgState)) observations (threads, machine) ∧
    extGlobal tcpExt machine.2.globalWorld = history

/-! ## Adequacy -/

instance serverClockGpreS : GooseGpreS serverGF where
  goose_preG_iris := ⟨⟨⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩⟩, ⟨⟨4, rfl⟩⟩⟩
  goose_preG_heap := ⟨⟨5, rfl⟩⟩
  goose_preG_proph := ⟨⟨⟨6, rfl⟩⟩⟩
  goosePreGExts := (allGOfSlot 0 rfl, (allGOfSlot 0 rfl, ((), PUnit.unit)))
  goose_preG_go_state := ⟨@GhostVarG.mk _ _ ⟨7, rfl⟩⟩
  goosePreGAllG := allGOfSlot 0 rfl

section adequacy
variable [GoGlobalContext] [lctx : GoLocalContext]

omit [GoGlobalContext] lctx in
theorem clockStart {GF : BundledGFunctors} [G : GooseGlobalGS .hasLC GF]
    (g : ExtsGlobalState exts) :
    extsGlobalStart (GF := GF) g ⊢ tcpHalf (extGlobalGS tcpExt) (extGlobal tcpExt g) :=
  sep_elim_left

/-- `App.adequacy_clock`, for any kind of server. -/
theorem HttpServer.adequacy_clock {A : App} [Pos.Countable A.State] [Pos.Countable A.Result]
    (server : HttpServer serverGF A) (program : Expr)
    (proof : ∀ [hG : HeapGS .hasLC serverGF] (names : AppNames),
      hG.goose_localGS.goose_go_local_context = lctx →
      ⊢@{IProp serverGF} server.invariant names -∗
        A.isApp names -∗
        A.modelState names A.initial -∗
        ownGoState ∅ -∗ WP program @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }})
    {history : List NetEvent} {threads : List Expr} {machine : CfgState}
    (execution : ClockExecution program history threads machine) :
    ((Wf (server.history history) ∧ A.ProducesOnWire (server.history history)) ∧
        PartsFit A.ProducesOnWire (server.stream history)) ∧
      ∀ thread ∈ threads, RealNotStuck thread machine ∧ ¬ UnrecoveredPanic thread := by
  obtain ⟨σ, g, n, κs, start, steps, rfl⟩ := execution
  refine server.adequacy_on program σ g ⟨trivial, trivial, trivial, trivial⟩
    ⟨trivial, trivial, trivial, trivial⟩ start.goLctx start.threads start.packageState
    (fun {_} => iprop(True)) ?_ (fun {hG} names sameContext => ?_) steps
  · intro hG
    iintro ⟨Hg, -⟩
    ihave Hh := clockStart g.globalWorld $$ Hg
    rw [show extGlobal tcpExt g.globalWorld = [] from start.history]
    iframe Hh
  · iintro Hhttp Happ Hstate - Hgs
    iapply proof names sameContext $$ Hhttp Happ Hstate Hgs

/-- If `program` is proved with the resources of the application `A`, then in each of its executions
the HTTP history is what clients see of a history that `A` produces (`App.ProducesOnWire`), no
thread has panicked, and none is stuck. -/
theorem App.adequacy_clock (A : App) [Pos.Countable A.State] [Pos.Countable A.Result]
    (limits : Limits) (program : Expr)
    (proof : ∀ [hG : HeapGS .hasLC serverGF] (names : AppNames),
      hG.goose_localGS.goose_go_local_context = lctx →
      ⊢@{IProp serverGF} httpInv limits (Contract.ofApp A names).toOrdered.onWire -∗
        A.isApp names -∗
        A.modelState names A.initial -∗
        ownGoState ∅ -∗ WP program @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }})
    {history : List NetEvent} {threads : List Expr} {machine : CfgState}
    (execution : ClockExecution program history threads machine) :
    (Wf (httpOf limits history) ∧ A.ProducesOnWire (httpOf limits history)) ∧
      ∀ thread ∈ threads, RealNotStuck thread machine ∧ ¬ UnrecoveredPanic thread :=
  have all := (HttpServer.http1 A limits).adequacy_clock program proof execution
  ⟨all.1.1, all.2⟩

/-- `App.adequacy_clock`, for the parts of responses. Whatever a client has of a response,
also of one that never becomes complete, is the beginning of a response that `A` could have given
when the last of it left. -/
theorem App.adequacy_clock_parts (A : App) [Pos.Countable A.State] [Pos.Countable A.Result]
    (limits : Limits) (program : Expr)
    (proof : ∀ [hG : HeapGS .hasLC serverGF] (names : AppNames),
      hG.goose_localGS.goose_go_local_context = lctx →
      ⊢@{IProp serverGF} httpInv limits (Contract.ofApp A names).toOrdered.onWire -∗
        A.isApp names -∗
        A.modelState names A.initial -∗
        ownGoState ∅ -∗ WP program @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }})
    {history : List NetEvent} {threads : List Expr} {machine : CfgState}
    (execution : ClockExecution program history threads machine) :
    PartsFit A.ProducesOnWire (streamOf limits history) :=
  ((HttpServer.http1 A limits).adequacy_clock program proof execution).1.2

end adequacy

end Wandler
