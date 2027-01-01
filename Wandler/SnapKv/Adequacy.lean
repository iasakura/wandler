/-
From proofs in Iris to runs of a program that uses the network and a database with snapshot
isolation.

`SnapExecution program store history threads machine` says that `program` can run, from a fresh
start with the database holding `store`, so that the network's record is `history` and the threads
are in the state `threads`. It is `Execution` of `Wandler/App/Adequacy.lean` for a machine with two
extensions. `App.adequacy_snapshot` turns a proof in Iris about a program that serves the
application `A` into statements about these executions. The proof gets `snapStored`: the state of
the database when the program starts, which holds `store` and has no commit recorded.
-/
module

public import Wandler.App.Adequacy
public import Wandler.SnapKv.Specs

@[expose] public section

noncomputable section

namespace Wandler

open Perennial Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

/-! ## The machine: a computer with the network and the database -/

@[reducible] def snapExts : GooseExts := ⟨[tcpExt, snapExt]⟩

attribute [local instance] snapExts

@[reducible] def snapExtsSemantics : GooseSemantics := ⟨(tcp_semantics, (snap_semantics, ⟨⟩))⟩

@[reducible] def snapExtsInterp : GooseInterp := ⟨(tcp_interp, (snap_interp, ⟨⟩))⟩

attribute [local instance] snapExtsSemantics snapExtsInterp

theorem snapExts_hasTcp : HasExt tcpExt where
  registered := rfl
  sem_eq := rfl
  interp_eq := rfl

theorem snapExts_hasSnap : HasExt snapExt where
  registered := rfl
  sem_eq := rfl
  interp_eq := rfl

attribute [local instance] snapExts_hasTcp snapExts_hasSnap

/-- A fresh start with the database holding `store`: one thread, no package initialized, nothing
received or sent, and no commit recorded. The heap may hold anything. -/
structure SnapFreshStart [lctx : GoLocalContext] (store : SnapStore) (σ : state)
    (g : GlobalState) : Prop where
  goLctx : σ.goState.goLctx = lctx
  threads : σ.threads = 1
  packageState : σ.goState.packageState = ∅
  history : extGlobal tcpExt g.globalWorld = []
  database : extGlobal snapExt g.globalWorld = { store := store, commits := [] }

/-- `program` can run from a fresh start with the database holding `store` until the network's
record is `history`, and its threads are at `threads`, on the machine `machine`. It need not have
ended. -/
def SnapExecution [GoGlobalContext] [GoLocalContext] (program : Expr) (store : SnapStore)
    (history : List NetEvent) (threads : List Expr) (machine : CfgState) : Prop :=
  ∃ (σ : state) (g : GlobalState) (steps : Nat) (observations : List Observation),
    SnapFreshStart store σ g ∧
    RealNsteps steps ([program], ((σ, g) : CfgState)) observations (threads, machine) ∧
    extGlobal tcpExt machine.2.globalWorld = history

/-! ## Adequacy -/

instance serverSnapGpreS : GooseGpreS serverGF where
  goose_preG_iris := ⟨⟨⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩⟩, ⟨⟨4, rfl⟩⟩⟩
  goose_preG_heap := ⟨⟨5, rfl⟩⟩
  goose_preG_proph := ⟨⟨⟨6, rfl⟩⟩⟩
  goosePreGExts := (allGOfSlot 0 rfl, (allGOfSlot 0 rfl, PUnit.unit))
  goose_preG_go_state := ⟨@GhostVarG.mk _ _ ⟨7, rfl⟩⟩
  goosePreGAllG := allGOfSlot 0 rfl

section adequacy
variable [GoGlobalContext] [lctx : GoLocalContext]

omit [GoGlobalContext] lctx in
/-- What the start gives a program: the network's record, and the state of the database. -/
theorem snapStart {GF : BundledGFunctors} [G : GooseGlobalGS .hasLC GF]
    (g : ExtsGlobalState exts) :
    extsGlobalStart (GF := GF) g ⊢
      tcpHalf (extGlobalGS tcpExt) (extGlobal tcpExt g) ∗
      snapHalf (extGlobalGS snapExt) (extGlobal snapExt g) := by
  show iprop(tcpHalf (extGlobalGS tcpExt) (extGlobal tcpExt g) ∗
    (snapHalf (extGlobalGS snapExt) (extGlobal snapExt g) ∗ emp)) ⊢ _
  iintro ⟨Hh, Hs, -⟩
  iframe Hh Hs

/-- `App.adequacy_snapshot`, for any kind of server. -/
theorem HttpServer.adequacy_snapshot {A : App} [Pos.Countable A.State] [Pos.Countable A.Result]
    (server : HttpServer serverGF A) (program : Expr) (store : SnapStore)
    (proof : ∀ [hG : HeapGS .hasLC serverGF] (names : AppNames),
      hG.goose_localGS.goose_go_local_context = lctx →
      ⊢@{IProp serverGF} server.invariant names -∗
        A.isApp names -∗
        A.modelState names A.initial -∗ snapStored { store := store, commits := [] } -∗
        ownGoState ∅ -∗ WP program @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }})
    {history : List NetEvent} {threads : List Expr} {machine : CfgState}
    (execution : SnapExecution program store history threads machine) :
    ((Wf (server.history history) ∧ A.ProducesOnWire (server.history history)) ∧
        PartsFit A.ProducesOnWire (server.stream history)) ∧
      ∀ thread ∈ threads, RealNotStuck thread machine ∧ ¬ UnrecoveredPanic thread := by
  obtain ⟨σ, g, n, κs, start, steps, rfl⟩ := execution
  refine server.adequacy_on program σ g ⟨trivial, trivial, trivial⟩
    ⟨trivial, trivial, trivial⟩ start.goLctx start.threads start.packageState
    (fun {_} => snapStored { store := store, commits := [] }) ?_
    (fun {hG} names sameContext => ?_) steps
  · intro hG
    iintro ⟨Hg, -⟩
    icases snapStart g.globalWorld $$ Hg with ⟨Hh, Hs⟩
    rw [show extGlobal tcpExt g.globalWorld = [] from start.history,
      show extGlobal snapExt g.globalWorld = { store := store, commits := [] } from start.database]
    iframe Hh Hs
  · exact proof names sameContext

/-- If `program` is proved with the resources of the application `A` and the state of the database
when the program starts, then in each of its executions the HTTP history is what clients see of a
history that `A` produces (`App.ProducesOnWire`), no thread has panicked, and none is stuck. -/
theorem App.adequacy_snapshot (A : App) [Pos.Countable A.State] [Pos.Countable A.Result]
    (limits : Limits) (program : Expr) (store : SnapStore)
    (proof : ∀ [hG : HeapGS .hasLC serverGF] (names : AppNames),
      hG.goose_localGS.goose_go_local_context = lctx →
      ⊢@{IProp serverGF} httpInv limits (Contract.ofApp A names).toOrdered.onWire -∗
        A.isApp names -∗
        A.modelState names A.initial -∗ snapStored { store := store, commits := [] } -∗
        ownGoState ∅ -∗ WP program @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }})
    {history : List NetEvent} {threads : List Expr} {machine : CfgState}
    (execution : SnapExecution program store history threads machine) :
    (Wf (httpOf limits history) ∧ A.ProducesOnWire (httpOf limits history)) ∧
      ∀ thread ∈ threads, RealNotStuck thread machine ∧ ¬ UnrecoveredPanic thread :=
  have all := (HttpServer.http1 A limits).adequacy_snapshot program store proof execution
  ⟨all.1.1, all.2⟩

/-- `App.adequacy_snapshot`, for the parts of responses. Whatever a client has of a response,
also of one that never becomes complete, is the beginning of a response that `A` could have given
when the last of it left. -/
theorem App.adequacy_snapshot_parts (A : App) [Pos.Countable A.State] [Pos.Countable A.Result]
    (limits : Limits) (program : Expr) (store : SnapStore)
    (proof : ∀ [hG : HeapGS .hasLC serverGF] (names : AppNames),
      hG.goose_localGS.goose_go_local_context = lctx →
      ⊢@{IProp serverGF} httpInv limits (Contract.ofApp A names).toOrdered.onWire -∗
        A.isApp names -∗
        A.modelState names A.initial -∗ snapStored { store := store, commits := [] } -∗
        ownGoState ∅ -∗ WP program @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }})
    {history : List NetEvent} {threads : List Expr} {machine : CfgState}
    (execution : SnapExecution program store history threads machine) :
    PartsFit A.ProducesOnWire (streamOf limits history) :=
  ((HttpServer.http1 A limits).adequacy_snapshot program store proof execution).1.2

end adequacy

end Wandler
