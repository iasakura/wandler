/-
From proofs in Iris to runs of a program that uses the network and the database.

`DbExecution program store history threads machine` says that `program` can run, from a fresh start
with the database holding `store`, so that the network's record is `history` and the threads are in
the state `threads`. It is `Execution` of `Wandler/App/Adequacy.lean` for a machine with two
extensions. `App.adequacy_database` turns a proof in Iris about a program that serves the
application `A` into statements about these executions. The proof gets `kvStored store`: what the
database holds when the program starts.
-/
module

public import Wandler.App.Adequacy
public import Wandler.Kv.Specs

@[expose] public section

noncomputable section

namespace Wandler

open Perennial Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

/-! ## The machine: a computer with the network and the database -/

@[reducible] def dbExts : GooseExts := ⟨[tcpExt, kvExt]⟩

attribute [local instance] dbExts

@[reducible] def dbExtsSemantics : GooseSemantics := ⟨(tcp_semantics, (kv_semantics, ⟨⟩))⟩

@[reducible] def dbExtsInterp : GooseInterp := ⟨(tcp_interp, (kv_interp, ⟨⟩))⟩

attribute [local instance] dbExtsSemantics dbExtsInterp

theorem dbExts_hasTcp : HasExt tcpExt where
  registered := rfl
  sem_eq := rfl
  interp_eq := rfl

theorem dbExts_hasKv : HasExt kvExt where
  registered := rfl
  sem_eq := rfl
  interp_eq := rfl

attribute [local instance] dbExts_hasTcp dbExts_hasKv

/-- A fresh start with the database holding `store`: one thread, no package initialized, and
nothing received or sent. The heap may hold anything. -/
structure DbFreshStart [lctx : GoLocalContext] (store : KvStore) (σ : state) (g : GlobalState) :
    Prop where
  goLctx : σ.goState.goLctx = lctx
  threads : σ.threads = 1
  packageState : σ.goState.packageState = ∅
  history : extGlobal tcpExt g.globalWorld = []
  database : extGlobal kvExt g.globalWorld = store

/-- `program` can run from a fresh start with the database holding `store` until the network's
record is `history`, and its threads are at `threads`, on the machine `machine`. It need not have
ended. -/
def DbExecution [GoGlobalContext] [GoLocalContext] (program : Expr) (store : KvStore)
    (history : List NetEvent) (threads : List Expr) (machine : CfgState) : Prop :=
  ∃ (σ : state) (g : GlobalState) (steps : Nat) (observations : List Observation),
    DbFreshStart store σ g ∧
    RealNsteps steps ([program], ((σ, g) : CfgState)) observations (threads, machine) ∧
    extGlobal tcpExt machine.2.globalWorld = history

/-! ## Adequacy -/

instance serverDbGpreS : GooseGpreS serverGF where
  goose_preG_iris := ⟨⟨⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩⟩, ⟨⟨4, rfl⟩⟩⟩
  goose_preG_heap := ⟨⟨5, rfl⟩⟩
  goose_preG_proph := ⟨⟨⟨6, rfl⟩⟩⟩
  goosePreGExts := (allGOfSlot 0 rfl, (allGOfSlot 0 rfl, PUnit.unit))
  goose_preG_go_state := ⟨@GhostVarG.mk _ _ ⟨7, rfl⟩⟩
  goosePreGAllG := allGOfSlot 0 rfl

section adequacy
variable [GoGlobalContext] [lctx : GoLocalContext]

omit [GoGlobalContext] lctx in
/-- What the start gives a program: the network's record, and what the database holds. -/
theorem dbStart {GF : BundledGFunctors} [G : GooseGlobalGS .hasLC GF]
    (g : ExtsGlobalState exts) :
    extsGlobalStart (GF := GF) g ⊢
      tcpHalf (extGlobalGS tcpExt) (extGlobal tcpExt g) ∗
      kvHalf (extGlobalGS kvExt) (extGlobal kvExt g) := by
  show iprop(tcpHalf (extGlobalGS tcpExt) (extGlobal tcpExt g) ∗
    (kvHalf (extGlobalGS kvExt) (extGlobal kvExt g) ∗ emp)) ⊢ _
  iintro ⟨Hh, Hs, -⟩
  iframe Hh Hs

/-- If `program` is proved with the resources of the application `A` and what the database holds
when the program starts, then in each of its executions the HTTP history is one that `A` produces,
no thread has panicked, and none is stuck. -/
theorem App.adequacy_database (A : App) [Pos.Countable A.State] [Pos.Countable A.Result]
    (program : Expr) (store : KvStore)
    (proof : ∀ [hG : HeapGS .hasLC serverGF] (names : AppNames),
      hG.goose_localGS.goose_go_local_context = lctx →
      ⊢@{IProp serverGF} httpInv (Contract.ofApp A names).toOrdered -∗ A.isApp names -∗
        A.modelState names A.initial -∗ kvStored store -∗
        ownGoState ∅ -∗ WP program @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }})
    {history : List NetEvent} {threads : List Expr} {machine : CfgState}
    (execution : DbExecution program store history threads machine) :
    (Wf (httpOf history) ∧ A.Produces (httpOf history)) ∧
      ∀ thread ∈ threads, RealNotStuck thread machine ∧ ¬ UnrecoveredPanic thread := by
  obtain ⟨σ, g, n, κs, start, steps, rfl⟩ := execution
  refine A.adequacy_on (GF := serverGF) program σ g ⟨trivial, trivial, trivial⟩
    ⟨trivial, trivial, trivial⟩ start.goLctx start.threads start.packageState
    (fun {_} => kvStored store) ?_ (fun {hG} names sameContext => ?_) steps
  · intro hG
    iintro ⟨Hg, -⟩
    icases dbStart g.globalWorld $$ Hg with ⟨Hh, Hs⟩
    rw [show extGlobal tcpExt g.globalWorld = [] from start.history,
      show extGlobal kvExt g.globalWorld = store from start.database]
    iframe Hh Hs
  · exact proof names sameContext

end adequacy

end Wandler
