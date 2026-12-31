/-
From proofs in Iris to runs of a program that uses the network and the database.

`DbExecution program store history threads machine` says that `program` can run, from a fresh start
with the database holding `store`, so that the network's record is `history` and the threads are in
the state `threads`. It is `Execution` of `Wandler/App/Adequacy.lean` for a machine with two
extensions. `DbCrashExecution` is the same for a server that crashes and starts again, any number
of times: a crash ends every thread, and `program` runs again. The record of the network and the
database stay.

`App.adequacy_database` turns a proof in Iris about a program that serves the application `A` into
statements about its executions without crashes. The proof gets `kvDb`: the database when the
program starts.

`App.adequacy_database_crash` is for executions with crashes, and for an application whose state
is in the database. The proof of the program gets the invariant `A.inDatabase` and nothing that a
crash would take away, so it holds of every run. The history of all the runs together is then one
that the model produces: a request that a crash leaves without a response is one that the model
has not answered yet.
-/
module

public import Wandler.App.Adequacy
public import Wandler.App.CrashInvariance
public import Wandler.Kv.App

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

@[reducible] def dbExtsCrashInterp : GooseCrashInterp :=
  ⟨(tcp_crash_interp, (kv_crash_interp, ⟨⟩))⟩

attribute [local instance] dbExtsCrashInterp

/-- A fresh start with the database holding `store`: one thread, no package initialized, nothing
received or sent, and no transaction in doubt. The heap may hold anything. -/
structure DbFreshStart [lctx : GoLocalContext] (store : KvStore) (σ : state) (g : GlobalState) :
    Prop where
  goLctx : σ.goState.goLctx = lctx
  threads : σ.threads = 1
  packageState : σ.goState.packageState = ∅
  history : extGlobal tcpExt g.globalWorld = []
  database : extGlobal kvExt g.globalWorld = { store := store }

/-- `program` can run from a fresh start with the database holding `store` until the network's
record is `history`, and its threads are at `threads`, on the machine `machine`. It need not have
ended. -/
def DbExecution [GoGlobalContext] [GoLocalContext] (program : Expr) (store : KvStore)
    (history : List NetEvent) (threads : List Expr) (machine : CfgState) : Prop :=
  ∃ (σ : state) (g : GlobalState) (steps : Nat) (observations : List Observation),
    DbFreshStart store σ g ∧
    RealNsteps steps ([program], ((σ, g) : CfgState)) observations (threads, machine) ∧
    extGlobal tcpExt machine.2.globalWorld = history

/-- `program` can run from a fresh start with the database holding `store`, crash and start again
any number of times, until the network's record is `history` and the threads of its last run are
at `threads`, on the machine `machine`. -/
def DbCrashExecution [GoGlobalContext] [GoLocalContext] (program : Expr) (store : KvStore)
    (history : List NetEvent) (threads : List Expr) (machine : CfgState) : Prop :=
  ∃ (σ : state) (g : GlobalState) (steps : Nat) (observations : List Observation)
      (crashed : Bool),
    DbFreshStart store σ g ∧
    RealCrashNsteps program steps ([program], ((σ, g) : CfgState)) observations
      (threads, machine) crashed ∧
    extGlobal tcpExt machine.2.globalWorld = history

/-- An execution without crashes is one with crashes. -/
theorem DbExecution.withCrashes [GoGlobalContext] [GoLocalContext] {program : Expr}
    {store : KvStore} {history : List NetEvent} {threads : List Expr} {machine : CfgState}
    (execution : DbExecution program store history threads machine) :
    DbCrashExecution program store history threads machine := by
  obtain ⟨σ, g, n, κs, start, steps, rfl⟩ := execution
  exact ⟨σ, g, n, κs, false, start, .done steps, rfl⟩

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

/-- If `program` is proved with the resources of the application `A` and the database as it is
when the program starts, then in each of its executions the HTTP history is one that `A` produces,
no thread has panicked, and none is stuck. -/
theorem App.adequacy_database (A : App) [Pos.Countable A.State] [Pos.Countable A.Result]
    (program : Expr) (store : KvStore)
    (proof : ∀ [hG : HeapGS .hasLC serverGF] (names : AppNames),
      hG.goose_localGS.goose_go_local_context = lctx →
      ⊢@{IProp serverGF} httpInv (.ofApp A names) -∗ A.isApp names -∗
        A.modelState names A.initial -∗ kvDb { store := store } -∗
        ownGoState ∅ -∗ WP program @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }})
    {history : List NetEvent} {threads : List Expr} {machine : CfgState}
    (execution : DbExecution program store history threads machine) :
    (Wf (httpOf history) ∧ A.Produces (httpOf history)) ∧
      ∀ thread ∈ threads, RealNotStuck thread machine ∧ ¬ UnrecoveredPanic thread := by
  obtain ⟨σ, g, n, κs, start, steps, rfl⟩ := execution
  refine A.adequacy_on (GF := serverGF) program σ g ⟨trivial, trivial, trivial⟩
    ⟨trivial, trivial, trivial⟩ start.goLctx start.threads start.packageState
    (fun {_} => kvDb { store := store }) ?_ (fun {hG} names sameContext => ?_) steps
  · intro hG
    iintro ⟨Hg, -⟩
    icases dbStart g.globalWorld $$ Hg with ⟨Hh, Hs⟩
    rw [show extGlobal tcpExt g.globalWorld = [] from start.history,
      show extGlobal kvExt g.globalWorld = { store := store } from start.database]
    iframe Hh Hs
  · exact proof names sameContext

/-- If the state of the application `A` is in the database, and `program` is proved with what
holds across crashes, the invariants of the framework, of `A` and of the database, then in each
execution of `program` with crashes the HTTP history of all its runs is one that `A` produces, no
thread has panicked, and none is stuck. -/
theorem App.adequacy_database_crash (A : App) [Pos.Countable A.State] [Pos.Countable A.Result]
    (program : Expr) (store : KvStore) (Stores : KvStore → A.State → Prop)
    (stores : Stores store A.initial)
    (proof : ∀ [hG : HeapGS .hasLC serverGF] (names : AppNames),
      hG.goose_localGS.goose_go_local_context = lctx →
      ⊢@{IProp serverGF} httpInv (.ofApp A names) -∗ A.isApp names -∗
        A.inDatabase names Stores -∗
        ownGoState ∅ -∗ WP program @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }})
    {history : List NetEvent} {threads : List Expr} {machine : CfgState}
    (execution : DbCrashExecution program store history threads machine) :
    (Wf (httpOf history) ∧ A.Produces (httpOf history)) ∧
      ∀ thread ∈ threads, RealNotStuck thread machine ∧ ¬ UnrecoveredPanic thread := by
  sorry

end adequacy

end Wandler
