/-
Every execution of a program that calls `ServeAll` and uses the database: `App.adequacy_database`,
`App.adequacy_database_crash` and `App.adequacy_database_nodes` for clients that speak HTTP/1.1 or
HTTP/2. As in `Wandler/App/ServerAll.lean`, the program is proved with `httpInvAll`, the conclusion
is about `historyOf`, and the proofs are those of `Serve`.
-/
module

public import Wandler.App.ServerAll
public import Wandler.Kv.Nodes

@[expose] public section

noncomputable section

namespace Wandler

open Perennial Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

attribute [local instance] dbExts dbExtsSemantics dbExtsInterp dbExts_hasTcp dbExts_hasKv
  dbExtsCrashInterp

variable [GoGlobalContext] [lctx : GoLocalContext]

/-- `App.adequacy_all`, for a program that also gets the database as it is when the program
starts. -/
theorem App.adequacy_database_all (A : App) [Pos.Countable A.State] [Pos.Countable A.Result]
    (limits : Limits) (program : Expr) (store : KvStore)
    (proof : ∀ [hG : HeapGS .hasLC serverGF] (names : AppNames),
      hG.goose_localGS.goose_go_local_context = lctx →
      ⊢@{IProp serverGF} httpInvAll limits (Contract.ofApp A names).onWire -∗
        A.isApp names -∗
        A.modelState names A.initial -∗ kvDb { store := store } -∗
        ownGoState ∅ -∗ WP program @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }})
    {history : List NetEvent} {threads : List Expr} {machine : CfgState}
    (execution : DbExecution program store history threads machine) :
    (Wf (historyOf limits H2.hpack history) ∧
        A.ProducesOnWire (historyOf limits H2.hpack history)) ∧
      ∀ thread ∈ threads, RealNotStuck thread machine ∧ ¬ UnrecoveredPanic thread :=
  have all := (HttpServer.all A limits).adequacy_database program store proof execution
  ⟨all.1.1, all.2⟩

/-- If the state of the application `A` is in the database, and `program` is proved with what
holds across crashes, the invariants of `ServeAll`, of `A` and of the database, then in each
execution of `program` with crashes the HTTP history of all its runs is what clients see of a
history that `A` produces, no thread has panicked, and none is stuck. Each client may speak HTTP/1.1
or HTTP/2. -/
theorem App.adequacy_database_crash_all (A : App) [Pos.Countable A.State]
    [Pos.Countable A.Result] (limits : Limits) (program : Expr) (store : KvStore)
    (Stores : KvStore → A.State → Prop) (stores : Stores store A.initial)
    (proof : ∀ [hG : HeapGS .hasLC serverGF] (names : AppNames),
      hG.goose_localGS.goose_go_local_context = lctx →
      ⊢@{IProp serverGF} httpInvAll limits (Contract.ofApp A names).onWire -∗
        A.isApp names -∗
        A.inDatabase names Stores -∗
        ownGoState ∅ -∗ WP program @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }})
    {history : List NetEvent} {threads : List Expr} {machine : CfgState}
    (execution : DbCrashExecution program store history threads machine) :
    (Wf (historyOf limits H2.hpack history) ∧
        A.ProducesOnWire (historyOf limits H2.hpack history)) ∧
      ∀ thread ∈ threads, RealNotStuck thread machine ∧ ¬ UnrecoveredPanic thread :=
  have all := (HttpServer.all A limits).adequacy_database_crash program store Stores stores
    proof execution
  ⟨all.1.1, all.2⟩

/-- `App.adequacy_database_crash_all`, for several nodes that share the database: the HTTP history
of all the nodes and all their runs together is what clients see of a history that `A` produces,
no thread of any node has panicked, and none is stuck. -/
theorem App.adequacy_database_nodes_all (A : App) [Pos.Countable A.State]
    [Pos.Countable A.Result] (limits : Limits) (program : Expr) (store : KvStore)
    (Stores : KvStore → A.State → Prop) (stores : Stores store A.initial)
    (proof : ∀ [hG : HeapGS .hasLC serverGF] (names : AppNames),
      hG.goose_localGS.goose_go_local_context = lctx →
      ⊢@{IProp serverGF} httpInvAll limits (Contract.ofApp A names).onWire -∗
        A.isApp names -∗
        A.inDatabase names Stores -∗
        ownGoState ∅ -∗ WP program @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }})
    {history : List NetEvent} {system : DistCfg}
    (execution : DbNodesExecution program store history system) :
    (Wf (historyOf limits H2.hpack history) ∧
        A.ProducesOnWire (historyOf limits H2.hpack history)) ∧
      ∀ (node : Nat) (threads : List Expr) (σ : state),
        system.nodes[node]? = some (threads, σ) →
        ∀ thread ∈ threads,
          RealNotStuck thread (σ, system.global) ∧ ¬ UnrecoveredPanic thread :=
  have all := (HttpServer.all A limits).adequacy_database_nodes program store Stores stores
    proof execution
  ⟨all.1.1, all.2⟩

end Wandler
