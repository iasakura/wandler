/-
Every execution of any number of processes of `cmd/ledger/main.go` that use one database.

An execution (`DbNodesExecution`, Wandler/Kv/Nodes.lean) is one of the operational semantics of Go: each
process, a node, may crash and start again at any time, connections may be lost, and the database may not
say whether it committed a transaction. The history is that of all the nodes and all their runs together,
in the order in which things happened. The theorems do not mention Iris. They take `Ledger.Opens accounts
store`: when the nodes first start, the database `store` has the accounts, and no transfer.

* `nodes_serves`: clients see a history that the model of `Wandler/Examples/Ledger.lean` produces. A client
  cannot tell several nodes from one.
* `nodes_in_order`: the responses are in the order of HTTP/1.1.
* `nodes_parts`: what a client has of a response that was cut off is the beginning of one that the model
  could have given.
* `nodes_safe`: no thread of any node panics or gets stuck.

What this means for the money is in `Wandler/Examples/LedgerGuarantees.lean`.

`go.Semantics` and `Assumptions`, which they take as hypotheses, are Perennial's model of Go and the
translation of the program.
-/
module

public import Wandler.Examples.LedgerServer
public import Wandler.Kv.Nodes

@[expose] public section

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.iasakura.wandler.cmd.ledger

section executions
attribute [local instance] dbExts dbExtsSemantics dbExtsInterp dbExts_hasTcp dbExts_hasKv
  dbExtsCrashInterp

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics] [Assumptions]
  {accounts : Ledger.Accounts} {store : KvStore} {history : List NetEvent} {system : DistCfg}

theorem nodes_adequate (execution : DbNodesExecution program store history system)
    (opens : Ledger.Opens accounts store) :
    Ledger.Serves accounts (httpOf Limits.default history) ∧
      ∀ (node : Nat) (threads : List Expr) (σ : state),
        system.nodes[node]? = some (threads, σ) →
        ∀ thread ∈ threads,
          RealNotStuck thread (σ, system.global) ∧ ¬ UnrecoveredPanic thread := by
  refine (Ledger.app accounts).adequacy_database_nodes Limits.default program store
    (Ledger.Stores accounts) opens.stores (fun {hG} names sameContext => ?_) execution
  obtain ⟨G, ⟨Lexts, Llctx, Lheap, Lgs, Lthr, Lcr⟩⟩ := hG
  cases sameContext
  letI hG : HeapGS .hasLC serverGF := ⟨G, ⟨Lexts, Llctx, Lheap, Lgs, Lthr, Lcr⟩⟩
  exact wp_program accounts names

/-- Clients see one run of the model. -/
theorem nodes_serves (execution : DbNodesExecution program store history system)
    (opens : Ledger.Opens accounts store) :
    Ledger.Serves accounts (httpOf Limits.default history) :=
  (nodes_adequate execution opens).1

omit [GoGlobalContext] lctx sem [Assumptions] in
/-- On every connection the responses are in the order of the requests. -/
theorem nodes_in_order (history : List NetEvent) : InOrder (httpOf Limits.default history) :=
  inOrder_httpOf Limits.default history

/-- Whatever a client has of a response, also of one that the crash of a node or a lost connection cut
off, is the beginning of a response that the model could have given when the last of it left. -/
theorem nodes_parts (execution : DbNodesExecution program store history system)
    (opens : Ledger.Opens accounts store) :
    PartsFit (Ledger.app accounts).ProducesOnWire (streamOf Limits.default history) := by
  refine (Ledger.app accounts).adequacy_database_nodes_parts Limits.default program store
    (Ledger.Stores accounts) opens.stores (fun {hG} names sameContext => ?_) execution
  obtain ⟨G, ⟨Lexts, Llctx, Lheap, Lgs, Lthr, Lcr⟩⟩ := hG
  cases sameContext
  letI hG : HeapGS .hasLC serverGF := ⟨G, ⟨Lexts, Llctx, Lheap, Lgs, Lthr, Lcr⟩⟩
  exact wp_program accounts names

/-- No thread of any node has panicked, and none is stuck. -/
theorem nodes_safe (execution : DbNodesExecution program store history system)
    (opens : Ledger.Opens accounts store) {node : Nat} {threads : List Expr} {σ : state}
    (at_node : system.nodes[node]? = some (threads, σ)) :
    ∀ thread ∈ threads, RealNotStuck thread (σ, system.global) ∧ ¬ UnrecoveredPanic thread :=
  (nodes_adequate execution opens).2 node threads σ at_node

end executions

end github_com.iasakura.wandler.cmd.ledger

end Perennial
