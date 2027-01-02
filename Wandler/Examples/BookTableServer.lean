/-
The program `cmd/booktable/main.go`, which serves the bookings with their data in two tables with columns.

`runs` is about one process, from the initialization of its packages to the end of `main`. It uses
only what all processes share: the HTTP connections, the model and the database. So it is also the proof
for any number of processes, which the last theorems are about.
-/
module

public import Wandler.Examples.BookTableProof
public import Wandler.GeneratedProof.github_com.iasakura.wandler.cmd.booktable
public import Wandler.Proof.KvServe

@[expose] public section

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.iasakura.wandler.cmd.booktable

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt kvExt] [HasExt secretExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.cmd.booktable.Assumptions]

package_initialization pkg_id.github_com.iasakura.wandler.cmd.booktable

theorem wp_main (names : AppNames) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.booktable ∗
        Rooms.app.httpShared names ∗ BookTable.stored.inDatabase names }}
      (App (Val (@! main)) (Val #()))
    {{ RET #(); True }} := by
  wp_start as ⟨#Hhttp, #Hdb⟩
  wp_apply BookTable.stored.wp_Run names $$ [$Hhttp]
  · iintro !> %stop %health %Ψ !> ⟨#Hstop, #Hhealth⟩ HΨ
    wp_apply examples.booktable.wp_New names stop health $$ [$Hstop $Hhealth $Hdb] HΨ
  iapply HΦ; itrivial

end proof

/-! ## Every execution of any number of processes that use one database

`BookTable.Opens store` says that the database `store` has no booking when the processes first start. What the theorems
here mean for the bookings is in `Wandler/Examples/BookTableGuarantees.lean`. -/

/-- What Go runs. -/
def program [GooseExts] [GoGlobalContext] : Expr := goProgram initialize' main

section executions
attribute [local instance] dbExts dbExtsSemantics dbExtsInterp dbExts_hasTcp dbExts_hasKv
  dbExts_hasSecret dbExtsCrashInterp

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics] [Assumptions]
  {store : KvStore} {history : List NetEvent} {system : DistCfg}

theorem runs : BookTable.stored.IsRunBy program := by
  intro hG names sameContext
  obtain ⟨G, ⟨Lexts, Llctx, Lheap, Lgs, Lthr, Lcr⟩⟩ := hG
  cases sameContext
  letI hG : HeapGS .hasLC serverGF := ⟨G, ⟨Lexts, Llctx, Lheap, Lgs, Lthr, Lcr⟩⟩
  exact BookTable.stored.wp_goProgram names main (by init_table) wp_initialize'
    (wp_main names)

/-- Clients see one run of the model. A client cannot tell several nodes from one. -/
theorem nodes_serves (execution : DbNodesExecution program store history system)
    (opens : BookTable.Opens store) : Rooms.Serves (httpOf Limits.default history) :=
  StoredApp.nodes_serve runs opens.stores execution

/-- Whatever a client has of a response, also of one that the crash of a node or a lost connection cut
off, is the beginning of a response that the model could have given when the last of it left. -/
theorem nodes_parts (execution : DbNodesExecution program store history system)
    (opens : BookTable.Opens store) :
    PartsFit Rooms.app.ProducesOnWire (streamOf Limits.default history) :=
  StoredApp.nodes_parts runs opens.stores execution

/-- No thread of any node has panicked, and none is stuck. -/
theorem nodes_safe (execution : DbNodesExecution program store history system)
    (opens : BookTable.Opens store) {node : Nat} {threads : List Expr} {σ : state}
    (at_node : system.nodes[node]? = some (threads, σ)) :
    ∀ thread ∈ threads, RealNotStuck thread (σ, system.global) ∧ ¬ UnrecoveredPanic thread :=
  StoredApp.nodes_safe runs opens.stores execution at_node

end executions

end github_com.iasakura.wandler.cmd.booktable

end Perennial
