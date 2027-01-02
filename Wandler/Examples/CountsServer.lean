/-
The program `cmd/counts/main.go`, which takes files of up to 1 TiB and keeps their numbers in a database.

`runs` is about one process, from the initialization of its packages to the end of `main`. It uses
only what all processes share: the HTTP connections, the model and the database. So it is also the proof
for any number of processes, which the last theorems are about.
-/
module

public import Perennial.Proof.arbitraryString
public import Wandler.Examples.CountsProof
public import Wandler.GeneratedProof.github_com.iasakura.wandler.cmd.counts
public import Wandler.App.UploadNodesAll

@[expose] public section

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.iasakura.wandler.cmd.counts

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt kvExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.cmd.counts.Assumptions]

package_initialization pkg_id.github_com.iasakura.wandler.cmd.counts

/-! ## The functions that are trusted -/

omit [HasExt tcpExt] [HasExt kvExt] in
theorem wp_fail (message : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! fail)) (Val #message)) {{ RET #(); True }} := by
  wp_start
  iapply HΦ; itrivial

omit [HasExt tcpExt] [HasExt kvExt] in
theorem wp_waitForSignal :
    {{ (True : IProp GF) }} (App (Val (@! waitForSignal)) (Val #())) {{ RET #(); True }} := by
  wp_start
  iapply HΦ; itrivial

omit [HasExt tcpExt] [HasExt kvExt] in
theorem wp_waitForBalancers :
    {{ (True : IProp GF) }} (App (Val (@! waitForBalancers)) (Val #())) {{ RET #(); True }} := by
  wp_start
  iapply HΦ; itrivial

omit [HasExt tcpExt] [HasExt kvExt] in
/-- `halt` does not return. -/
theorem halt_isStop : ⊢ isStop (GF := GF) (functions halt []) := by
  unfold isStop
  iintro !> %Φ !> - HΦ
  wp_func_call
  iloeb as IH
  wp_call
  iapply IH $$ HΦ

omit [HasExt tcpExt] [HasExt kvExt] in
theorem wp_configure :
    {{ (True : IProp GF) }} (App (Val (@! configure)) (Val #()))
    {{ (address : GoString), RET #address; True }} := by
  wp_start
  wp_apply fmt.wp_arbitraryString as %address -
  iapply HΦ; itrivial

/-! ## `main` -/

/-- The limits of the server: the default ones, but a body may have 2^40 bytes (1 TiB). -/
def limits : Limits := { Limits.default with body := Counts.maxFile }

theorem wp_main (names : AppNames) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.counts ∗
        Counts.app.uploadsAllShared names limits ∗ Counts.stored.inDatabase names }}
      (App (Val (@! main)) (Val #()))
    {{ RET #(); True }} := by
  wp_start as ⟨#Hhttp, #Hdb⟩
  wp_apply wp_configure as %address -
  wp_apply wandler.wp_Listen as %l %ok _
  cases ok
  · wp_auto
    wp_apply wp_fail
    iapply HΦ; itrivial
  wp_auto
  ipersist l
  wp_apply wandler.wp_NewHealth as %health #Hhealth
  ipersist health
  wp_apply wp_fork
  · wp_apply wp_waitForSignal
    wp_apply wandler.wp_Health_Stop $$ [$Hhealth]
    wp_apply wp_waitForBalancers
    wp_apply wandler.wp_CloseListener
    ipureintro; simp
  wp_apply examples.counts.wp_New names (functions halt []) health $$ [] as %m #Hserves
  · iframe #
    iapply halt_isStop
  ihave #Hlog := isLog_nil
  wp_apply Counts.app.wp_ServeAllUploads names l m _ $$ []
  · rw [show limitsOf _ = limits from rfl]
    iframe #
  iapply HΦ; itrivial

end proof

/-! ## Every execution of any number of processes that use one database

`Counts.Opens store` says that the table of the database `store` is empty when the processes first start. What
the theorems here mean for clients is in `Wandler/Examples/CountsGuarantees.lean`. -/

/-- What Go runs. -/
def program [GooseExts] [GoGlobalContext] : Expr := goProgram initialize' main

section executions
attribute [local instance] dbExts dbExtsSemantics dbExtsInterp dbExts_hasTcp dbExts_hasKv
  dbExtsCrashInterp

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics] [Assumptions]
  {store : KvStore} {history : List NetEvent} {system : DistCfg}

theorem runs : Counts.stored.IsUploadAllRunBy limits program := by
  intro hG names sameContext
  obtain ⟨G, ⟨Lexts, Llctx, Lheap, Lgs, Lthr, Lcr⟩⟩ := hG
  cases sameContext
  letI hG : HeapGS .hasLC serverGF := ⟨G, ⟨Lexts, Llctx, Lheap, Lgs, Lthr, Lcr⟩⟩
  exact Counts.stored.wp_uploadAllProgram names limits main (by init_table) wp_initialize'
    (wp_main names)

/-- Clients see one run of the model. What a client gets before its request has arrived to its end is what the
model answers to every request that begins so. -/
theorem nodes_serve (execution : DbNodesExecution program store history system)
    (opens : Counts.Opens store) : Counts.app.ProducesUploads (uploadsAllOf limits H2.hpack history) :=
  StoredApp.uploadsAll_serve runs opens.stores execution

/-- The same for the requests that have arrived to their end, and the whole responses to them. -/
theorem nodes_serve_whole (execution : DbNodesExecution program store history system)
    (opens : Counts.Opens store) :
    Wf (wholeOf (streamIn (uploadsAllOf limits H2.hpack history))) ∧
      Counts.app.ProducesOnWire (wholeOf (streamIn (uploadsAllOf limits H2.hpack history))) :=
  StoredApp.uploadsAll_serve_whole runs opens.stores execution

/-- No thread of any node has panicked, and none is stuck. -/
theorem nodes_safe (execution : DbNodesExecution program store history system)
    (opens : Counts.Opens store) {node : Nat} {threads : List Expr} {σ : state}
    (at_node : system.nodes[node]? = some (threads, σ)) :
    ∀ thread ∈ threads, RealNotStuck thread (σ, system.global) ∧ ¬ UnrecoveredPanic thread :=
  StoredApp.uploadsAll_safe runs opens.stores execution at_node

end executions

end github_com.iasakura.wandler.cmd.counts

end Perennial
