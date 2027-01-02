/-
The program `cmd/starter/main.go`, which serves the application of examples/starter with its data in a database.

`runs` is about one process, from the initialization of its packages to the end of `main`. It uses only what all
processes share: the HTTP connections, the model and the database. So it is also the proof for any number of processes,
which `StoredApp.nodes_serve`, `nodes_parts` and `nodes_safe` (`Wandler/App/StoredNodes.lean`) make of it.
-/
module

public import Wandler.Examples.StarterProof
public import Wandler.GeneratedProof.github_com.iasakura.wandler.cmd.starter
public import Wandler.Proof.KvServe

@[expose] public section

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.iasakura.wandler.cmd.starter

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt kvExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.cmd.starter.Assumptions]

package_initialization pkg_id.github_com.iasakura.wandler.cmd.starter

theorem wp_main (names : AppNames) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.starter ∗
        Starter.app.httpShared names ∗ Starter.stored.inDatabase names }}
      (App (Val (@! main)) (Val #()))
    {{ RET #(); True }} := by
  wp_start as ⟨#Hhttp, #Hdb⟩
  wp_apply Starter.stored.wp_Run names $$ [$Hhttp]
  · iintro !> %stop %health %Ψ !> ⟨#Hstop, #Hhealth⟩ HΨ
    wp_apply examples.starter.wp_New names stop health $$ [$Hstop $Hhealth $Hdb] HΨ
  iapply HΦ; itrivial

end proof

/-- What Go runs. -/
def program [GooseExts] [GoGlobalContext] : Expr := goProgram initialize' main

section executions
attribute [local instance] dbExts dbExtsSemantics dbExtsInterp dbExts_hasTcp dbExts_hasKv
  dbExtsCrashInterp

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics] [Assumptions]

theorem runs : Starter.stored.IsRunBy program := by
  intro hG names sameContext
  obtain ⟨G, ⟨Lexts, Llctx, Lheap, Lgs, Lthr, Lcr⟩⟩ := hG
  cases sameContext
  letI hG : HeapGS .hasLC serverGF := ⟨G, ⟨Lexts, Llctx, Lheap, Lgs, Lthr, Lcr⟩⟩
  exact Starter.stored.wp_goProgram names main (by init_table) wp_initialize' (wp_main names)

end executions

end github_com.iasakura.wandler.cmd.starter

end Perennial
