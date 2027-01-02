/-
The program `cmd/relay/main.go`, which serves the application of examples/relay with its data in a database.

`main` reads the setting `target`, the address of the server that it delivers to. The model depends on it
(`Relay.stored target`), so `wp_main` is for a process whose settings give `target` (`Relay.targetOf`).

`runs` is about one process, from the initialization of its packages to the end of `main`. It uses only what all
processes share: the HTTP connections, the model, its calls and the database. So it is also the proof for any
number of processes, which `ServiceApp.nodes_serve` and `nodes_safe` (`Wandler/App/ServiceNodes.lean`) make of it.
-/
module

public import Wandler.App.ServiceNodes
public import Wandler.Examples.RelayProof
public import Wandler.GeneratedProof.github_com.iasakura.wandler.cmd.relay

@[expose] public section

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.iasakura.wandler.cmd.relay

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt kvExt] [HasExt dialExt]
  [HasExt settingsExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.cmd.relay.Assumptions]

package_initialization pkg_id.github_com.iasakura.wandler.cmd.relay

theorem wp_main (names : JobNames) (target : Bytes)
    (configured : Relay.targetOf (nodeSettings GF) = target) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.relay ∗
        (Relay.app target).httpShared names.calls.app ∗ (Relay.stored target).shared names }}
      (App (Val (@! main)) (Val #()))
    {{ RET #(); True }} := by
  wp_start as ⟨#Hhttp, #Hshared⟩
  wp_apply wandler.settings.wp_Get (go!"target")
  -- the server to deliver to: the setting, or the default, as `Relay.targetOf` says
  by_cases noTarget : nodeSettings GF (go!"target") = []
  all_goals first | rw [decide_true_of noTarget] | rw [decide_false_of noTarget]
  all_goals (
    have known := configured
    unfold Relay.targetOf at known
    first
      | rw [ite_eq_left noTarget,
          show ascii "localhost:8081" = go!"localhost:8081" from rfl] at known
      | rw [ite_eq_right noTarget] at known
    subst known
    wp_auto
    ipersist target
    wp_apply (Relay.app _).wp_Run names.calls.app $$ [$Hhttp]
    · iintro !> %stop %health %Ψ !> ⟨#Hstop, #Hhealth⟩ HΨ
      rw [← recv_eq_func_mk BAnon (BNamed "stop")]
      wp_call
      wp_auto
      wp_apply examples.relay.wp_New names _ stop health $$ [$Hstop $Hhealth $Hshared] as %m #Hserves
      iapply HΨ $$ Hserves
    iapply HΦ; itrivial)

/-- What Go runs. -/
def program : Expr := goProgram initialize' main

end proof

section executions
attribute [local instance] serviceExts serviceExtsSemantics serviceExtsInterp serviceExts_hasTcp
  serviceExts_hasKv serviceExts_hasDial serviceExts_hasClock serviceExts_hasReflect
  serviceExts_hasSettings serviceExts_hasSecret serviceExtsCrashInterp

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics] [Assumptions]

/-- Each process that is started with settings that give `target` follows the application that delivers to
`target`. -/
theorem runs (target : Bytes) : (Relay.stored target).IsRunBy program := by
  intro hG names sameContext configured
  obtain ⟨G, ⟨Lexts, Llctx, Lheap, Lgs, Lthr, Lcr⟩⟩ := hG
  cases sameContext
  letI hG : HeapGS .hasLC serverGF := ⟨G, ⟨Lexts, Llctx, Lheap, Lgs, Lthr, Lcr⟩⟩
  exact (Relay.stored target).wp_goProgram names main (by init_table) wp_initialize'
    (wp_main names target configured)

end executions

end github_com.iasakura.wandler.cmd.relay

end Perennial
