/-
The program `cmd/ledger/main.go`, which serves the ledger with its data in a database.

`wp_program` is about one process, from the initialization of its packages to the end of `main`. It uses
only what all processes share: the HTTP connections, the model and the database. So it is also the proof
for any number of processes, in `Wandler/Examples/LedgerNodes.lean`, which has the theorems about
executions.
-/
module

public import Perennial.Proof.arbitraryString
public import Wandler.Examples.LedgerProof
public import Wandler.GeneratedProof.github_com.iasakura.wandler.cmd.ledger
public import Wandler.Proof.Init
public import Wandler.Proof.Json.Init
public import Wandler.Proof.Serve

@[expose] public section

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.iasakura.wandler.cmd.ledger

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt kvExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.cmd.ledger.Assumptions]

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.github_com.iasakura.wandler.cmd.ledger :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.github_com.iasakura.wandler.cmd.ledger :=
  build_get_is_pkg_init_wf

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
theorem halt_isStop : ⊢ examples.ledger.isStop (GF := GF) (functions halt []) := by
  unfold examples.ledger.isStop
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

theorem wp_main (accounts : Ledger.Accounts) (names : AppNames) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.ledger ∗
        httpInv Limits.default (Contract.ofApp (Ledger.app accounts) names).toOrdered.onWire ∗
        (Ledger.app accounts).isApp names ∗
        (Ledger.app accounts).inDatabase names (Ledger.Stores accounts) }}
      (App (Val (@! main)) (Val #()))
    {{ RET #(); True }} := by
  wp_start as ⟨#Hhttp, #Happ, #Hdb⟩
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
  wp_apply examples.ledger.wp_New accounts names (functions halt []) health $$ [] as %s #Hserver
  · iframe #
    iapply halt_isStop
  wp_apply wandler.wp_Serve (Contract.ofApp (Ledger.app accounts) names).toOrdered l
    (interface.mk (go.PointerType examples.ledger.Server.ty) #s) _ $$ []
  · rw [limitsOf_zero]
    ihave #Hlog := isLog_nil
    iframe #
    rw [Contract.toOrdered_pre, Contract.toOrdered_post]
    iapply examples.ledger.isServer_isHandler accounts names s $$ [] Hserver
    iPkgInit
  iapply HΦ; itrivial

/-! ## The whole program: the packages, then `main` -/

omit [HasExt tcpExt] [HasExt kvExt] in
theorem examples_ledger_initialize' (table : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.github_com.iasakura.wandler.examples.ledger table) :
    {{ ownInitializing table }}
      (App (Val examples.ledger.initialize') (Val #()))
    {{ RET #(); ownInitializing table ∗
        isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.ledger }} := by
  wp_start as Hown
  iapply wp_package_init (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  wp_apply kv.retry.wp_initialize' _ Hinit.2.2.2.2.1 $$ Hown as ⟨Hown, #Hretry⟩
  wp_apply kv.wp_initialize' _ Hinit.2.2.2.1 $$ Hown as ⟨Hown, #Hkv⟩
  wp_apply json.wp_initialize' _ Hinit.2.2.1 $$ Hown as ⟨Hown, #Hjson⟩
  wp_apply wandler.wp_initialize' _ Hinit.2.1 $$ Hown as ⟨Hown, #Hwandler⟩
  iframe Hown
  is_pkg_init_finish

omit [HasExt tcpExt] [HasExt kvExt] in
theorem wp_initialize' (table : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.github_com.iasakura.wandler.cmd.ledger table) :
    {{ ownInitializing table }}
      (App (Val initialize') (Val #()))
    {{ RET #(); ownInitializing table ∗
        isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.ledger }} := by
  wp_start as Hown
  iapply wp_package_init (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  wp_apply wandler.tcp.wp_initialize' _ Hinit.2.2.2.1 $$ Hown as ⟨Hown, #Htcp⟩
  wp_apply examples_ledger_initialize' _ Hinit.2.2.1 $$ Hown as ⟨Hown, #Hledger⟩
  wp_apply wandler.wp_initialize' _ Hinit.2.1 $$ Hown as ⟨Hown, #Hwandler⟩
  iframe Hown
  is_pkg_init_finish

/-- What each package has after its initialization. -/
def table (package : GoString) : IProp GF :=
  if package = pkg_id.github_com.iasakura.wandler.cmd.ledger then
    isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.ledger
  else if package = pkg_id.github_com.iasakura.wandler.examples.ledger then
    isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.ledger
  else if package = pkg_id.github_com.iasakura.wandler then
    isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler
  else if package = pkg_id.github_com.iasakura.wandler.tcp then
    isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.tcp
  else if package = pkg_id.github_com.iasakura.wandler.hpack then
    isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.hpack
  else if package = pkg_id.github_com.iasakura.wandler.h2 then
    isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.h2
  else if package = pkg_id.github_com.iasakura.wandler.json then
    isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.json
  else if package = pkg_id.github_com.iasakura.wandler.kv then
    isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.kv
  else if package = pkg_id.github_com.iasakura.wandler.kv.retry then
    isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.kv.retry
  else if package = pkg_id.sync then isPkgInit (PROP := IProp GF) pkg_id.sync
  else if package = pkg_id.sync.atomic then isPkgInit (PROP := IProp GF) pkg_id.sync.atomic
  else if package = pkg_id.internal.gomodel then
    isPkgInit (PROP := IProp GF) pkg_id.internal.gomodel
  else if package = pkg_id.internal.race then isPkgInit (PROP := IProp GF) pkg_id.internal.race
  else if package = pkg_id.internal.sync then isPkgInit (PROP := IProp GF) pkg_id.internal.sync
  else if package = pkg_id.internal.synctest then
    isPkgInit (PROP := IProp GF) pkg_id.internal.synctest
  else if package = pkg_id.unsafe then isPkgInit (PROP := IProp GF) pkg_id.unsafe
  else iprop(True)

omit [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt kvExt] go_gctx hG sem
  package_sem in
theorem table_ok :
    GetIsPkgInitProp pkg_id.github_com.iasakura.wandler.cmd.ledger (table (GF := GF)) := by
  have h1 : table (GF := GF) pkg_id.github_com.iasakura.wandler.cmd.ledger = isPkgInit _ := rfl
  have h2 : table (GF := GF) pkg_id.github_com.iasakura.wandler.examples.ledger = isPkgInit _ :=
    rfl
  have h3 : table (GF := GF) pkg_id.github_com.iasakura.wandler = isPkgInit _ := rfl
  have h4 : table (GF := GF) pkg_id.github_com.iasakura.wandler.tcp = isPkgInit _ := rfl
  have hpack : table (GF := GF) pkg_id.github_com.iasakura.wandler.hpack = isPkgInit _ := rfl
  have h2 : table (GF := GF) pkg_id.github_com.iasakura.wandler.h2 = isPkgInit _ := rfl
  have h5 : table (GF := GF) pkg_id.github_com.iasakura.wandler.kv = isPkgInit _ := rfl
  have hretry : table (GF := GF) pkg_id.github_com.iasakura.wandler.kv.retry = isPkgInit _ := rfl
  have hjson : table (GF := GF) pkg_id.github_com.iasakura.wandler.json = isPkgInit _ := rfl
  have h6 : table (GF := GF) pkg_id.sync = isPkgInit _ := rfl
  have h7 : table (GF := GF) pkg_id.sync.atomic = isPkgInit _ := rfl
  have h8 : table (GF := GF) pkg_id.internal.gomodel = isPkgInit _ := rfl
  have h9 : table (GF := GF) pkg_id.internal.race = isPkgInit _ := rfl
  have h10 : table (GF := GF) pkg_id.internal.sync = isPkgInit _ := rfl
  have h11 : table (GF := GF) pkg_id.internal.synctest = isPkgInit _ := rfl
  have h12 : table (GF := GF) pkg_id.unsafe = isPkgInit _ := rfl
  repeat' first | exact trivial | assumption | refine ⟨?_, ?_⟩

/-- What Go runs. -/
def program : Expr :=
  Seq (App (Val initialize') (Val #()))
    (App (App (Val (GoInstruction (FuncResolve main []))) (Val #())) (Val #()))

theorem wp_program (accounts : Ledger.Accounts) (names : AppNames) :
    ⊢@{IProp GF} httpInv Limits.default
        (Contract.ofApp (Ledger.app accounts) names).toOrdered.onWire -∗
      (Ledger.app accounts).isApp names -∗
      (Ledger.app accounts).inDatabase names (Ledger.Stores accounts) -∗ ownGoState ∅ -∗
      WP program @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro #Hhttp #Happ #Hdb Hgs
  unfold program
  wp_apply wp_initialize' table table_ok $$ [Hgs] as ⟨_, #Hpkg⟩
  · rw [ownInitializing_unseal]
    unfold ownInitializingDef
    iexists ∅
    iframe Hgs
    iintro !>
    iapply BigSepM.bigSepM_empty.2
    iempintro
  wp_pures
  wp_apply wp_main accounts names $$ []
  · iframe #
  ipureintro; rfl

end proof

end github_com.iasakura.wandler.cmd.ledger

end Perennial
