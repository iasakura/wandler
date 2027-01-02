/-
The program `cmd/shopv1/main.go`, the first version of `cmd/shop`. It asks the payment provider at
`localhost:8081` with the key `demo`, and a session lasts 12 hours, whatever its settings are. This file
has the proof about it (`wp_program`), with the same model and the same invariants as the one about
`cmd/shop` (`Wandler/Examples/ShopServer.lean`). What follows for services that run both versions at a
time is in `Wandler/Examples/ShopNodes.lean`.
-/
module

public import Perennial.Proof.arbitraryString
public import Wandler.Examples.ShopServer
public import Wandler.GeneratedProof.github_com.iasakura.wandler.cmd.shopv1

@[expose] public section

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.iasakura.wandler.cmd.shopv1

/-- The payment provider, which is fixed in this version. -/
def provider : Shop.Provider where
  address := ascii "localhost:8081"
  key := ascii "demo"

/-- How many seconds a session lasts, which is fixed in this version. -/
def lifetime : Shop.Seconds := 43200

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt kvExt] [HasExt dialExt]
variable [HasExt secretExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.cmd.shopv1.Assumptions]
variable (settings : Shop.Settings) (initial : Shop.State) (names : JobNames)

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.github_com.iasakura.wandler.cmd.shopv1 :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.github_com.iasakura.wandler.cmd.shopv1 :=
  build_get_is_pkg_init_wf

/-! ## Tokens -/

omit [HasExt tcpExt] [HasExt kvExt] [HasExt dialExt] [ExtSemantics clockExt] [ClockSemOk]
  [HasExt secretExt] [HasExt clockExt] [HasExt reflectExt] in
theorem wp_random :
    {{ (True : IProp GF) }} (App (Val (@! random)) (Val #()))
    {{ (n : w64), RET #n; True }} := by
  wp_start
  wp_apply wp_ArbitraryInt as %n
  iapply HΦ

omit [HasExt tcpExt] [HasExt kvExt] [HasExt dialExt] [ExtSemantics clockExt] [ClockSemOk]
  [HasExt secretExt] [HasExt clockExt] [HasExt reflectExt] in
theorem wp_hex (n : w64) :
    {{ (True : IProp GF) }} (App (Val (@! hex)) (Val #n))
    {{ (s : GoString), RET #s; ⌜s.all Byte.isToken⌝ }} := by
  wp_start
  wp_auto
  ihave HI : (∃ (i n : w64) (s : GoString), "i" ∷ i_ptr ↦ i ∗ "n" ∷ n_ptr ↦ n ∗ "s" ∷ s_ptr ↦ s ∗
      "%Hs" ∷ ⌜s.all Byte.isToken⌝ : IProp GF) $$ [i n s]
  · iexists _, _, _
    iframe
    ipureintro; rfl
  wp_for HI
  wp_if_destruct
  · obtain ⟨digit, Hdigit, Hslice⟩ := shop.digit_slice (k := n % W64 16)
      (e := Panic "slice bounds out of range") (by word)
    rw [Hslice]
    wp_auto
    wp_for_post
    iframe
    iexists _, _, _
    iframe
    ipureintro
    rw [List.all_append, Hdigit, Hs]
  · iapply HΦ
    ipureintro; exact Hs

omit [HasExt tcpExt] [HasExt kvExt] [HasExt dialExt] [ExtSemantics clockExt] [ClockSemOk]
  [HasExt secretExt] [HasExt clockExt] [HasExt reflectExt] in
theorem newToken_isTokenSource :
    ⊢ examples.docs.isTokenSource (GF := GF) (functions newToken []) := by
  unfold examples.docs.isTokenSource
  iintro !> %Φ !> - HΦ
  wp_func_call
  wp_call
  wp_auto
  wp_apply wp_random as %high _
  wp_apply wp_hex as %s %Hs
  wp_apply wp_random as %low _
  wp_apply wp_hex as %s' %Hs'
  iapply HΦ
  ipureintro
  rw [List.all_append, Hs, Hs']

omit [HasExt tcpExt] [HasExt kvExt] [HasExt dialExt] [ExtSemantics clockExt] [ClockSemOk]
  [HasExt secretExt] [HasExt clockExt] [HasExt reflectExt] in
theorem wp_fail (message : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! fail)) (Val #message)) {{ RET #(); True }} := by
  wp_start
  iapply HΦ; itrivial

omit [HasExt tcpExt] [HasExt kvExt] [HasExt dialExt] [ExtSemantics clockExt] [ClockSemOk]
  [HasExt secretExt] [HasExt clockExt] [HasExt reflectExt] in
theorem wp_waitForSignal :
    {{ (True : IProp GF) }} (App (Val (@! waitForSignal)) (Val #())) {{ RET #(); True }} := by
  wp_start
  iapply HΦ; itrivial

omit [HasExt tcpExt] [HasExt kvExt] [HasExt dialExt] [ExtSemantics clockExt] [ClockSemOk]
  [HasExt secretExt] [HasExt clockExt] [HasExt reflectExt] in
theorem wp_waitForBalancers :
    {{ (True : IProp GF) }} (App (Val (@! waitForBalancers)) (Val #())) {{ RET #(); True }} := by
  wp_start
  iapply HΦ; itrivial

omit [HasExt tcpExt] [HasExt kvExt] [HasExt dialExt] [ExtSemantics clockExt] [ClockSemOk]
  [HasExt secretExt] [HasExt clockExt] [HasExt reflectExt] in
/-- `halt` does not return. -/
theorem halt_isStop : ⊢ examples.shop.isStop (GF := GF) (functions halt []) := by
  unfold examples.shop.isStop
  iintro !> %Φ !> - HΦ
  wp_func_call
  iloeb as IH
  wp_call
  iapply IH $$ HΦ

omit [HasExt tcpExt] [HasExt kvExt] [HasExt dialExt] [ExtSemantics clockExt] [ClockSemOk]
  [HasExt secretExt] [HasExt clockExt] [HasExt reflectExt] in
theorem wp_connect :
    {{ (True : IProp GF) }} (App (Val (@! connect)) (Val #()))
    {{ (address metrics : GoString), RET (PairV #address #metrics); True }} := by
  wp_start
  wp_apply fmt.wp_arbitraryString as %metrics -
  wp_apply fmt.wp_arbitraryString as %address -
  wp_pures
  iapply HΦ; itrivial

/-! ## The program -/

theorem wp_main (lasts : lifetime = settings.lifetime) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.shopv1 ∗
        httpInv Limits.default
          (Contract.ofApp (Shop.app settings provider initial) names.calls.app).toOrdered.onWire ∗
        (Shop.app settings provider initial).isApp names.calls.app ∗ examples.shop.callsMade names ∗
        examples.shop.inDatabase settings provider initial names }}
      (App (Val (@! main)) (Val #()))
    {{ RET #(); True }} := by
  wp_start as ⟨#Hhttp, #Happ, #Hcalls, #Hdb⟩
  wp_apply wp_connect as %address %metrics -
  wp_apply wandler.wp_Listen as %l %ok _
  cases ok
  · wp_auto
    wp_apply wp_fail
    iapply HΦ; itrivial
  wp_auto
  wp_apply observe.wp_Serve as %shown -
  cases shown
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
  wp_apply examples.shop.wp_New settings provider initial names _ ⟨rfl, rfl⟩ (W64 43200) (functions newToken [])
    (functions halt []) health (by rw [← lasts]; decide) $$ [] as %s #Hserver
  · iframe #
    isplit
    · iapply newToken_isTokenSource
    · iapply halt_isStop
  wp_apply wandler.wp_Serve
    (Contract.ofApp (Shop.app settings provider initial) names.calls.app).toOrdered l
    (interface.mk (go.PointerType examples.shop.Server.ty) #s) _ $$ []
  · rw [show limitsOf _ = Limits.default from rfl]
    ihave #Hlog := observe.Count_isLog
    iframe #
    rw [Contract.toOrdered_pre, Contract.toOrdered_post]
    iapply examples.shop.isServer_isHandler settings provider initial names s $$ [] Hserver
    iPkgInit
  iapply HΦ; itrivial

/-! ## The whole program: the packages, then `main` -/

omit [HasExt tcpExt] [HasExt kvExt] [HasExt dialExt] [HasExt secretExt] in
theorem wp_initialize' (table : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.github_com.iasakura.wandler.cmd.shopv1 table) :
    {{ ownInitializing table }}
      (App (Val initialize') (Val #()))
    {{ RET #(); ownInitializing table ∗
        isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.shopv1 }} := by
  wp_start as Hown
  iapply wp_package_init (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  wp_apply wandler.tcp.wp_initialize' _ Hinit.2.2.2.2.1 $$ Hown as ⟨Hown, #Htcp⟩
  wp_apply wandler.observe.wp_initialize' _ Hinit.2.2.2.1 $$ Hown as ⟨Hown, #Hobserve⟩
  wp_apply shop.examples_shop_initialize' _ Hinit.2.2.1 $$ Hown as ⟨Hown, #Hshop⟩
  wp_apply wandler.wp_initialize' _ Hinit.2.1 $$ Hown as ⟨Hown, #Hwandler⟩
  iframe Hown
  is_pkg_init_finish

/-- What each package has after its initialization. -/
def table (package : GoString) : IProp GF :=
  if package = pkg_id.github_com.iasakura.wandler.cmd.shopv1 then
    isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.shopv1
  else if package = pkg_id.github_com.iasakura.wandler.examples.shop then
    isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.shop
  else if package = pkg_id.github_com.iasakura.wandler then
    isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler
  else if package = pkg_id.github_com.iasakura.wandler.observe then
    isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.observe
  else if package = pkg_id.github_com.iasakura.wandler.tcp then
    isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.tcp
  else if package = pkg_id.github_com.iasakura.wandler.hpack then
    isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.hpack
  else if package = pkg_id.github_com.iasakura.wandler.h2 then
    isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.h2
  else if package = pkg_id.github_com.iasakura.wandler.kv then
    isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.kv
  else if package = pkg_id.github_com.iasakura.wandler.kv.retry then
    isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.kv.retry
  else if package = pkg_id.github_com.iasakura.wandler.secret then
    isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.secret
  else if package = pkg_id.github_com.iasakura.wandler.clock then
    isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.clock
  else if package = pkg_id.github_com.iasakura.wandler.json then
    isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.json
  else if package = pkg_id.github_com.iasakura.wandler.input then
    isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.input
  else if package = pkg_id.time then isPkgInit (PROP := IProp GF) pkg_id.time
  else if package = pkg_id.errors then isPkgInit (PROP := IProp GF) pkg_id.errors
  else if package = pkg_id.internal.reflectlite then
    isPkgInit (PROP := IProp GF) pkg_id.internal.reflectlite
  else if package = pkg_id.internal.reflectcore then
    isPkgInit (PROP := IProp GF) pkg_id.internal.reflectcore
  else if package = pkg_id.internal.abi then isPkgInit (PROP := IProp GF) pkg_id.internal.abi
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

omit [HasExt tcpExt] [HasExt kvExt] [HasExt dialExt] [ExtSemantics clockExt] [ClockSemOk]
  [HasExt secretExt] [HasExt clockExt] [HasExt reflectExt] package_sem in
theorem table_ok :
    GetIsPkgInitProp pkg_id.github_com.iasakura.wandler.cmd.shopv1 (table (GF := GF)) := by
  have h1 : table (GF := GF) pkg_id.github_com.iasakura.wandler.cmd.shopv1 = isPkgInit _ := rfl
  have h2 : table (GF := GF) pkg_id.github_com.iasakura.wandler.examples.shop = isPkgInit _ :=
    rfl
  have h3 : table (GF := GF) pkg_id.github_com.iasakura.wandler = isPkgInit _ := rfl
  have observe : table (GF := GF) pkg_id.github_com.iasakura.wandler.observe = isPkgInit _ := rfl
  have h4 : table (GF := GF) pkg_id.github_com.iasakura.wandler.tcp = isPkgInit _ := rfl
  have hpack : table (GF := GF) pkg_id.github_com.iasakura.wandler.hpack = isPkgInit _ := rfl
  have h2 : table (GF := GF) pkg_id.github_com.iasakura.wandler.h2 = isPkgInit _ := rfl
  have h5 : table (GF := GF) pkg_id.github_com.iasakura.wandler.kv = isPkgInit _ := rfl
  have retry : table (GF := GF) pkg_id.github_com.iasakura.wandler.kv.retry = isPkgInit _ := rfl
  have secret : table (GF := GF) pkg_id.github_com.iasakura.wandler.secret = isPkgInit _ := rfl
  have clock : table (GF := GF) pkg_id.github_com.iasakura.wandler.clock = isPkgInit _ := rfl
  have json : table (GF := GF) pkg_id.github_com.iasakura.wandler.json = isPkgInit _ := rfl
  have input : table (GF := GF) pkg_id.github_com.iasakura.wandler.input = isPkgInit _ := rfl
  have time : table (GF := GF) pkg_id.time = isPkgInit _ := rfl
  have errors : table (GF := GF) pkg_id.errors = isPkgInit _ := rfl
  have reflectlite : table (GF := GF) pkg_id.internal.reflectlite = isPkgInit _ := rfl
  have reflectcore : table (GF := GF) pkg_id.internal.reflectcore = isPkgInit _ := rfl
  have abi : table (GF := GF) pkg_id.internal.abi = isPkgInit _ := rfl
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

theorem wp_program (lasts : lifetime = settings.lifetime) :
    ⊢@{IProp GF} httpInv Limits.default
        (Contract.ofApp (Shop.app settings provider initial) names.calls.app).toOrdered.onWire -∗
      (Shop.app settings provider initial).isApp names.calls.app -∗ examples.shop.callsMade names -∗
      examples.shop.inDatabase settings provider initial names -∗ ownGoState ∅ -∗
      WP program @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro #Hhttp #Happ #Hcalls #Hdb Hgs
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
  wp_apply wp_main settings initial names lasts $$ []
  · iframe #
  ipureintro; rfl

end proof

end github_com.iasakura.wandler.cmd.shopv1

end Perennial
