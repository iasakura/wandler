/-
The program `cmd/shop/main.go`, which serves the shop with its data in a database and asks a payment
provider. This file has the proof about the program (`wp_program`): a node whose settings name the
provider at `provider` (`providerOf`) does what the model of the shop with this provider says. What
follows for the executions of several nodes is in `Wandler/Examples/ShopNodes.lean`.
-/
module

public import Wandler.Examples.ShopOrderProof
public import Wandler.Proof.Init
public import Wandler.Proof.Serve
public import Wandler.Proof.Settings
public import Wandler.GeneratedProof.github_com.iasakura.wandler.cmd.shop

@[expose] public section

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.iasakura.wandler.cmd.shop

/-- The address of the payment provider that a node with these settings asks: the setting
`provider`, or `localhost:8081` if that is not set. -/
def providerOf (settings : Settings) : Bytes :=
  if settings (go!"provider") = [] then ascii "localhost:8081" else settings (go!"provider")

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt kvExt] [HasExt dialExt]
variable [HasExt settingsExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.cmd.shop.Assumptions]
variable (settings : Shop.Settings) (provider : Bytes) (initial : Shop.State) (names : CallNames)

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.github_com.iasakura.wandler.cmd.shop :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.github_com.iasakura.wandler.cmd.shop :=
  build_get_is_pkg_init_wf

/-! ## Tokens -/

omit [HasExt tcpExt] [HasExt kvExt] [HasExt dialExt] [HasExt settingsExt] in
theorem wp_random :
    {{ (True : IProp GF) }} (App (Val (@! random)) (Val #()))
    {{ (n : w64), RET #n; True }} := by
  wp_start
  wp_apply wp_ArbitraryInt as %n
  iapply HΦ

omit [GooseSemantics] [GooseInterp] in
/-- The slice `digits[k : k+1]` of `hex`. -/
theorem digit_slice {k : w64} {e : Expr} (h : uint.nat k < 16) :
    ∃ digit : GoString, digit.all Byte.isToken ∧
      (if 0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z (k + W64 1) ∧
          sint.Z (k + W64 1) ≤ ((go!"0123456789abcdef" : GoString).length : Int) then
        Val #(((go!"0123456789abcdef" : GoString).drop (sint.nat k)).take
          (sint.nat (k + W64 1) - sint.nat k))
        else e) = Val #digit := by
  have hl : ((go!"0123456789abcdef" : GoString).length : Int) = 16 := rfl
  refine ⟨_, ?_, ite_eq_left (by rw [hl]; word)⟩
  have all : (go!"0123456789abcdef" : GoString).all Byte.isToken := rfl
  exact List.all_eq_true.2 fun b hb =>
    List.all_eq_true.1 all b (List.mem_of_mem_drop (List.mem_of_mem_take hb))

omit [HasExt tcpExt] [HasExt kvExt] [HasExt dialExt] [HasExt settingsExt] in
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
  · obtain ⟨digit, Hdigit, Hslice⟩ := digit_slice (k := n % W64 16)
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

omit [HasExt tcpExt] [HasExt kvExt] [HasExt dialExt] [HasExt settingsExt] in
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

omit [HasExt tcpExt] [HasExt kvExt] [HasExt dialExt] [HasExt settingsExt] in
theorem wp_fail (message : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! fail)) (Val #message)) {{ RET #(); True }} := by
  wp_start
  iapply HΦ; itrivial

omit [HasExt tcpExt] [HasExt kvExt] [HasExt dialExt] [HasExt settingsExt] in
theorem wp_waitForSignal :
    {{ (True : IProp GF) }} (App (Val (@! waitForSignal)) (Val #())) {{ RET #(); True }} := by
  wp_start
  iapply HΦ; itrivial

omit [HasExt tcpExt] [HasExt kvExt] [HasExt dialExt] [HasExt settingsExt] in
theorem wp_waitForBalancers :
    {{ (True : IProp GF) }} (App (Val (@! waitForBalancers)) (Val #())) {{ RET #(); True }} := by
  wp_start
  iapply HΦ; itrivial

omit [HasExt tcpExt] [HasExt kvExt] [HasExt dialExt] [HasExt settingsExt] in
/-- `halt` does not return. -/
theorem halt_isStop : ⊢ examples.shop.isStop (GF := GF) (functions halt []) := by
  unfold examples.shop.isStop
  iintro !> %Φ !> - HΦ
  wp_func_call
  iloeb as IH
  wp_call
  iapply IH $$ HΦ

omit [HasExt tcpExt] [HasExt kvExt] [HasExt dialExt] [HasExt settingsExt] in
theorem wp_connect :
    {{ (True : IProp GF) }} (App (Val (@! connect)) (Val #())) {{ RET #(); True }} := by
  wp_start
  iapply HΦ; itrivial

omit [HasExt tcpExt] [HasExt kvExt] [HasExt dialExt] in
theorem wp_setting (name otherwise : GoString) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.shop }}
      (App (App (Val (@! setting)) (Val #name)) (Val #otherwise))
    {{ RET #(if nodeSettings GF name = [] then otherwise else nodeSettings GF name); True }} := by
  wp_start
  wp_auto
  wp_apply wandler.settings.wp_Get name
  by_cases isSet : nodeSettings GF name = []
  · rw [decide_true_of isSet, ite_eq_left isSet]
    wp_auto
    iapply HΦ; itrivial
  · rw [decide_false_of isSet, ite_eq_right isSet]
    wp_auto
    iapply HΦ; itrivial

/-! ## The program -/

theorem wp_main (configured : providerOf (nodeSettings GF) = provider) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.shop ∗
        httpInv Limits.default
          (Contract.ofApp (Shop.app settings provider initial) names.app).toOrdered.onWire ∗
        (Shop.app settings provider initial).isApp names.app ∗ callsInv Shop.State names ∗
        examples.shop.inDatabase settings provider initial names }}
      (App (Val (@! main)) (Val #()))
    {{ RET #(); True }} := by
  wp_start as ⟨#Hhttp, #Happ, #Hcalls, #Hdb⟩
  wp_apply wp_connect
  wp_apply wp_setting
  wp_apply wandler.wp_Listen as %l %ok _
  cases ok
  · wp_auto
    wp_apply wp_fail
    iapply HΦ; itrivial
  wp_auto
  wp_apply wp_setting
  rw [show (if nodeSettings GF (go!"provider") = [] then go!"localhost:8081"
    else nodeSettings GF (go!"provider")) = provider from configured]
  ipersist l
  wp_apply wandler.wp_NewHealth as %health #Hhealth
  ipersist health
  wp_apply wp_fork
  · wp_apply wp_waitForSignal
    wp_apply wandler.wp_Health_Stop $$ [$Hhealth]
    wp_apply wp_waitForBalancers
    wp_apply wandler.wp_CloseListener
    ipureintro; simp
  wp_apply examples.shop.wp_New settings provider initial names (functions newToken [])
    (functions halt []) health $$ [] as %s #Hserver
  · iframe #
    isplit
    · iapply newToken_isTokenSource
    · iapply halt_isStop
  wp_apply wandler.wp_Serve
    (Contract.ofApp (Shop.app settings provider initial) names.app).toOrdered l
    (interface.mk (go.PointerType examples.shop.Server.ty) #s) _ $$ []
  · rw [limitsOf_zero]
    iframe #
    rw [Contract.toOrdered_pre, Contract.toOrdered_post]
    iapply examples.shop.isServer_isHandler settings provider initial names s $$ [] Hserver
    iPkgInit
  iapply HΦ; itrivial

/-! ## The whole program: the packages, then `main` -/

omit [HasExt tcpExt] [HasExt kvExt] [HasExt dialExt] [HasExt settingsExt] package_sem in
theorem examples_shop_initialize' [github_com.iasakura.wandler.examples.shop.Assumptions]
    (table : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.github_com.iasakura.wandler.examples.shop table) :
    {{ ownInitializing table }}
      (App (Val examples.shop.initialize') (Val #()))
    {{ RET #(); ownInitializing table ∗
        isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.shop }} := by
  wp_start as Hown
  iapply wp_package_init (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  wp_apply wandler.tcp.wp_initialize' _ Hinit.2.2.2.1 $$ Hown as ⟨Hown, #Htcp⟩
  wp_apply kv.wp_initialize' _ Hinit.2.2.1 $$ Hown as ⟨Hown, #Hkv⟩
  wp_apply wandler.wp_initialize' _ Hinit.2.1 $$ Hown as ⟨Hown, #Hwandler⟩
  iframe Hown
  is_pkg_init_finish

omit [HasExt tcpExt] [HasExt kvExt] [HasExt dialExt] [HasExt settingsExt] in
theorem wp_initialize' (table : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.github_com.iasakura.wandler.cmd.shop table) :
    {{ ownInitializing table }}
      (App (Val initialize') (Val #()))
    {{ RET #(); ownInitializing table ∗
        isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.shop }} := by
  wp_start as Hown
  iapply wp_package_init (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  wp_apply wandler.tcp.wp_initialize' _ Hinit.2.2.2.2.1 $$ Hown as ⟨Hown, #Htcp⟩
  wp_apply wandler.settings.wp_initialize' _ Hinit.2.2.2.1 $$ Hown as ⟨Hown, #Hsettings⟩
  wp_apply examples_shop_initialize' _ Hinit.2.2.1 $$ Hown as ⟨Hown, #Hshop⟩
  wp_apply wandler.wp_initialize' _ Hinit.2.1 $$ Hown as ⟨Hown, #Hwandler⟩
  iframe Hown
  is_pkg_init_finish

/-- What each package has after its initialization. -/
def table (package : GoString) : IProp GF :=
  if package = pkg_id.github_com.iasakura.wandler.cmd.shop then
    isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.shop
  else if package = pkg_id.github_com.iasakura.wandler.examples.shop then
    isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.shop
  else if package = pkg_id.github_com.iasakura.wandler then
    isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler
  else if package = pkg_id.github_com.iasakura.wandler.settings then
    isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.settings
  else if package = pkg_id.github_com.iasakura.wandler.tcp then
    isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.tcp
  else if package = pkg_id.github_com.iasakura.wandler.hpack then
    isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.hpack
  else if package = pkg_id.github_com.iasakura.wandler.h2 then
    isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.h2
  else if package = pkg_id.github_com.iasakura.wandler.kv then
    isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.kv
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

omit [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt kvExt] [HasExt dialExt]
  [HasExt settingsExt] go_gctx hG sem package_sem in
theorem table_ok :
    GetIsPkgInitProp pkg_id.github_com.iasakura.wandler.cmd.shop (table (GF := GF)) := by
  have h1 : table (GF := GF) pkg_id.github_com.iasakura.wandler.cmd.shop = isPkgInit _ := rfl
  have h2 : table (GF := GF) pkg_id.github_com.iasakura.wandler.examples.shop = isPkgInit _ :=
    rfl
  have h3 : table (GF := GF) pkg_id.github_com.iasakura.wandler = isPkgInit _ := rfl
  have settings : table (GF := GF) pkg_id.github_com.iasakura.wandler.settings = isPkgInit _ := rfl
  have h4 : table (GF := GF) pkg_id.github_com.iasakura.wandler.tcp = isPkgInit _ := rfl
  have hpack : table (GF := GF) pkg_id.github_com.iasakura.wandler.hpack = isPkgInit _ := rfl
  have h2 : table (GF := GF) pkg_id.github_com.iasakura.wandler.h2 = isPkgInit _ := rfl
  have h5 : table (GF := GF) pkg_id.github_com.iasakura.wandler.kv = isPkgInit _ := rfl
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

theorem wp_program (configured : providerOf (nodeSettings GF) = provider) :
    ⊢@{IProp GF} httpInv Limits.default
        (Contract.ofApp (Shop.app settings provider initial) names.app).toOrdered.onWire -∗
      (Shop.app settings provider initial).isApp names.app -∗ callsInv Shop.State names -∗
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
  wp_apply wp_main settings provider initial names configured $$ []
  · iframe #
  ipureintro; rfl

end proof

end github_com.iasakura.wandler.cmd.shop

end Perennial
