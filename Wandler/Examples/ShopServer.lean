/-
The program `cmd/shop/main.go`, which serves the shop with its data in a database and asks a payment
provider. This file has the proof about the program (`wp_program`): a node whose settings name the
provider `provider` (`providerOf`) and say how long a session lasts (`lifetimeOf`) does what the
model of the shop with this provider and this lifetime says. That holds for its jobs too, with any
settings `interval` and `asking`: the model lets a server start a job at any time, so the proof
needs to know nothing of how long `pause` waits (`wp_pause`). What follows for the executions of
several nodes is in `Wandler/Examples/ShopNodes.lean`.
-/
module

public import Wandler.Examples.ShopJobsProof
public import Wandler.Proof.Init
public import Wandler.Proof.Json.Init
public import Wandler.Proof.Serve
public import Wandler.Proof.Settings
public import Wandler.GeneratedProof.github_com.iasakura.wandler.cmd.shop

@[expose] public section

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.iasakura.wandler.cmd.shop

/-- The payment provider that a node with these settings asks. Its address is the setting `provider`, or
`localhost:8081` if that is not set, and the key that the node shows to it is the setting `provider-key`, or
`demo`. Whether the node speaks HTTPS to it, the setting `provider-scheme`, is not in the model: the record
of the connections has what is inside TLS. -/
def providerOf (settings : Settings) : Shop.Provider where
  address :=
    if settings (go!"provider") = [] then ascii "localhost:8081" else settings (go!"provider")
  key := if settings (go!"provider-key") = [] then ascii "demo" else settings (go!"provider-key")

/-- How many seconds a session lasts at a node with these settings: the setting `lifetime`, or 12
hours if that is not set. A node whose setting is not a number of at most `2 ^ 40` ends before it
serves anybody. -/
def lifetimeOf (settings : Settings) : Shop.Seconds :=
  if settings (go!"lifetime") = [] then 43200
  else (Bytes.toNat? (settings (go!"lifetime"))).getD 0

/-- What the program reads is that. -/
theorem lifetimeOf_eq {settings : Settings} {value : Bytes} {number : Nat}
    (said : value = if settings (go!"lifetime") = [] then go!"43200" else settings (go!"lifetime"))
    (notEmpty : value ≠ []) (digits : value.all Byte.isDigit = true)
    (parsed : number = decimalOf value) : lifetimeOf settings = number := by
  subst parsed
  unfold lifetimeOf
  by_cases isSet : settings (go!"lifetime") = []
  · rw [ite_eq_left isSet] at said ⊢
    subst said; rfl
  · rw [ite_eq_right isSet] at said ⊢
    subst said
    unfold Bytes.toNat?
    rw [ite_eq_left ⟨notEmpty, digits⟩]; rfl

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt kvExt] [HasExt dialExt]
variable [HasExt secretExt]
variable [HasExt settingsExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.cmd.shop.Assumptions]
variable (settings : Shop.Settings) (provider : Shop.Provider) (initial : Shop.State) (names : JobNames)

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.github_com.iasakura.wandler.cmd.shop :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.github_com.iasakura.wandler.cmd.shop :=
  build_get_is_pkg_init_wf

/-! ## Tokens -/

omit [HasExt tcpExt] [HasExt kvExt] [HasExt dialExt] [HasExt settingsExt] [HasExt secretExt]
  [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] in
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

omit [HasExt tcpExt] [HasExt kvExt] [HasExt dialExt] [HasExt settingsExt] [HasExt secretExt]
  [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] in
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

omit [HasExt tcpExt] [HasExt kvExt] [HasExt dialExt] [HasExt settingsExt] [HasExt secretExt]
  [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] in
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

omit [HasExt tcpExt] [HasExt kvExt] [HasExt dialExt] [HasExt settingsExt] [HasExt secretExt]
  [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] in
theorem wp_fail (message : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! fail)) (Val #message)) {{ RET #(); True }} := by
  wp_start
  iapply HΦ; itrivial

omit [HasExt tcpExt] [HasExt kvExt] [HasExt dialExt] [HasExt settingsExt] [HasExt secretExt]
  [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] in
theorem wp_waitForSignal :
    {{ (True : IProp GF) }} (App (Val (@! waitForSignal)) (Val #())) {{ RET #(); True }} := by
  wp_start
  iapply HΦ; itrivial

omit [HasExt tcpExt] [HasExt kvExt] [HasExt dialExt] [HasExt settingsExt] [HasExt secretExt]
  [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] in
theorem wp_waitForBalancers :
    {{ (True : IProp GF) }} (App (Val (@! waitForBalancers)) (Val #())) {{ RET #(); True }} := by
  wp_start
  iapply HΦ; itrivial

omit [HasExt tcpExt] [HasExt kvExt] [HasExt dialExt] [HasExt settingsExt] [HasExt secretExt]
  [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] in
/-- `pause` may return at any time. -/
theorem wp_pause :
    {{ (True : IProp GF) }} (App (Val (@! pause)) (Val #())) {{ RET #(); True }} := by
  wp_start
  iapply HΦ; itrivial

omit [HasExt tcpExt] [HasExt kvExt] [HasExt dialExt] [HasExt settingsExt] [HasExt secretExt]
  [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] in
/-- `halt` does not return. -/
theorem halt_isStop : ⊢ examples.shop.isStop (GF := GF) (functions halt []) := by
  unfold examples.shop.isStop
  iintro !> %Φ !> - HΦ
  wp_func_call
  iloeb as IH
  wp_call
  iapply IH $$ HΦ

omit [HasExt tcpExt] [HasExt kvExt] [HasExt dialExt] [HasExt settingsExt] [HasExt secretExt]
  [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] in
theorem wp_connect :
    {{ (True : IProp GF) }} (App (Val (@! connect)) (Val #())) {{ RET #(); True }} := by
  wp_start
  iapply HΦ; itrivial

omit [HasExt tcpExt] [HasExt kvExt] [HasExt dialExt] [ExtSemantics clockExt] [ClockSemOk]
  [HasExt secretExt] [HasExt clockExt] [HasExt reflectExt] in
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

omit [HasExt tcpExt] [HasExt kvExt] [HasExt dialExt] [HasExt settingsExt] [ExtSemantics clockExt]
  [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] in
theorem record_isLog : ⊢ isLog (GF := GF) (functions record []) := by
  unfold isLog
  iright
  iintro !> %e %Φ !> - HΦ
  wp_func_call
  wp_call
  wp_auto
  wp_apply observe.wp_Count
  wp_apply observe.wp_Print
  iapply HΦ; itrivial

omit [HasExt tcpExt] [HasExt kvExt] [HasExt dialExt] [ExtSemantics clockExt] [ClockSemOk]
  [HasExt clockExt] [HasExt reflectExt] in
theorem wp_recorder :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.shop }}
      (App (Val (@! recorder)) (Val #()))
    {{ (log : GoFunc), RET #log; isLog log }} := by
  wp_start
  wp_auto
  wp_apply wp_setting
  wp_if_destruct
  · iapply HΦ
    iapply record_isLog
  · iapply HΦ
    iapply observe.Count_isLog

/-! ## The program -/

theorem wp_main (asks : providerOf (nodeSettings GF) = provider)
    (lasts : lifetimeOf (nodeSettings GF) = settings.lifetime) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.shop ∗
        httpInv Limits.default
          (Contract.ofApp (Shop.app settings provider initial) names.calls.app).toOrdered.onWire ∗
        (Shop.app settings provider initial).isApp names.calls.app ∗ examples.shop.callsMade names ∗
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
  generalize (if nodeSettings GF (go!"provider-scheme") = [] then go!"http"
    else nodeSettings GF (go!"provider-scheme")) = scheme
  wp_join (v := #(!decide (scheme = go!"http" ∨ scheme = go!"https"))) at
    (if: _ then _ else #false) with [scheme]
  · by_cases isHttp : scheme = go!"http"
    · rw [decide_true_of isHttp, decide_true_of (Or.inl isHttp)]
      wp_auto
      iframe
      ipureintro; rfl
    · rw [decide_false_of isHttp]
      wp_auto
      iframe
      ipureintro
      simp [isHttp]
  by_cases known : scheme = go!"http" ∨ scheme = go!"https"
  rotate_left
  · rw [decide_false_of known]
    wp_auto
    wp_apply wp_fail
    iapply HΦ; itrivial
  rw [decide_true_of known]
  wp_auto
  wp_apply wp_setting
  wp_apply wp_setting
  have isProvider : (examples.shop.Provider.mk
      (if nodeSettings GF (go!"provider") = [] then go!"localhost:8081"
        else nodeSettings GF (go!"provider")) (decide (scheme = go!"https"))
      (if nodeSettings GF (go!"provider-key") = [] then go!"demo"
        else nodeSettings GF (go!"provider-key"))).Is provider := by
    subst asks; exact ⟨rfl, rfl⟩
  generalize examples.shop.Provider.mk _ _ _ = p at *
  wp_apply wp_setting
  generalize said : (if nodeSettings GF (go!"lifetime") = [] then go!"43200"
    else nodeSettings GF (go!"lifetime")) = value
  wp_apply wandler.wp_ParseUint as %lifetime %isNumber %parsed
  cases isNumber with
  | false =>
    wp_auto
    wp_apply wp_fail
    iapply HΦ; itrivial
  | true =>
  have Hlifetime : uint.nat lifetime = settings.lifetime ∧ settings.lifetime < 2 ^ 63 := by
    obtain ⟨notEmpty, digits, number, fits⟩ := parsed
    have same := (lifetimeOf_eq said.symm notEmpty digits number).symm.trans lasts
    have limit : uint.nat (W64 1099511627776) < 2 ^ 63 := by decide
    exact ⟨same, same ▸ Nat.lt_of_le_of_lt fits limit⟩
  wp_auto
  wp_apply wp_setting
  wp_apply wandler.wp_ParseUint as %asking %isCount %count
  cases isCount with
  | false =>
    wp_auto
    wp_apply wp_fail
    iapply HΦ; itrivial
  | true =>
  have few : uint.nat asking < 2 ^ 31 - 1 := by
    obtain ⟨-, -, -, fits⟩ := count
    have limit : uint.nat (W64 1000) < 2 ^ 31 - 1 := by decide
    exact Nat.lt_of_le_of_lt fits limit
  wp_auto
  wp_apply wp_setting
  wp_apply observe.wp_Serve as %shown -
  cases shown
  · wp_auto
    wp_apply wp_fail
    iapply HΦ; itrivial
  wp_auto
  ipersist l
  ipersist asking
  wp_apply wandler.wp_NewHealth as %health #Hhealth
  ipersist health
  wp_apply examples.shop.wp_New settings provider initial names p isProvider lifetime (functions newToken [])
    (functions halt []) health Hlifetime $$ [] as %s #Hserver
  · iframe #
    isplit
    · iapply newToken_isTokenSource
    · iapply halt_isStop
  ipersist s
  wp_apply wp_fork
  · wp_auto
    ihave HI : (True : IProp GF) $$ []
    · itrivial
    wp_for HI
    wp_apply wandler.wp_Health_Serving $$ [$Hhealth] as %serving -
    cases serving with
    | false =>
      rw [loop_false]
      wp_auto
      itrivial
    | true =>
      rw [loop_true]
      wp_auto
      wp_apply examples.shop.wp_ResumeAll settings provider initial names s asking few
        $$ [$Hserver]
      wp_apply wp_pause
      wp_for_post
      itrivial
  wp_apply wp_fork
  · wp_apply wp_waitForSignal
    wp_apply wandler.wp_Health_Stop $$ [$Hhealth]
    wp_apply wp_waitForBalancers
    wp_apply wandler.wp_CloseListener
    ipureintro; simp
  wp_apply wp_recorder as %log #Hlog
  wp_apply wandler.wp_Serve
    (Contract.ofApp (Shop.app settings provider initial) names.calls.app).toOrdered l
    (interface.mk (go.PointerType examples.shop.Server.ty) #s) _ $$ []
  · rw [show limitsOf _ = Limits.default from rfl]
    iframe #
    rw [Contract.toOrdered_pre, Contract.toOrdered_post]
    iapply examples.shop.isServer_isHandler settings provider initial names s $$ [] Hserver
    iPkgInit
  iapply HΦ; itrivial

/-! ## The whole program: the packages, then `main` -/

omit [HasExt tcpExt] [HasExt kvExt] [HasExt dialExt] [HasExt settingsExt] [HasExt secretExt] package_sem in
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
  wp_apply secret.wp_initialize' _ Hinit.2.2.2.2.2.2.2.2.2.1 $$ Hown as ⟨Hown, #Hsecret⟩
  wp_apply wandler.observe.wp_initialize' _ Hinit.2.2.2.2.2.2.2.2.1 $$ Hown as ⟨Hown, #Hobserve⟩
  wp_apply kv.retry.wp_initialize' _ Hinit.2.2.2.2.2.2.2.1 $$ Hown as ⟨Hown, #Hretry⟩
  wp_apply kv.wp_initialize' _ Hinit.2.2.2.2.2.2.1 $$ Hown as ⟨Hown, #Hkv⟩
  wp_apply input.wp_initialize' _ Hinit.2.2.2.2.2.1 $$ Hown as ⟨Hown, #Hinput⟩
  wp_apply clock.wp_initialize' _ Hinit.2.2.2.2.1 $$ Hown as ⟨Hown, #Hclock⟩
  wp_apply sync.wp_initialize' _ Hinit.2.2.2.1 $$ Hown as ⟨Hown, #Hsync⟩
  wp_apply json.wp_initialize' _ Hinit.2.2.1 $$ Hown as ⟨Hown, #Hjson⟩
  wp_apply wandler.wp_initialize' _ Hinit.2.1 $$ Hown as ⟨Hown, #Hwandler⟩
  iframe Hown
  is_pkg_init_finish

omit [HasExt tcpExt] [HasExt kvExt] [HasExt dialExt] [HasExt settingsExt] [HasExt secretExt] in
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
  wp_apply wandler.tcp.wp_initialize' _ Hinit.2.2.2.2.2.1 $$ Hown as ⟨Hown, #Htcp⟩
  wp_apply wandler.settings.wp_initialize' _ Hinit.2.2.2.2.1 $$ Hown as ⟨Hown, #Hsettings⟩
  wp_apply wandler.observe.wp_initialize' _ Hinit.2.2.2.1 $$ Hown as ⟨Hown, #Hobserve⟩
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
  else if package = pkg_id.github_com.iasakura.wandler.observe then
    isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.observe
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

omit [HasExt tcpExt] [HasExt kvExt] [HasExt dialExt] [HasExt settingsExt] [HasExt secretExt]
  [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] package_sem in
theorem table_ok :
    GetIsPkgInitProp pkg_id.github_com.iasakura.wandler.cmd.shop (table (GF := GF)) := by
  have h1 : table (GF := GF) pkg_id.github_com.iasakura.wandler.cmd.shop = isPkgInit _ := rfl
  have h2 : table (GF := GF) pkg_id.github_com.iasakura.wandler.examples.shop = isPkgInit _ :=
    rfl
  have h3 : table (GF := GF) pkg_id.github_com.iasakura.wandler = isPkgInit _ := rfl
  have settings : table (GF := GF) pkg_id.github_com.iasakura.wandler.settings = isPkgInit _ := rfl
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

theorem wp_program (asks : providerOf (nodeSettings GF) = provider)
    (lasts : lifetimeOf (nodeSettings GF) = settings.lifetime) :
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
  wp_apply wp_main settings provider initial names asks lasts $$ []
  · iframe #
  ipureintro; rfl

end proof

end github_com.iasakura.wandler.cmd.shop

end Perennial
