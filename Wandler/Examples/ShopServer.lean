/-
The program `cmd/shop/main.go`, which serves the shop with its data in a database and asks a payment
provider. This file has the proof about the program, and what follows from it with the theorem about
services (`App.adequacy_service`, Wandler/Service/Adequacy.lean).

The theorems in the last section are about any number of processes of the program, the nodes, which
use one database, and each of which may crash and start again at any time (`ServiceExecution`,
Wandler/Service/Machine.lean). `history` is the record of the clients' connections of all the nodes
and all their runs together, and `dialed` that of the connections that they opened themselves:

* `program_correct`: the HTTP history is well-formed and in the order of HTTP/1.1, and there is one
  run of the model (`Wandler/Examples/Shop.lean`) that has this history and made the calls which the
  network carried. The model is that of one server.
* `program_safe`: no thread of any node panics or gets stuck.
* `program_serves`: the theorems about the model in `Wandler/Examples/ShopHistory.lean` apply to
  what clients of the program see, if the database has no sessions and no orders at first.

What this means for the clients of the shop is in `Wandler/Examples/ShopGuarantees.lean`.
-/
module

public import Perennial.Proof.arbitraryString
public import Wandler.Service.Adequacy
public import Wandler.Examples.ShopHistory
public import Wandler.Examples.ShopOrderProof
public import Wandler.Proof.Init
public import Wandler.Proof.Serve
public import Wandler.GeneratedProof.github_com.iasakura.wandler.cmd.shop

@[expose] public section

noncomputable section

namespace Wandler.Shop

open Perennial

/-- The database has no sessions and no orders: it is that of a new shop. -/
structure OnlyUsers (store : KvStore) : Prop where
  noSessions (token : Token) : store !! (ascii "sessions", token) = none
  noAmounts (tenant : TenantName) (key : OrderKey) :
    store !! (ascii "amounts/" ++ tenant, key) = none
  noStates (tenant : TenantName) (key : OrderKey) :
    store !! (ascii "states/" ++ tenant, key) = none

end Wandler.Shop

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.iasakura.wandler.cmd.shop

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt kvExt] [HasExt dialExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.cmd.shop.Assumptions]
variable (settings : Shop.Settings) (initial : Shop.State) (names : CallNames)

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.github_com.iasakura.wandler.cmd.shop :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.github_com.iasakura.wandler.cmd.shop :=
  build_get_is_pkg_init_wf

/-! ## Tokens -/

omit [HasExt tcpExt] [HasExt kvExt] [HasExt dialExt] in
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

omit [HasExt tcpExt] [HasExt kvExt] [HasExt dialExt] in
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

omit [HasExt tcpExt] [HasExt kvExt] [HasExt dialExt] in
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

omit [HasExt tcpExt] [HasExt kvExt] [HasExt dialExt] in
theorem wp_fail (message : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! fail)) (Val #message)) {{ RET #(); True }} := by
  wp_start
  iapply HΦ; itrivial

omit [HasExt tcpExt] [HasExt kvExt] [HasExt dialExt] in
theorem wp_waitForSignal :
    {{ (True : IProp GF) }} (App (Val (@! waitForSignal)) (Val #())) {{ RET #(); True }} := by
  wp_start
  iapply HΦ; itrivial

omit [HasExt tcpExt] [HasExt kvExt] [HasExt dialExt] in
theorem wp_waitForBalancers :
    {{ (True : IProp GF) }} (App (Val (@! waitForBalancers)) (Val #())) {{ RET #(); True }} := by
  wp_start
  iapply HΦ; itrivial

omit [HasExt tcpExt] [HasExt kvExt] [HasExt dialExt] in
/-- `halt` does not return. -/
theorem halt_isStop : ⊢ examples.shop.isStop (GF := GF) (functions halt []) := by
  unfold examples.shop.isStop
  iintro !> %Φ !> - HΦ
  wp_func_call
  iloeb as IH
  wp_call
  iapply IH $$ HΦ

omit [HasExt tcpExt] [HasExt kvExt] [HasExt dialExt] in
theorem wp_connect :
    {{ (True : IProp GF) }} (App (Val (@! connect)) (Val #()))
    {{ (address : GoString), RET #address; True }} := by
  wp_start
  wp_apply fmt.wp_arbitraryString as %address -
  iapply HΦ; itrivial

/-! ## The program -/

theorem wp_main :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.shop ∗
        httpInv Limits.default
          (Contract.ofApp (Shop.app settings initial) names.app).toOrdered.onWire ∗
        (Shop.app settings initial).isApp names.app ∗ callsInv Shop.State names ∗
        examples.shop.inDatabase settings initial names }}
      (App (Val (@! main)) (Val #()))
    {{ RET #(); True }} := by
  wp_start as ⟨#Hhttp, #Happ, #Hcalls, #Hdb⟩
  wp_apply wp_connect as %address -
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
  have newServer := examples.shop.wp_New (GF := GF) (sem := sem) settings initial names
    (functions newToken []) (functions halt []) health
  rw [show ascii "localhost:8081" = go!"localhost:8081" from rfl] at newServer
  wp_apply newServer $$ [] as %s #Hserver
  · iframe #
    isplit
    · iapply newToken_isTokenSource
    · iapply halt_isStop
  wp_apply wandler.wp_Serve (Contract.ofApp (Shop.app settings initial) names.app).toOrdered l
    (interface.mk (go.PointerType examples.shop.Server.ty) #s) _ $$ []
  · rw [limitsOf_zero]
    iframe #
    rw [Contract.toOrdered_pre, Contract.toOrdered_post]
    iapply examples.shop.isServer_isHandler settings initial names s $$ [] Hserver
    iPkgInit
  iapply HΦ; itrivial

/-! ## The whole program: the packages, then `main` -/

omit [HasExt tcpExt] [HasExt kvExt] [HasExt dialExt] in
theorem examples_shop_initialize' (table : GoString → IProp GF)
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

omit [HasExt tcpExt] [HasExt kvExt] [HasExt dialExt] in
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
  wp_apply wandler.tcp.wp_initialize' _ Hinit.2.2.2.1 $$ Hown as ⟨Hown, #Htcp⟩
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
  go_gctx hG sem package_sem in
theorem table_ok :
    GetIsPkgInitProp pkg_id.github_com.iasakura.wandler.cmd.shop (table (GF := GF)) := by
  have h1 : table (GF := GF) pkg_id.github_com.iasakura.wandler.cmd.shop = isPkgInit _ := rfl
  have h2 : table (GF := GF) pkg_id.github_com.iasakura.wandler.examples.shop = isPkgInit _ :=
    rfl
  have h3 : table (GF := GF) pkg_id.github_com.iasakura.wandler = isPkgInit _ := rfl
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

theorem wp_program :
    ⊢@{IProp GF} httpInv Limits.default
        (Contract.ofApp (Shop.app settings initial) names.app).toOrdered.onWire -∗
      (Shop.app settings initial).isApp names.app -∗ callsInv Shop.State names -∗
      examples.shop.inDatabase settings initial names -∗ ownGoState ∅ -∗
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
  wp_apply wp_main settings initial names $$ []
  · iframe #
  ipureintro; rfl

end proof

/-! ## Every execution of the program -/

section executions
attribute [local instance] serviceExts serviceExtsSemantics serviceExtsInterp serviceExts_hasTcp
  serviceExts_hasKv serviceExts_hasDial serviceExts_hasClock serviceExts_hasReflect
  serviceExts_hasSettings serviceExtsCrashInterp

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics] [Assumptions]
  {store : KvStore} {history : List NetEvent} {dialed : List DialEvent} {system : DistCfg}

/-- A node may be started with any settings, since the program does not read them. -/
def AnySettings (_ : Settings) : Prop := True

theorem program_adequate {settings : Shop.Settings} {initial : Shop.State}
    (stores : Shop.Stores settings store initial)
    (execution : ServiceExecution program AnySettings store history dialed system) :
    (Wf (httpOf Limits.default history) ∧
      (Shop.app settings initial).ProducesWithCalls WithCalls.calls (httpOf Limits.default history)
        (exchanges dialed)) ∧
      ∀ (node : Nat) (threads : List Expr) (σ : state),
        system.nodes[node]? = some (threads, σ) →
        ∀ thread ∈ threads,
          RealNotStuck thread (σ, system.global) ∧ ¬ UnrecoveredPanic thread := by
  refine App.adequacy_service initial (Shop.Step settings) (routedProcedure Shop.routes)
    Limits.default program AnySettings store (Shop.Stores settings) stores
    (fun {hG} names sameContext _ => ?_) execution
  obtain ⟨G, ⟨Lexts, Llctx, Lheap, Lgs, Lthr, Lcr⟩⟩ := hG
  cases sameContext
  letI hG : HeapGS .hasLC serverGF := ⟨G, ⟨Lexts, Llctx, Lheap, Lgs, Lthr, Lcr⟩⟩
  exact wp_program settings initial names

/-- What clients see of all the nodes together is what the framework promises to every application
(`Wf`), the order of HTTP/1.1 (`InOrder`) and what the model of the shop allows, in a run whose
calls are the connections that the nodes opened (`App.ProducesWithCalls`). The run starts with the
sessions and the orders that the database holds when the nodes first start (`Shop.Stores`). -/
theorem program_correct {settings : Shop.Settings} {initial : Shop.State}
    (stores : Shop.Stores settings store initial)
    (execution : ServiceExecution program AnySettings store history dialed system) :
    Wf (httpOf Limits.default history) ∧ InOrder (httpOf Limits.default history) ∧
      (Shop.app settings initial).ProducesWithCalls WithCalls.calls (httpOf Limits.default history)
        (exchanges dialed) :=
  have correct := (program_adequate stores execution).1
  ⟨correct.1, inOrder_httpOf Limits.default history, correct.2⟩

/-- No thread of any node has panicked, and none is stuck. -/
theorem program_safe {settings : Shop.Settings} {initial : Shop.State}
    (stores : Shop.Stores settings store initial)
    (execution : ServiceExecution program AnySettings store history dialed system)
    {node : Nat} {threads : List Expr} {σ : state}
    (at_node : system.nodes[node]? = some (threads, σ)) :
    ∀ thread ∈ threads, RealNotStuck thread (σ, system.global) ∧ ¬ UnrecoveredPanic thread :=
  (program_adequate stores execution).2 node threads σ at_node

/-- If the shop is new, the theorems of `Wandler/Examples/ShopHistory.lean` hold of what clients see
and what goes over the connections to the provider. The passwords and the tenants are those in the
database. -/
theorem program_serves (new : Shop.OnlyUsers store)
    (execution : ServiceExecution program AnySettings store history dialed system) :
    Shop.Serves (Shop.settingsOf store) (httpOf Limits.default history) (exchanges dialed) :=
  (program_adequate (Shop.stores_start store new.noSessions new.noAmounts new.noStates) execution).1

end executions

end github_com.iasakura.wandler.cmd.shop

end Perennial
