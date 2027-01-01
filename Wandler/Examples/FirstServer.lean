/-
The program `cmd/first/main.go`, which serves clients that speak HTTP/1.1 or HTTP/2: it calls
`ServeAll`.

The last section has theorems about the executions of the program, which the operational semantics
of Go defines (`Execution`, Wandler/App/Adequacy.lean). They do not mention Iris. The HTTP history
is `historyOf`, which reads each connection in the version that its client speaks
(Wandler/Http/Versions.lean):

* `program_correct`: the HTTP history is well-formed, and it is one that the model `firstApp`
  produces.
* `program_safe`: no thread panics or gets stuck.
* `one_first`: at most one request is told that it is the first, whatever versions of HTTP the
  clients speak.
-/
module

public import Perennial.Proof.sync.Link
public import Wandler.App.ServerAll
public import Wandler.Examples.First
public import Wandler.Proof.Init
public import Wandler.Proof.ServeAll
public import Wandler.Proof.Writer
public import Wandler.GeneratedProof.github_com.iasakura.wandler.cmd.first

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Wandler.First

open Perennial

instance : Pos.Countable firstApp.State := inferInstanceAs (Pos.Countable Bool)
instance : Pos.Countable firstApp.Result := inferInstanceAs (Pos.Countable Bool)

end Wandler.First

namespace Perennial

open Wandler Wandler.First Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.iasakura.wandler.cmd.first

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.cmd.first.Assumptions]

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.github_com.iasakura.wandler.cmd.first :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.github_com.iasakura.wandler.cmd.first :=
  build_get_is_pkg_init_wf

/-! ## The door -/

variable (names : AppNames)

/-- What `mu` protects: the field `passed`, which is the state of the model. -/
def doorInv (d : Loc) : IProp GF :=
  iprop(∃ passed : Bool,
    "Hpassed" ∷ d.[door, go!"passed"] ↦ passed ∗
    "Hstate" ∷ firstApp.modelState names passed)

def isDoor (d : Loc) : IProp GF :=
  iprop(∃ (mu : Loc) (γ : internal.sync.LockNames),
    "#HmuField" ∷ d.[door, go!"mu"] ↦□ mu ∗
    "#Hmu" ∷ sync.isMutex γ mu (doorInv names d) ∗
    "#Happ" ∷ firstApp.isApp names)

instance isDoor_persistent (d : Loc) : Persistent (isDoor (GF := GF) names d) := by
  unfold isDoor named; infer_instance

theorem wp_ServeHTTP (d w r : Loc) (requestId : ReqId) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.first ∗
        isDoor names d ∗ ownWriter w .initial ∗
        firstApp.remaining names requestId
          (.perform .pass fun passed => .respond (responseOf passed)) }}
      (App (App (Val (d @!! go.GoType.PointerType door.ty @!! go!"ServeHTTP")) (Val #w))
        (Val #r))
    {{ (response : Response), RET #(); ownWriter w response ∗ ⌜response.Valid⌝ ∗
        firstApp.remaining names requestId (.respond response) }} := by
  wp_start as ⟨#Hdoor, Hw, Hleft⟩
  unfold isDoor
  iNamed Hdoor
  wp_auto
  wp_apply sync.Mutex.wp_Lock $$ [$Hmu] as ⟨Hlocked, Hinv⟩
  unfold doorInv
  iNamed Hinv
  wp_auto
  imod firstApp.commit names (fun _ _ => CoPset.mem_full) requestId .pass _ passed true passed
    ⟨rfl, rfl⟩ $$ Happ Hstate Hleft with ⟨Hstate, Hleft⟩
  wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlocked Hpassed Hstate]
  · inext
    iexists true
    iframe
  cases passed with
  | true =>
    wp_auto
    wp_apply wp_ResponseWriter_Write $$ [$Hw] as Hw
    iapply HΦ $$ %(responseOf true)
    iframe
    ipureintro; decide
  | false =>
    wp_auto
    wp_apply wp_ResponseWriter_Write $$ [$Hw] as Hw
    iapply HΦ $$ %(responseOf false)
    iframe
    ipureintro; decide

theorem isDoor_isHandler (d : Loc) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.first -∗
      isDoor names d -∗
      isHandler (Contract.ofApp firstApp names).pre (Contract.ofApp firstApp names).post
        (interface.mk (go.PointerType door.ty) #d) := by
  iintro #Hpkg #Hdoor
  unfold isHandler
  rw [show (Contract.ofApp firstApp names : Contract GF).pre = fun requestId _ =>
      firstApp.remaining names requestId
        (.perform .pass fun passed => .respond (responseOf passed)) from rfl,
    show (Contract.ofApp firstApp names : Contract GF).post = fun requestId _ response =>
      firstApp.remaining names requestId (.respond response) from rfl]
  iintro !> %w %r %requestId %request %Φ !> ⟨-, Hw, Hleft⟩ HΦ
  wp_apply wp_ServeHTTP names d w r requestId $$ [$Hpkg $Hdoor $Hw $Hleft] as %response Hanswer
  iapply HΦ $$ Hanswer

/-! ## The program -/

omit [HasExt tcpExt] in
theorem wp_fail (message : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! fail)) (Val #message)) {{ RET #(); True }} := by
  wp_start
  iapply HΦ; itrivial

theorem wp_main :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.first ∗
        httpInvAll Limits.default (Contract.ofApp firstApp names).onWire ∗
        firstApp.isApp names ∗ firstApp.modelState names false }}
      (App (Val (@! main)) (Val #()))
    {{ RET #(); True }} := by
  wp_start as ⟨#Hhttp, #Happ, Hstate⟩
  wp_apply wandler.wp_Listen as %l %ok _
  cases ok
  · wp_auto
    wp_apply wp_fail
    iapply HΦ; itrivial
  wp_auto
  irename «$v0» => Hmu
  generalize «$v0_ptr» = mu at *
  wp_alloc d as Hfields
  iStructNamed Hfields
  ipersist mu
  imod sync.init_Mutex (doorInv names d) ⊤ mu $$ Hmu [passed Hstate] with ⟨%γ, #Hmu⟩
  · inext
    unfold doorInv
    iexists false
    iframe
  ihave #Hdoor : isDoor names d $$ []
  · unfold isDoor
    iexists mu, γ
    iframe #
  wp_apply wandler.wp_ServeAll (Contract.ofApp firstApp names) l
    (interface.mk (go.PointerType door.ty) #d) _ $$ []
  · rw [limitsOf_zero]
    ihave #Hlog := isLog_nil
    iframe #
    iapply isDoor_isHandler names d $$ [] Hdoor
    iPkgInit
  iapply HΦ; itrivial

/-! ## The whole program: the packages, then `main` -/

theorem wp_initialize' (table : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.github_com.iasakura.wandler.cmd.first table) :
    {{ ownInitializing table }}
      (App (Val initialize') (Val #()))
    {{ RET #(); ownInitializing table ∗
        isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.first }} := by
  wp_start as Hown
  iapply wp_package_init (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  wp_apply wandler.tcp.wp_initialize' _ Hinit.2.2.2.1 $$ Hown as ⟨Hown, #Htcp⟩
  wp_apply wandler.wp_initialize' _ Hinit.2.2.1 $$ Hown as ⟨Hown, #Hwandler⟩
  wp_apply sync.wp_initialize' _ Hinit.2.1 $$ Hown as ⟨Hown, #Hsync⟩
  iframe Hown
  is_pkg_init_finish

/-- What each package has after its initialization. -/
def table (package : GoString) : IProp GF :=
  if package = pkg_id.github_com.iasakura.wandler.cmd.first then
    isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.first
  else if package = pkg_id.github_com.iasakura.wandler then
    isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler
  else if package = pkg_id.github_com.iasakura.wandler.tcp then
    isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.tcp
  else if package = pkg_id.github_com.iasakura.wandler.hpack then
    isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.hpack
  else if package = pkg_id.github_com.iasakura.wandler.h2 then
    isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.h2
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

omit [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] go_gctx hG sem package_sem in
theorem table_ok :
    GetIsPkgInitProp pkg_id.github_com.iasakura.wandler.cmd.first (table (GF := GF)) := by
  have h1 : table (GF := GF) pkg_id.github_com.iasakura.wandler.cmd.first = isPkgInit _ := rfl
  have h2 : table (GF := GF) pkg_id.github_com.iasakura.wandler = isPkgInit _ := rfl
  have h3 : table (GF := GF) pkg_id.github_com.iasakura.wandler.tcp = isPkgInit _ := rfl
  have hpack : table (GF := GF) pkg_id.github_com.iasakura.wandler.hpack = isPkgInit _ := rfl
  have h2' : table (GF := GF) pkg_id.github_com.iasakura.wandler.h2 = isPkgInit _ := rfl
  have h4 : table (GF := GF) pkg_id.sync = isPkgInit _ := rfl
  have h5 : table (GF := GF) pkg_id.sync.atomic = isPkgInit _ := rfl
  have h6 : table (GF := GF) pkg_id.internal.gomodel = isPkgInit _ := rfl
  have h7 : table (GF := GF) pkg_id.internal.race = isPkgInit _ := rfl
  have h8 : table (GF := GF) pkg_id.internal.sync = isPkgInit _ := rfl
  have h9 : table (GF := GF) pkg_id.internal.synctest = isPkgInit _ := rfl
  have h10 : table (GF := GF) pkg_id.unsafe = isPkgInit _ := rfl
  repeat' first | exact trivial | assumption | refine ⟨?_, ?_⟩

/-- What Go runs. -/
def program : Expr :=
  Seq (App (Val initialize') (Val #()))
    (App (App (Val (GoInstruction (FuncResolve main []))) (Val #())) (Val #()))

theorem wp_program :
    ⊢@{IProp GF} httpInvAll Limits.default (Contract.ofApp firstApp names).onWire -∗
      firstApp.isApp names -∗ firstApp.modelState names false -∗ ownGoState ∅ -∗
      WP program @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro #Hhttp #Happ Hstate Hgs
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
  wp_apply wp_main names $$ [Hstate]
  · iframe # ∗
  ipureintro; rfl

end proof

/-! ## Every execution of the program -/

section executions
attribute [local instance] netExts netExtsSemantics netExtsInterp netExts_hasTcp

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics] [Assumptions]
  {history : List NetEvent} {threads : List Expr} {machine : CfgState}

theorem program_adequate (execution : Execution program history threads machine) :
    (Wf (historyOf Limits.default H2.hpack history) ∧
      firstApp.ProducesOnWire (historyOf Limits.default H2.hpack history)) ∧
      ∀ thread ∈ threads, RealNotStuck thread machine ∧ ¬ UnrecoveredPanic thread := by
  refine firstApp.adequacy_all Limits.default program (fun {hG} names sameContext => ?_) execution
  obtain ⟨G, ⟨Lexts, Llctx, Lheap, Lgs, Lthr, Lcr⟩⟩ := hG
  cases sameContext
  letI hG : HeapGS .hasLC serverGF := ⟨G, ⟨Lexts, Llctx, Lheap, Lgs, Lthr, Lcr⟩⟩
  exact wp_program names

/-- What clients see is what the framework promises to every application (`Wf`) and what the model
allows (`App.ProducesOnWire`). The responses need not be in the order of the requests, as they are
in HTTP/1.1 (`InOrder`): in HTTP/2 they may leave in any order. -/
theorem program_correct (execution : Execution program history threads machine) :
    Wf (historyOf Limits.default H2.hpack history) ∧
      firstApp.ProducesOnWire (historyOf Limits.default H2.hpack history) :=
  (program_adequate execution).1

theorem program_safe (execution : Execution program history threads machine) :
    ∀ thread ∈ threads, RealNotStuck thread machine ∧ ¬ UnrecoveredPanic thread :=
  (program_adequate execution).2

/-- At most one request is told that it is the first, on all connections together, whatever versions
of HTTP the clients speak. -/
theorem one_first (execution : Execution program history threads machine)
    {i j : ReqId} {response response' : Response}
    (sent : .resp i response ∈ historyOf Limits.default H2.hpack history)
    (sent' : .resp j response' ∈ historyOf Limits.default H2.hpack history)
    (isFirst : response.body = ascii "You are the first.\n")
    (isFirst' : response'.body = ascii "You are the first.\n") : i = j := by
  obtain ⟨answers, produces, onWire⟩ := (program_adequate execution).1.2
  -- the handler answered with the same body
  have answered : ∀ {k : ReqId} {v : Response},
      .resp k v ∈ historyOf Limits.default H2.hpack history → v.body = firstText →
      ∃ answer, .resp k answer ∈ answers ∧ answer.body = firstText := by
    intro k v sent isFirst
    obtain ⟨before, after, split⟩ := List.append_of_mem sent
    obtain ⟨_, answer, _, rfl, -, rfl, -⟩ := wire_split (onWire.trans split)
    have body := Response.onWire_of_body (by rw [isFirst]; decide)
    exact ⟨answer, by simp, by rw [body] at isFirst; exact isFirst⟩
  obtain ⟨_, sent, isFirst⟩ := answered sent isFirst
  obtain ⟨_, sent', isFirst'⟩ := answered sent' isFirst'
  exact First.one_first produces sent sent' isFirst isFirst'

end executions

end github_com.iasakura.wandler.cmd.first

end Perennial
