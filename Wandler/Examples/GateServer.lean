/-
The program `cmd/gate/main.go`, which asks another server whom it may show its document.

The handler asks with `wandler.AskLine`, whose rule is `wp_AskLine` (`Wandler/Proof/AskLine.lean`):
one step of a procedure, `Procedure.ask`.

The program reads two settings (package `settings`): `listen`, the address to listen on, and
`checker`, the address of the other server. The model depends on the second (`planApp checker`), so
`wp_main` is for a node of whose settings `checkerOf` gives `checker`. The model does not depend on
the first: nodes may listen on different addresses.

`wp_program` is the proof of the whole program, for any machine that has the network, `tcp.Dial` and
the settings. The theorems about its executions are in `Wandler/Examples/GateNodes.lean`.
-/
module

public import Wandler.Dial.CallsAdequacy
public import Wandler.Proof.Settings
public import Wandler.Examples.Gate
public import Wandler.Proof.AskLine
public import Wandler.Proof.Init
public import Wandler.Proof.Serve
public import Wandler.Proof.Url
public import Wandler.Proof.Writer
public import Wandler.GeneratedProof.github_com.iasakura.wandler.cmd.gate

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.perennial.goose.model.strings (wp_string_len)

namespace github_com.iasakura.wandler.cmd.gate

/-- What the program implements, when the other server is at `checker`. -/
abbrev planApp (checker : Bytes) : Wandler.App :=
  Gate.gateApp checker (ascii "The plan is secret.\n")

/-- The address of the other server that a node with these settings asks: the setting `checker`,
or `localhost:8081` if that is not set. -/
def checkerOf (settings : Settings) : Bytes :=
  if settings (go!"checker") = [] then ascii "localhost:8081" else settings (go!"checker")

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt dialExt]
  [HasExt settingsExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.cmd.gate.Assumptions]

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.github_com.iasakura.wandler.cmd.gate :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.github_com.iasakura.wandler.cmd.gate :=
  build_get_is_pkg_init_wf

/-! ## The handler -/

variable (names : CallNames) (checker : Bytes)

def isGate (g : Loc) : IProp GF :=
  iprop("#Hchecker" ∷ g.[gate, go!"checker"] ↦□ (checker : GoString) ∗
    "#Hcontent" ∷ g.[gate, go!"content"] ↦□ (ascii "The plan is secret.\n" : GoString) ∗
    "#Hcalls" ∷ callsInv Unit names ∗
    "#Happ" ∷ (planApp checker).isApp names.app)

instance isGate_persistent (g : Loc) : Persistent (isGate (GF := GF) names checker g) := by
  unfold isGate named; infer_instance

theorem wp_ServeHTTP (g w r : Loc) (requestId : ReqId) (request : Wandler.Request) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.gate ∗
        isGate names checker g ∗ ownWriter w .initial ∗ ownRequest r request ∗
        (planApp checker).remaining names.app requestId ((planApp checker).procedure request) }}
      (App (App (Val (g @!! go.GoType.PointerType gate.ty @!! go!"ServeHTTP")) (Val #w))
        (Val #r))
    {{ (response : Response), RET #(); ownWriter w response ∗ ⌜response.Valid⌝ ∗
        (planApp checker).remaining names.app requestId (.respond response) }} := by
  wp_start as ⟨#Hgate, Hw, Hr, Hleft⟩
  unfold isGate
  iNamed Hgate
  wp_auto
  wp_apply wandler.wp_Request_Header r request (go!"token") $$ [$Hr] as ⟨Hr, %Hn⟩
  by_cases one : ∃ token, request.header (ascii "token") = [token]
  · obtain ⟨token, isToken⟩ := one
    rw [show (planApp checker).procedure request = .ask ⟨checker, token ++ go!"\n"⟩
        fun answer => .respond (Gate.responseTo (ascii "The plan is secret.\n") answer) by
      show Gate.procedure _ _ request = _
      unfold Gate.procedure; rw [isToken]; rfl,
      show request.header (go!"token") = [token] from isToken, show [token].headD [] = token from rfl]
    rw [decide_true_of (by simp)]
    wp_auto
    ihave #Hasks := App.mayAsk_request names requestId $$ Hcalls Happ
    wp_apply wandler.wp_AskLine (State := Unit) names _ checker (token ++ go!"\n") (fun answer =>
        .respond (Gate.responseTo (ascii "The plan is secret.\n") answer))
      $$ [$Hasks $Hleft] as %answer Hleft
    cases answer with
    | none =>
      simp only [Option.getD_none, Option.isSome_none]
      wp_auto
      wp_apply wandler.wp_ResponseWriter_WriteHeader w _ 502 (by omega) $$ [$Hw] as Hw
      wp_apply wandler.wp_ResponseWriter_Write $$ [$Hw] as Hw
      iapply HΦ $$ %Gate.badGateway
      iframe
      ipureintro; decide
    | some answer =>
    simp only [Option.getD_some, Option.isSome_some]
    wp_auto
    by_cases isYes : answer = Gate.yes
    · rw [show Gate.responseTo (ascii "The plan is secret.\n") (some answer) =
          Gate.shown (ascii "The plan is secret.\n") by simp [Gate.responseTo, isYes],
        decide_true_of (show answer = go!"yes\n" from isYes)]
      wp_auto
      wp_apply wandler.wp_ResponseWriter_Write $$ [$Hw] as Hw
      iapply HΦ $$ %(Gate.shown (ascii "The plan is secret.\n"))
      iframe
      ipureintro; decide
    · rw [show Gate.responseTo (ascii "The plan is secret.\n") (some answer) =
          Gate.forbidden by simp [Gate.responseTo, isYes],
        decide_false_of (show ¬ answer = go!"yes\n" from isYes)]
      wp_auto
      wp_apply wandler.wp_ResponseWriter_WriteHeader w _ 403 (by omega) $$ [$Hw] as Hw
      wp_apply wandler.wp_ResponseWriter_Write $$ [$Hw] as Hw
      iapply HΦ $$ %Gate.forbidden
      iframe
      ipureintro; decide
  · rw [show (planApp checker).procedure request = .respond Gate.unauthorized by
      show Gate.procedure _ _ request = _
      unfold Gate.procedure
      split
      · next token isToken => exact absurd ⟨token, isToken⟩ one
      · rfl,
      decide_false_of fun h => one (List.length_eq_one_iff.1
        (show (request.header (go!"token")).length = 1 by word))]
    wp_auto
    wp_apply wandler.wp_ResponseWriter_WriteHeader w _ 401 (by omega) $$ [$Hw] as Hw
    wp_apply wandler.wp_ResponseWriter_Write $$ [$Hw] as Hw
    iapply HΦ $$ %Gate.unauthorized
    iframe
    ipureintro; decide

theorem isGate_isHandler (g : Loc) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.gate -∗
      isGate names checker g -∗
      isHandler (Contract.ofApp (planApp checker) names.app).pre
        (Contract.ofApp (planApp checker) names.app).post
        (interface.mk (go.PointerType gate.ty) #g) := by
  iintro #Hpkg #Hgate
  unfold isHandler
  rw [show (Contract.ofApp (planApp checker) names.app : Contract GF).pre = fun requestId request =>
      (planApp checker).remaining names.app requestId ((planApp checker).procedure request)
      from rfl,
    show (Contract.ofApp (planApp checker) names.app : Contract GF).post =
      fun requestId _ response =>
        (planApp checker).remaining names.app requestId (.respond response) from rfl]
  iintro !> %w %r %requestId %request %Φ !> ⟨Hr, Hw, Hleft⟩ HΦ
  wp_apply wp_ServeHTTP names checker g w r requestId request $$ [$Hpkg $Hgate $Hw $Hr $Hleft]
    as %response Hanswer
  iapply HΦ $$ Hanswer

/-! ## The program -/

omit [HasExt tcpExt] [HasExt dialExt] in
theorem wp_fail (message : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! fail)) (Val #message)) {{ RET #(); True }} := by
  wp_start
  iapply HΦ; itrivial

theorem wp_main (configured : checkerOf (nodeSettings GF) = checker) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.gate ∗
        httpInv Limits.default (Contract.ofApp (planApp checker) names.app).toOrdered.onWire ∗
        (planApp checker).isApp names.app ∗ callsInv Unit names }}
      (App (Val (@! main)) (Val #()))
    {{ RET #(); True }} := by
  wp_start as ⟨#Hhttp, #Happ, #Hcalls⟩
  wp_apply wandler.settings.wp_Get (go!"listen")
  -- the address to listen on: the setting, or the default
  by_cases noListen : nodeSettings GF (go!"listen") = []
  all_goals first | rw [decide_true_of noListen] | rw [decide_false_of noListen]
  all_goals (
    wp_auto
    wp_apply wandler.wp_Listen as %l %ok _
    cases ok
    · wp_auto
      wp_apply wp_fail
      iapply HΦ; itrivial
    wp_auto
    wp_apply wandler.settings.wp_Get (go!"checker")
    -- the address of the other server: the setting, or the default, as `checkerOf` says
    by_cases noChecker : nodeSettings GF (go!"checker") = []
    all_goals first | rw [decide_true_of noChecker] | rw [decide_false_of noChecker]
    all_goals (
      have known := configured
      unfold checkerOf at known
      first
        | rw [ite_eq_left noChecker,
            show ascii "localhost:8081" = go!"localhost:8081" from rfl] at known
        | rw [ite_eq_right noChecker] at known
      subst known
      wp_auto
      irename «$r0» => Hfields
      generalize «$r0_ptr» = g at *
      iStructNamed Hfields
      ipersist checker
      ipersist content
      ihave #Hgate : isGate names _ g $$ []
      · unfold isGate
        rw [show ascii "The plan is secret.\n" = go!"The plan is secret.\n" from rfl]
        iframe #
      wp_apply wandler.wp_Serve (Contract.ofApp (planApp _) names.app).toOrdered l
        (interface.mk (go.PointerType gate.ty) #g) _ $$ []
      · rw [limitsOf_zero]
        ihave #Hlog := isLog_nil
        iframe #
        rw [Contract.toOrdered_pre, Contract.toOrdered_post]
        iapply isGate_isHandler names _ g $$ [] Hgate
        iPkgInit
      iapply HΦ; itrivial))

/-! ## The whole program: the packages, then `main` -/

theorem wp_initialize' (table : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.github_com.iasakura.wandler.cmd.gate table) :
    {{ ownInitializing table }}
      (App (Val initialize') (Val #()))
    {{ RET #(); ownInitializing table ∗
        isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.gate }} := by
  wp_start as Hown
  iapply wp_package_init (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  wp_apply wandler.tcp.wp_initialize' _ Hinit.2.2.2.1 $$ Hown as ⟨Hown, #Htcp⟩
  wp_apply wandler.settings.wp_initialize' _ Hinit.2.2.1 $$ Hown as ⟨Hown, #Hsettings⟩
  wp_apply wandler.wp_initialize' _ Hinit.2.1 $$ Hown as ⟨Hown, #Hwandler⟩
  iframe Hown
  is_pkg_init_finish

/-- What each package has after its initialization. -/
def table (package : GoString) : IProp GF :=
  if package = pkg_id.github_com.iasakura.wandler.cmd.gate then
    isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.gate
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

omit [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt dialExt]
  [HasExt settingsExt] go_gctx hG sem package_sem in
theorem table_ok :
    GetIsPkgInitProp pkg_id.github_com.iasakura.wandler.cmd.gate (table (GF := GF)) := by
  have h1 : table (GF := GF) pkg_id.github_com.iasakura.wandler.cmd.gate = isPkgInit _ := rfl
  have h2 : table (GF := GF) pkg_id.github_com.iasakura.wandler = isPkgInit _ := rfl
  have h3 : table (GF := GF) pkg_id.github_com.iasakura.wandler.tcp = isPkgInit _ := rfl
  have hsettings : table (GF := GF) pkg_id.github_com.iasakura.wandler.settings = isPkgInit _ :=
    rfl
  have hpack : table (GF := GF) pkg_id.github_com.iasakura.wandler.hpack = isPkgInit _ := rfl
  have h2 : table (GF := GF) pkg_id.github_com.iasakura.wandler.h2 = isPkgInit _ := rfl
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

theorem wp_program (configured : checkerOf (nodeSettings GF) = checker) :
    ⊢@{IProp GF}
      httpInv Limits.default (Contract.ofApp (planApp checker) names.app).toOrdered.onWire -∗
      (planApp checker).isApp names.app -∗ callsInv Unit names -∗ ownGoState ∅ -∗
      WP program @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro #Hhttp #Happ #Hcalls Hgs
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
  wp_apply wp_main names checker configured $$ []
  · iframe #
  ipureintro; rfl

end proof

end github_com.iasakura.wandler.cmd.gate

end Perennial
