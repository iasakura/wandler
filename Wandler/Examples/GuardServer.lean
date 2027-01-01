/-
The program `cmd/guard/main.go`, which asks another HTTP server whom it may show its document.

It is `cmd/gate` (`Wandler/Examples/GateServer.lean`) with the function `Ask` of Wandler in the place of
a protocol of its own. The proof of its handler has one step for the call, by `wandler.wp_Ask`.

The program reads three settings (package `settings`): `listen`, the address to listen on, `checker`, the
address of the other server, and `checker-scheme`, whether to ask it over HTTP or HTTPS. The model depends
on the second only (`secretApp checker`): the record of the connections that a program opens has what is
inside TLS, and does not say whether there is TLS.

The last section has theorems about the executions of the program, which the operational semantics
of Go defines: any number of processes of the program, the nodes, each of which may crash and start again
at any time (`ServiceExecution`, `Wandler/Service/Machine.lean`). They do not mention Iris. Each node is
started with settings from which `checkerOf` gives the same address `checker`. `history` is the record of
the clients' connections of all nodes, and `dialed` that of the connections that the nodes opened:

* `program_correct`: the HTTP history is well-formed and in the order of HTTP/1.1, and there is one
  run of the model `guardApp checker` that has this history and made the calls which the network carried.
* `program_safe`: no thread of any node panics or gets stuck.
* `shown_only_if_accepted`: a response with the status 200 was sent only after the server at `checker` had
  answered 200 to the credentials of its request: the bytes that the program sent to that server are a
  request of RFC 9112 about them, and the bytes that came back are a response of RFC 9112 with this
  status (`Accepts`). `accepted_each_time`: it said so on a connection that no other such response has,
  so the program does not use an old answer.
* `sends_only_credentials`: the program sends nothing to other servers but questions about credentials
  of requests that arrived, and sends them to `checker` only.
-/
module

public import Wandler.Examples.Guard
public import Wandler.Proof.HttpClient
public import Wandler.Proof.Init
public import Wandler.Proof.Serve
public import Wandler.Proof.Settings
public import Wandler.Proof.Writer
public import Wandler.Service.Adequacy
public import Wandler.GeneratedProof.github_com.iasakura.wandler.cmd.guard

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.iasakura.wandler.cmd.guard

/-- What the program implements, when the other server is at `checker`. -/
abbrev secretApp (checker : Bytes) : Wandler.App :=
  Guard.guardApp checker (ascii "The plan is secret.\n")

/-- The value of a setting, or `otherwise` if it is not set. -/
def settingOr (settings : Settings) (name otherwise : GoString) : GoString :=
  if settings name = [] then otherwise else settings name

/-- The address of the other server that a node with these settings asks: the setting `checker`,
or `localhost:8081` if that is not set. -/
def checkerOf (settings : Settings) : Bytes :=
  settingOr settings (go!"checker") (ascii "localhost:8081")

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt dialExt]
  [HasExt settingsExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.cmd.guard.Assumptions]

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.github_com.iasakura.wandler.cmd.guard :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.github_com.iasakura.wandler.cmd.guard :=
  build_get_is_pkg_init_wf

/-! ## The handler -/

omit [HasExt tcpExt] [HasExt dialExt] in
theorem wp_question (credentials : GoString) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.guard }}
      (App (Val (@! question)) (Val #credentials))
    {{ (p : Loc), RET #p; ownRequest p { Guard.question credentials with proto := go!"" } }} := by
  wp_start
  wp_auto
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %fields ⟨Hfields, -⟩
  wp_auto
  iapply HΦ
  unfold ownRequest
  iexists _, go!""
  rw [show Guard.question credentials = Wandler.Request.mk go!"GET" go!"/check"
    [⟨go!"authorization", credentials⟩] [] (Guard.question credentials).proto by
      rw [show go!"GET" = ascii "GET" by decide, show go!"/check" = ascii "/check" by decide,
        show go!"authorization" = ascii "authorization" by decide]
      rfl,
    show List.map Wandler.Field.toGo [⟨go!"authorization", credentials⟩] =
      [github_com.iasakura.wandler.Field.mk go!"authorization" credentials] from rfl]
  iframe

variable (names : CallNames) (checker : Bytes)

def isGuard (g : Loc) : IProp GF :=
  iprop("#Hchecker" ∷ g.[guard, go!"checker"] ↦□ (checker : GoString) ∗
    "#Htls" ∷ (∃ tls : Bool, g.[guard, go!"tls"] ↦□ tls) ∗
    "#Hcontent" ∷ g.[guard, go!"content"] ↦□ (ascii "The plan is secret.\n" : GoString) ∗
    "#Hcalls" ∷ callsInv Unit names ∗
    "#Happ" ∷ (secretApp checker).isApp names.app)

instance isGuard_persistent (g : Loc) : Persistent (isGuard (GF := GF) names checker g) := by
  unfold isGuard named; infer_instance

theorem wp_ServeHTTP (g w r : Loc) (requestId : ReqId) (request : Wandler.Request) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.guard ∗
        isGuard names checker g ∗ ownWriter w .initial ∗ ownRequest r request ∗
        (secretApp checker).remaining names.app requestId ((secretApp checker).procedure request) }}
      (App (App (Val (g @!! go.GoType.PointerType guard.ty @!! go!"ServeHTTP")) (Val #w))
        (Val #r))
    {{ (response : Response), RET #(); ownWriter w response ∗ ⌜response.Valid⌝ ∗
        (secretApp checker).remaining names.app requestId (.respond response) }} := by
  wp_start as ⟨#Hguard, Hw, Hr, Hleft⟩
  unfold isGuard
  iNamed Hguard
  icases Htls with ⟨%tls, #Htls⟩
  wp_auto
  wp_apply wandler.wp_Request_Header r request (go!"authorization") $$ [$Hr] as ⟨Hr, %Hn⟩
  by_cases one : ∃ credentials, request.header (ascii "authorization") = [credentials]
  · obtain ⟨credentials, areCredentials⟩ := one
    rw [show (secretApp checker).procedure request = .askHttp checker
          (Guard.question credentials)
          fun answer => .respond (Guard.responseTo (ascii "The plan is secret.\n") answer) by
        show Guard.procedure _ _ request = _
        unfold Guard.procedure; rw [areCredentials],
      show request.header (go!"authorization") = [credentials] from areCredentials,
      show [credentials].headD [] = credentials from rfl]
    rw [decide_true_of (by simp)]
    wp_auto
    wp_apply wp_question credentials $$ [$Hpkg] as %q Hq
    wp_apply wandler.wp_Ask (initial := ()) (step := fun _ _ _ _ => False)
      (procedure := Guard.procedure checker (ascii "The plan is secret.\n")) names
      requestId checker q (Guard.question credentials) go!"" _ _
      $$ [$Hcalls $Happ $Hq $Hleft] as %answer %ok ⟨-, Hanswer⟩
    cases ok with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      wp_auto
      wp_apply wandler.wp_ResponseWriter_WriteHeader w _ 502 (by omega) $$ [$Hw] as Hw
      wp_apply wandler.wp_ResponseWriter_Write $$ [$Hw] as Hw
      iapply HΦ $$ %Guard.badGateway
      iframe
      ipureintro; decide
    | true =>
    simp only [↓reduceIte]
    icases Hanswer with ⟨%v, Hv, Hleft⟩
    unfold ownAnswer
    icases Hv with ⟨%fields, Hv, -, %small⟩
    wp_auto
    by_cases accepted : v.status = 200
    · rw [show Guard.responseTo (ascii "The plan is secret.\n") (some v) =
          Guard.shown (ascii "The plan is secret.\n") by simp [Guard.responseTo, accepted],
        decide_true_of (show W64 (v.status : Int) = W64 200 by rw [accepted]; rfl)]
      wp_auto
      wp_apply wandler.wp_ResponseWriter_Write $$ [$Hw] as Hw
      iapply HΦ $$ %(Guard.shown (ascii "The plan is secret.\n"))
      iframe
      ipureintro; decide
    · rw [show Guard.responseTo (ascii "The plan is secret.\n") (some v) =
          Guard.forbidden by simp [Guard.responseTo, accepted],
        decide_false_of (show ¬ W64 (v.status : Int) = W64 200 by word)]
      wp_auto
      wp_apply wandler.wp_ResponseWriter_WriteHeader w _ 403 (by omega) $$ [$Hw] as Hw
      wp_apply wandler.wp_ResponseWriter_Write $$ [$Hw] as Hw
      iapply HΦ $$ %Guard.forbidden
      iframe
      ipureintro; decide
  · rw [show (secretApp checker).procedure request = .respond Guard.unauthorized by
      show Guard.procedure _ _ request = _
      unfold Guard.procedure
      split
      · next credentials areCredentials => exact absurd ⟨credentials, areCredentials⟩ one
      · rfl,
      decide_false_of fun h => one (List.length_eq_one_iff.1
        (show (request.header (go!"authorization")).length = 1 by word))]
    wp_auto
    wp_apply wandler.wp_ResponseWriter_WriteHeader w _ 401 (by omega) $$ [$Hw] as Hw
    wp_apply wandler.wp_ResponseWriter_Write $$ [$Hw] as Hw
    iapply HΦ $$ %Guard.unauthorized
    iframe
    ipureintro; decide

theorem isGuard_isHandler (g : Loc) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.guard -∗
      isGuard names checker g -∗
      isHandler (Contract.ofApp (secretApp checker) names.app).pre
        (Contract.ofApp (secretApp checker) names.app).post
        (interface.mk (go.PointerType guard.ty) #g) := by
  iintro #Hpkg #Hguard
  unfold isHandler
  rw [show (Contract.ofApp (secretApp checker) names.app : Contract GF).pre = fun requestId request =>
      (secretApp checker).remaining names.app requestId ((secretApp checker).procedure request)
      from rfl,
    show (Contract.ofApp (secretApp checker) names.app : Contract GF).post =
      fun requestId _ response =>
        (secretApp checker).remaining names.app requestId (.respond response) from rfl]
  iintro !> %w %r %requestId %request %Φ !> ⟨Hr, Hw, Hleft⟩ HΦ
  wp_apply wp_ServeHTTP names checker g w r requestId request $$ [$Hpkg $Hguard $Hw $Hr $Hleft]
    as %response Hanswer
  iapply HΦ $$ Hanswer

/-! ## The program -/

omit [HasExt tcpExt] [HasExt dialExt] in
theorem wp_fail (message : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! fail)) (Val #message)) {{ RET #(); True }} := by
  wp_start
  iapply HΦ; itrivial

theorem wp_setting (name otherwise : GoString) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.guard }}
      (App (App (Val (@! setting)) (Val #name)) (Val #otherwise))
    {{ RET #(settingOr (nodeSettings GF) name otherwise); True }} := by
  wp_start
  wp_auto
  wp_apply wandler.settings.wp_Get name
  unfold settingOr
  by_cases unset : nodeSettings GF name = []
  · rw [decide_true_of unset, ite_eq_left unset]
    wp_auto
    iapply HΦ; itrivial
  · rw [decide_false_of unset, ite_eq_right unset]
    wp_auto
    iapply HΦ; itrivial

theorem wp_main (configured : checkerOf (nodeSettings GF) = checker) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.guard ∗
        httpInv Limits.default (Contract.ofApp (secretApp checker) names.app).toOrdered.onWire ∗
        (secretApp checker).isApp names.app ∗ callsInv Unit names }}
      (App (Val (@! main)) (Val #()))
    {{ RET #(); True }} := by
  subst configured
  wp_start as ⟨#Hhttp, #Happ, #Hcalls⟩
  wp_apply wp_setting (go!"checker-scheme") (go!"http") $$ [$Hpkg]
  generalize settingOr (nodeSettings GF) (go!"checker-scheme") (go!"http") = scheme
  by_cases known : scheme = go!"http" ∨ scheme = go!"https"
  case neg =>
    rw [decide_false_of fun http => known (Or.inl http)]
    wp_auto
    rw [decide_false_of fun https => known (Or.inr https)]
    wp_auto
    wp_apply wp_fail
    iapply HΦ; itrivial
  rcases known with http | https
  all_goals first
    | rw [decide_true_of http]
    | rw [decide_false_of (show scheme ≠ go!"http" by rw [https]; decide)]
      wp_auto
      rw [decide_true_of https]
  all_goals (
    wp_auto
    wp_apply wp_setting (go!"checker") (go!"localhost:8081") $$ [$Hpkg]
    irename «$r0» => Hfields
    generalize «$r0_ptr» = g at *
    iStructNamed Hfields
    ipersist checker
    ipersist tls
    ipersist content
    wp_apply wp_setting (go!"listen") (go!"localhost:8080") $$ [$Hpkg]
    wp_apply wandler.wp_Listen as %l %ok _
    cases ok
    · wp_auto
      wp_apply wp_fail
      iapply HΦ; itrivial
    wp_auto
    ihave #Hguard : isGuard names (checkerOf (nodeSettings GF)) g $$ []
    · unfold isGuard checkerOf
      rw [show ascii "localhost:8081" = go!"localhost:8081" from rfl,
        show ascii "The plan is secret.\n" = go!"The plan is secret.\n" from rfl]
      iframe #
      iexists _
      iframe #
    wp_apply wandler.wp_Serve (Contract.ofApp (secretApp _) names.app).toOrdered l
      (interface.mk (go.PointerType guard.ty) #g) _ $$ []
    · rw [limitsOf_zero]
      ihave #Hlog := isLog_nil
      iframe #
      rw [Contract.toOrdered_pre, Contract.toOrdered_post]
      iapply isGuard_isHandler names _ g $$ [] Hguard
      iPkgInit
    iapply HΦ; itrivial)

/-! ## The whole program: the packages, then `main` -/

theorem wp_initialize' (table : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.github_com.iasakura.wandler.cmd.guard table) :
    {{ ownInitializing table }}
      (App (Val initialize') (Val #()))
    {{ RET #(); ownInitializing table ∗
        isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.guard }} := by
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
  if package = pkg_id.github_com.iasakura.wandler.cmd.guard then
    isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.guard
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
    GetIsPkgInitProp pkg_id.github_com.iasakura.wandler.cmd.guard (table (GF := GF)) := by
  have h1 : table (GF := GF) pkg_id.github_com.iasakura.wandler.cmd.guard = isPkgInit _ := rfl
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
      httpInv Limits.default (Contract.ofApp (secretApp checker) names.app).toOrdered.onWire -∗
      (secretApp checker).isApp names.app -∗ callsInv Unit names -∗ ownGoState ∅ -∗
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

/-! ## Every execution of the program -/

section executions
attribute [local instance] serviceExts serviceExtsSemantics serviceExtsInterp serviceExts_hasTcp
  serviceExts_hasKv serviceExts_hasDial serviceExts_hasClock serviceExts_hasReflect
  serviceExts_hasSettings serviceExtsCrashInterp

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics] [Assumptions]
  {checker : Bytes} {store : KvStore} {history : List NetEvent} {dialed : List DialEvent}
  {system : DistCfg}

/-- The settings of a node that asks the server at `checker`, over HTTP or HTTPS. -/
def AsksAt (checker : Bytes) (settings : Settings) : Prop := checkerOf settings = checker

theorem program_adequate
    (execution : ServiceExecution program (AsksAt checker) store history dialed system) :
    (Wf (httpOf Limits.default history) ∧
      (secretApp checker).ProducesWithCalls WithCalls.calls (httpOf Limits.default history)
        (exchanges dialed)) ∧
      ∀ (node : Nat) (threads : List Expr) (σ : state),
        system.nodes[node]? = some (threads, σ) →
        ∀ thread ∈ threads,
          RealNotStuck thread (σ, system.global) ∧ ¬ UnrecoveredPanic thread := by
  refine App.adequacy_service () _ _ Limits.default program (AsksAt checker) store
    (fun _ _ => True) trivial (fun {hG} names sameContext configured => ?_) execution
  obtain ⟨G, ⟨Lexts, Llctx, Lheap, Lgs, Lthr, Lcr⟩⟩ := hG
  cases sameContext
  letI hG : HeapGS .hasLC serverGF := ⟨G, ⟨Lexts, Llctx, Lheap, Lgs, Lthr, Lcr⟩⟩
  iintro Hhttp Happ Hcalls - Hgs
  iapply wp_program names checker configured $$ Hhttp Happ Hcalls Hgs

/-- What clients see of all the nodes together is what the framework promises to every application
(`Wf`), the order of HTTP/1.1 (`InOrder`) and what the model allows, in a run whose calls are the
connections that the nodes opened (`App.ProducesWithCalls`). -/
theorem program_correct
    (execution : ServiceExecution program (AsksAt checker) store history dialed system) :
    Wf (httpOf Limits.default history) ∧ InOrder (httpOf Limits.default history) ∧
      (secretApp checker).ProducesWithCalls WithCalls.calls (httpOf Limits.default history)
        (exchanges dialed) :=
  ⟨(program_adequate execution).1.1, inOrder_httpOf Limits.default history,
    (program_adequate execution).1.2⟩

/-- No thread of any node has panicked, and none is stuck. -/
theorem program_safe
    (execution : ServiceExecution program (AsksAt checker) store history dialed system)
    {node : Nat} {threads : List Expr} {σ : state}
    (at_node : system.nodes[node]? = some (threads, σ)) :
    ∀ thread ∈ threads, RealNotStuck thread (σ, system.global) ∧ ¬ UnrecoveredPanic thread :=
  (program_adequate execution).2 node threads σ at_node

/-- A response with the status 200 to the request `requestId` has left. -/
def Shown (history : List Event) (requestId : ReqId) : Prop :=
  ∃ response : Response, .resp requestId response ∈ history ∧ response.status = 200

/-- On the connection `exchange`, the server at `checker` was asked about `credentials`, and answered
with the status 200. What was sent and what came back are as RFC 9112 has it: `IsRequest` says
which bytes are a request, and `IsAnswer` which are the response to a `GET`. -/
structure Accepts (checker credentials : Bytes) (exchange : Exchange) : Prop where
  address : exchange.address = checker
  asked : ∃ question : Rfc9112.Request, Rfc9112.IsRequest exchange.sent question ∧
    question.toRequest = Guard.questionAsSent checker credentials
  accepted : ∃ answer : Rfc9112.Response, IsAnswer (ascii "GET") exchange.received answer ∧
    answer.toResponse.status = 200

/-- Each request that got the document, at any node, has a connection to `checker` of its own, the one
with the number `connectionOf requestId` among the connections that the nodes opened, on which the
server there accepted the credentials of this request. So no answer is used twice: the nodes ask again
for each request, also when the credentials are the same. A connection is here the use of a TCP
connection for one question (`DialEvent`). Two requests may have used the same TCP connection, one after
the other. -/
theorem accepted_each_time
    (execution : ServiceExecution program (AsksAt checker) store history dialed system) :
    ∃ connectionOf : ReqId → Nat,
      (∀ requestId : ReqId, Shown (httpOf Limits.default history) requestId →
        ∃ (request : Wandler.Request) (credentials : Bytes) (exchange : Exchange),
          .req requestId request ∈ httpOf Limits.default history ∧
          request.header (ascii "authorization") = [credentials] ∧
          (exchanges dialed)[connectionOf requestId]? = some exchange ∧
          Accepts checker credentials exchange) ∧
      ∀ requestId requestId' : ReqId, Shown (httpOf Limits.default history) requestId →
        Shown (httpOf Limits.default history) requestId' →
        connectionOf requestId = connectionOf requestId' → requestId = requestId' := by
  obtain ⟨⟨-, trace, state, pending, run, onWire, carried⟩, -⟩ := program_adequate execution
  rw [← onWire]
  have accepted : ∀ requestId : ReqId, ∃ number : Nat,
      Shown (wire (httpEvents trace)) requestId →
      ∃ (request : Wandler.Request) (credentials received : Bytes) (answer : Rfc9112.Response),
        .req requestId request ∈ httpEvents trace ∧
        request.header (ascii "authorization") = [credentials] ∧
        (Guard.question credentials).Askable checker ∧
        Performed trace requestId
          (.start (httpCall checker (Guard.question credentials))) (.started number) ∧
        state.calls[number]? =
          some ⟨httpCall checker (Guard.question credentials), .answered received⟩ ∧
        IsAnswer (ascii "GET") received answer ∧ answer.toResponse.status = 200 := by
    intro requestId
    by_cases shown : Shown (wire (httpEvents trace)) requestId
    · obtain ⟨response, sent, isShown⟩ := shown
      obtain ⟨before, after, split⟩ := List.append_of_mem sent
      obtain ⟨before', answer, after', answers, -, rfl, -⟩ := wire_split split
      rw [Response.onWire_status] at isShown
      obtain ⟨request, credentials, number, received, accepted, found⟩ :=
        Guard.shown_only_if_accepted run (requestId := requestId) (by rw [answers]; simp) isShown
      exact ⟨number, fun _ => ⟨request, credentials, received, accepted, found⟩⟩
    · exact ⟨0, fun h => absurd h shown⟩
  obtain ⟨connectionOf, accepted⟩ := Classical.axiomOfChoice accepted
  refine ⟨connectionOf, fun requestId shown => ?_, fun requestId requestId' shown shown' same => ?_⟩
  · obtain ⟨request, credentials, received, answer, arrived, areCredentials, askable, -, called,
      isAnswer, status⟩ := accepted requestId shown
    obtain ⟨exchange, here, carries⟩ := forall₂_nth carried called
    obtain ⟨address, rfl, question, isRequest, same⟩ := carries.http askable
    refine ⟨request, credentials, exchange, mem_wire_req.2 arrived, areCredentials, here,
      address, ⟨question, isRequest, ?_⟩, ⟨answer, isAnswer, status⟩⟩
    rw [same, Guard.question_asSent]
  · obtain ⟨_, _, _, _, -, -, -, started, -⟩ := accepted requestId shown
    obtain ⟨_, _, _, _, -, -, -, started', -⟩ := accepted requestId' shown'
    rw [← same] at started'
    exact App.Run.started_once run started started'

/-- If a response with the status 200 has left, its request had one `authorization`, and the server at
`checker` has accepted it. -/
theorem shown_only_if_accepted
    (execution : ServiceExecution program (AsksAt checker) store history dialed system)
    {requestId : ReqId} {response : Response}
    (sent : .resp requestId response ∈ httpOf Limits.default history)
    (isShown : response.status = 200) :
    ∃ (request : Wandler.Request) (credentials : Bytes),
      .req requestId request ∈ httpOf Limits.default history ∧
      request.header (ascii "authorization") = [credentials] ∧
      ∃ exchange ∈ exchanges dialed, Accepts checker credentials exchange :=
  let ⟨_, accepted, _⟩ := accepted_each_time execution
  let ⟨request, credentials, exchange, arrived, areCredentials, here, accepts⟩ :=
    accepted requestId ⟨response, sent, isShown⟩
  ⟨request, credentials, arrived, areCredentials, exchange, List.mem_of_getElem? here, accepts⟩

/-- On every connection that a node opened, it has sent the question about the credentials of a request
that had arrived, at that node or at another, or the start of that, and only to `checker`. -/
theorem sends_only_credentials
    (execution : ServiceExecution program (AsksAt checker) store history dialed system)
    {exchange : Exchange} (opened : exchange ∈ exchanges dialed) :
    exchange.address = checker ∧
    ∃ (requestId : ReqId) (request : Wandler.Request) (credentials : Bytes),
      .req requestId request ∈ httpOf Limits.default history ∧
      request.header (ascii "authorization") = [credentials] ∧
      exchange.sent <+: (Guard.questionAsSent checker credentials).bytes := by
  obtain ⟨⟨-, trace, state, pending, run, onWire, carried⟩, -⟩ := program_adequate execution
  rw [← onWire]
  obtain ⟨called, made, carries⟩ := forall₂_left carried opened
  obtain ⟨requestId, request, credentials, arrived, areCredentials, asked⟩ :=
    Guard.asks_only_credentials run made
  have address := carries.address
  have message := carries.message
  rw [asked] at address message
  refine ⟨address, requestId, request, credentials, mem_wire_req.2 arrived, areCredentials, ?_⟩
  rw [← Guard.question_asSent]
  exact message

end executions

end github_com.iasakura.wandler.cmd.guard

end Perennial
