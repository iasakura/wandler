/-
The program `cmd/guard/main.go`, which asks another HTTP server whom it may show its document.

It is `cmd/gate` (`Wandler/Examples/GateServer.lean`) with the function `Ask` of Wandler in the place of
a protocol of its own. The proof of its handler has one step for the call, by `wandler.wp_Ask`.

The last section has theorems about the executions of the program, which the operational semantics
of Go defines (`DialExecution`, Wandler/Dial/Adequacy.lean). They do not mention Iris. `history` is
the record of the clients' connections, and `dialed` that of the connections that the program opened:

* `program_correct`: the HTTP history is well-formed and in the order of HTTP/1.1, and there is one
  run of the model `guardApp` that has this history and made the calls which the network carried.
* `program_safe`: no thread panics or gets stuck.
* `shown_only_if_accepted`: a response with the status 200 was sent only after the other server had
  answered 200 to the credentials of its request: the bytes that the program sent to that server are a
  request of RFC 9112 about them, and the bytes that came back are a response of RFC 9112 with this
  status (`Accepts`). `accepted_each_time`: it said so on a connection that no other such response has,
  so the server does not use an old answer.
* `sends_only_credentials`: the program sends nothing to other servers but questions about credentials
  of requests that arrived, and sends them to `localhost:8081` only.
-/
module

public import Wandler.Dial.CallsAdequacy
public import Wandler.Examples.Guard
public import Wandler.Proof.HttpClient
public import Wandler.Proof.Init
public import Wandler.Proof.Serve
public import Wandler.Proof.Writer
public import Wandler.GeneratedProof.github_com.iasakura.wandler.cmd.guard

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.iasakura.wandler.cmd.guard

/-- What the program implements. -/
abbrev secretApp : Wandler.App :=
  Guard.guardApp (ascii "localhost:8081") (ascii "The plan is secret.\n")

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt dialExt]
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

variable (names : CallNames)

def isGuard (g : Loc) : IProp GF :=
  iprop("#Hchecker" ∷ g.[guard, go!"checker"] ↦□ (ascii "localhost:8081" : GoString) ∗
    "#Hcontent" ∷ g.[guard, go!"content"] ↦□ (ascii "The plan is secret.\n" : GoString) ∗
    "#Hcalls" ∷ callsInv Unit names ∗
    "#Happ" ∷ secretApp.isApp names.app)

instance isGuard_persistent (g : Loc) : Persistent (isGuard (GF := GF) names g) := by
  unfold isGuard named; infer_instance

theorem wp_ServeHTTP (g w r : Loc) (requestId : ReqId) (request : Wandler.Request) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.guard ∗
        isGuard names g ∗ ownWriter w .initial ∗ ownRequest r request ∗
        secretApp.remaining names.app requestId (secretApp.procedure request) }}
      (App (App (Val (g @!! go.GoType.PointerType guard.ty @!! go!"ServeHTTP")) (Val #w))
        (Val #r))
    {{ (response : Response), RET #(); ownWriter w response ∗ ⌜response.Valid⌝ ∗
        secretApp.remaining names.app requestId (.respond response) }} := by
  wp_start as ⟨#Hguard, Hw, Hr, Hleft⟩
  unfold isGuard
  iNamed Hguard
  wp_auto
  wp_apply wandler.wp_Request_Header r request (go!"authorization") $$ [$Hr] as ⟨Hr, %Hn⟩
  by_cases one : ∃ credentials, request.header (ascii "authorization") = [credentials]
  · obtain ⟨credentials, areCredentials⟩ := one
    rw [show secretApp.procedure request = .askHttp (ascii "localhost:8081")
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
      (procedure := Guard.procedure (ascii "localhost:8081") (ascii "The plan is secret.\n")) names
      requestId (ascii "localhost:8081") q (Guard.question credentials) go!"" _ _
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
  · rw [show secretApp.procedure request = .respond Guard.unauthorized by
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
      isGuard names g -∗
      isHandler (Contract.ofApp secretApp names.app).pre (Contract.ofApp secretApp names.app).post
        (interface.mk (go.PointerType guard.ty) #g) := by
  iintro #Hpkg #Hguard
  unfold isHandler
  rw [show (Contract.ofApp secretApp names.app : Contract GF).pre = fun requestId request =>
      secretApp.remaining names.app requestId (secretApp.procedure request) from rfl,
    show (Contract.ofApp secretApp names.app : Contract GF).post = fun requestId _ response =>
      secretApp.remaining names.app requestId (.respond response) from rfl]
  iintro !> %w %r %requestId %request %Φ !> ⟨Hr, Hw, Hleft⟩ HΦ
  wp_apply wp_ServeHTTP names g w r requestId request $$ [$Hpkg $Hguard $Hw $Hr $Hleft]
    as %response Hanswer
  iapply HΦ $$ Hanswer

/-! ## The program -/

omit [HasExt tcpExt] [HasExt dialExt] in
theorem wp_fail (message : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! fail)) (Val #message)) {{ RET #(); True }} := by
  wp_start
  iapply HΦ; itrivial

theorem wp_main :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.guard ∗
        httpInv Limits.default (Contract.ofApp secretApp names.app).toOrdered.onWire ∗
        secretApp.isApp names.app ∗ callsInv Unit names }}
      (App (Val (@! main)) (Val #()))
    {{ RET #(); True }} := by
  wp_start as ⟨#Hhttp, #Happ, #Hcalls⟩
  wp_apply wandler.wp_Listen as %l %ok _
  cases ok
  · wp_auto
    wp_apply wp_fail
    iapply HΦ; itrivial
  wp_auto
  irename «$r0» => Hfields
  generalize «$r0_ptr» = g at *
  iStructNamed Hfields
  ipersist checker
  ipersist content
  ihave #Hguard : isGuard names g $$ []
  · unfold isGuard
    rw [show ascii "localhost:8081" = go!"localhost:8081" from rfl,
      show ascii "The plan is secret.\n" = go!"The plan is secret.\n" from rfl]
    iframe #
  wp_apply wandler.wp_Serve (Contract.ofApp secretApp names.app).toOrdered l
    (interface.mk (go.PointerType guard.ty) #g) _ $$ []
  · rw [limitsOf_zero]
    iframe #
    rw [Contract.toOrdered_pre, Contract.toOrdered_post]
    iapply isGuard_isHandler names g $$ [] Hguard
    iPkgInit
  iapply HΦ; itrivial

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
  wp_apply wandler.tcp.wp_initialize' _ Hinit.2.2.1 $$ Hown as ⟨Hown, #Htcp⟩
  wp_apply wandler.wp_initialize' _ Hinit.2.1 $$ Hown as ⟨Hown, #Hwandler⟩
  iframe Hown
  is_pkg_init_finish

/-- What each package has after its initialization. -/
def table (package : GoString) : IProp GF :=
  if package = pkg_id.github_com.iasakura.wandler.cmd.guard then
    isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.guard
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

omit [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt dialExt] go_gctx hG sem package_sem in
theorem table_ok :
    GetIsPkgInitProp pkg_id.github_com.iasakura.wandler.cmd.guard (table (GF := GF)) := by
  have h1 : table (GF := GF) pkg_id.github_com.iasakura.wandler.cmd.guard = isPkgInit _ := rfl
  have h2 : table (GF := GF) pkg_id.github_com.iasakura.wandler = isPkgInit _ := rfl
  have h3 : table (GF := GF) pkg_id.github_com.iasakura.wandler.tcp = isPkgInit _ := rfl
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

theorem wp_program :
    ⊢@{IProp GF} httpInv Limits.default (Contract.ofApp secretApp names.app).toOrdered.onWire -∗
      secretApp.isApp names.app -∗ callsInv Unit names -∗ ownGoState ∅ -∗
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
  wp_apply wp_main names $$ []
  · iframe #
  ipureintro; rfl

end proof

/-! ## Every execution of the program -/

section executions
attribute [local instance] dialExts dialExtsSemantics dialExtsInterp dialExts_hasTcp dialExts_hasDial

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics] [Assumptions]
  {history : List NetEvent} {dialed : List DialEvent} {threads : List Expr} {machine : CfgState}

theorem program_adequate (execution : DialExecution program history dialed threads machine) :
    (Wf (httpOf Limits.default history) ∧
      secretApp.ProducesWithCalls WithCalls.calls (httpOf Limits.default history)
        (exchanges dialed)) ∧
      ∀ thread ∈ threads, RealNotStuck thread machine ∧ ¬ UnrecoveredPanic thread := by
  refine App.adequacy_calls () _ _ Limits.default program (fun {hG} names sameContext => ?_)
    execution
  obtain ⟨G, ⟨Lexts, Llctx, Lheap, Lgs, Lthr, Lcr⟩⟩ := hG
  cases sameContext
  letI hG : HeapGS .hasLC serverGF := ⟨G, ⟨Lexts, Llctx, Lheap, Lgs, Lthr, Lcr⟩⟩
  iintro Hhttp Happ Hcalls - Hgs
  iapply wp_program names $$ Hhttp Happ Hcalls Hgs

/-- What clients see is what the framework promises to every application (`Wf`), the order of
HTTP/1.1 (`InOrder`) and what the model allows, in a run whose calls are the connections that the
program opened (`App.ProducesWithCalls`). -/
theorem program_correct (execution : DialExecution program history dialed threads machine) :
    Wf (httpOf Limits.default history) ∧ InOrder (httpOf Limits.default history) ∧
      secretApp.ProducesWithCalls WithCalls.calls (httpOf Limits.default history)
        (exchanges dialed) :=
  ⟨(program_adequate execution).1.1, inOrder_httpOf Limits.default history,
    (program_adequate execution).1.2⟩

theorem program_safe (execution : DialExecution program history dialed threads machine) :
    ∀ thread ∈ threads, RealNotStuck thread machine ∧ ¬ UnrecoveredPanic thread :=
  (program_adequate execution).2

/-- A response with the status 200 to the request `requestId` has left. -/
def Shown (history : List Event) (requestId : ReqId) : Prop :=
  ∃ response : Response, .resp requestId response ∈ history ∧ response.status = 200

/-- On the connection `exchange`, the server at `localhost:8081` was asked about `credentials`, and
answered with the status 200. What was sent and what came back are as RFC 9112 has it: `IsRequest` says
which bytes are a request, and `IsAnswer` which are the response to a `GET`. -/
structure Accepts (credentials : Bytes) (exchange : Exchange) : Prop where
  address : exchange.address = ascii "localhost:8081"
  asked : ∃ question : Rfc9112.Request, Rfc9112.IsRequest exchange.sent question ∧
    question.toRequest = Guard.questionAsSent (ascii "localhost:8081") credentials
  accepted : ∃ answer : Rfc9112.Response, IsAnswer (ascii "GET") exchange.received answer ∧
    answer.toResponse.status = 200

/-- Each request that got the document has a connection to `localhost:8081` of its own, the one with
the number `connectionOf requestId`, on which the server there accepted the credentials of this request.
So no answer is used twice: the server asks again for each request, also when the credentials are the
same. -/
theorem accepted_each_time (execution : DialExecution program history dialed threads machine) :
    ∃ connectionOf : ReqId → Nat,
      (∀ requestId : ReqId, Shown (httpOf Limits.default history) requestId →
        ∃ (request : Wandler.Request) (credentials : Bytes) (exchange : Exchange),
          .req requestId request ∈ httpOf Limits.default history ∧
          request.header (ascii "authorization") = [credentials] ∧
          (exchanges dialed)[connectionOf requestId]? = some exchange ∧
          Accepts credentials exchange) ∧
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
        (Guard.question credentials).Askable (ascii "localhost:8081") ∧
        Performed trace requestId
          (.start (httpCall (ascii "localhost:8081") (Guard.question credentials))) (.started number) ∧
        state.calls[number]? =
          some ⟨httpCall (ascii "localhost:8081") (Guard.question credentials), .answered received⟩ ∧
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
`localhost:8081` has accepted it. -/
theorem shown_only_if_accepted (execution : DialExecution program history dialed threads machine)
    {requestId : ReqId} {response : Response}
    (sent : .resp requestId response ∈ httpOf Limits.default history)
    (isShown : response.status = 200) :
    ∃ (request : Wandler.Request) (credentials : Bytes),
      .req requestId request ∈ httpOf Limits.default history ∧
      request.header (ascii "authorization") = [credentials] ∧
      ∃ exchange ∈ exchanges dialed, Accepts credentials exchange :=
  let ⟨_, accepted, _⟩ := accepted_each_time execution
  let ⟨request, credentials, exchange, arrived, areCredentials, here, accepts⟩ :=
    accepted requestId ⟨response, sent, isShown⟩
  ⟨request, credentials, arrived, areCredentials, exchange, List.mem_of_getElem? here, accepts⟩

/-- On every connection that the program opened, it has sent the question about the credentials of a
request that had arrived, or the start of that, and only to `localhost:8081`. -/
theorem sends_only_credentials (execution : DialExecution program history dialed threads machine)
    {exchange : Exchange} (opened : exchange ∈ exchanges dialed) :
    exchange.address = ascii "localhost:8081" ∧
    ∃ (requestId : ReqId) (request : Wandler.Request) (credentials : Bytes),
      .req requestId request ∈ httpOf Limits.default history ∧
      request.header (ascii "authorization") = [credentials] ∧
      exchange.sent <+: (Guard.questionAsSent (ascii "localhost:8081") credentials).bytes := by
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
