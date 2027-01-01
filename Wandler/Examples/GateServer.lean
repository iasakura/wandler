/-
The program `cmd/gate/main.go`, which asks another server whom it may show its document.

`wp_ask` is a whole call of another server, from `Dial` to `CloseDialed`. Its specification is one
step of a procedure, `Procedure.ask`.

The last section has theorems about the executions of the program, which the operational semantics
of Go defines (`DialExecution`, Wandler/Dial/Adequacy.lean). They do not mention Iris. `history` is
the record of the clients' connections, and `dialed` that of the connections that the program opened:

* `program_correct`: the HTTP history is well-formed and in the order of HTTP/1.1, and there is one
  run of the model `gateApp` that has this history and made the calls which the network carried.
* `program_safe`: no thread panics or gets stuck.
* `shown_only_if_approved`: a response with the status 200 was sent only after the other server had
  said yes to the token of its request. `approved_each_time`: it said so on a connection that no
  other such response has, so the server does not use an old answer.
* `sends_only_tokens`: the program sends nothing to other servers but tokens of requests that
  arrived, and sends them to `localhost:8081` only.
-/
module

public import Wandler.Dial.CallsAdequacy
public import Wandler.Examples.Gate
public import Wandler.Proof.Dial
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

/-- What the program implements. -/
abbrev planApp : Wandler.App :=
  Gate.gateApp (ascii "localhost:8081") (ascii "The plan is secret.\n")

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt dialExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.cmd.gate.Assumptions]

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.github_com.iasakura.wandler.cmd.gate :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.github_com.iasakura.wandler.cmd.gate :=
  build_get_is_pkg_init_wf

/-! ## A call -/

section call
variable {State Action Result : Type} [Pos.Countable State] [Pos.Countable Result]
variable {initial : State} {step : State → Action → Result → State → Prop}
  {procedure : Wandler.Request → Procedure (CallAction Action) (CallResult Result)}
variable (names : CallNames)

theorem wp_readLine (c : w64) (call : Call) (number : Nat) (sent : Bytes) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.gate ∗
        callsInv State names ∗ onCall names c call number sent [] }}
      (App (Val (@! readLine)) (Val #c))
    {{ (line : GoString) (ok : Bool), RET (PairV #line #ok);
        ∃ received : Bytes, ⌜ok = true → line = received⌝ ∗
          onCall names c call number sent received }} := by
  wp_start as ⟨#Hcalls, Hcall⟩
  wp_auto
  ihave HI : (∃ line : GoString, "line" ∷ line_ptr ↦ line ∗
      "Hcall" ∷ onCall names c call number sent line : IProp GF) $$ [line Hcall]
  · iexists []
    iframe
  wp_for HI
  wp_apply wp_string_len as %Hl
  by_cases short : line.length < 100
  · rw [decide_true_of (P := uint.Z (W64 (line.length : Int)) < uint.Z (W64 100)) (by word),
      loop_true]
    wp_auto
    wp_apply tcp.wp_ReadDialed names c (W64 100) call number sent line $$ [$Hcalls $Hcall]
      as %data %ok Hread
    cases ok with
    | false =>
      wp_auto
      wp_for_post
      iapply HΦ $$ %(go!"") %false
      iexists line
      simp only [Bool.false_eq_true, ↓reduceIte]
      iframe Hread
      ipureintro; exact fun h => nomatch h
    | true =>
    simp only [↓reduceIte]
    icases Hread with ⟨%got, Hcall⟩
    wp_auto
    wp_apply wp_string_len as %Hdata
    obtain ⟨before, last, rfl⟩ : ∃ before last, data = before ++ [last] :=
      ⟨data.dropLast, data.getLast got.1, (List.dropLast_concat_getLast got.1).symm⟩
    have Hlength : before.length + 1 ≤ 100 := by simpa using got.2
    rw [byte_at_word (k := before.length) (b := last)
      (by simp only [List.length_append, List.length_cons, List.length_nil]; word) (by simp)]
    wp_auto
    wp_if_destruct
    · wp_for_post
      iapply HΦ $$ %(line ++ (before ++ [W8 10])) %true
      iexists line ++ (before ++ [W8 10])
      iframe Hcall
      ipureintro; exact fun _ => rfl
    · wp_for_post
      iframe
      iexists line ++ (before ++ [last])
      iframe
  · rw [decide_false_of (P := uint.Z (W64 (line.length : Int)) < uint.Z (W64 100)) (by word),
      loop_false]
    wp_auto
    iapply HΦ $$ %(go!"") %false
    iexists line
    iframe Hcall
    ipureintro; exact fun h => nomatch h

/-- A whole call: what is left to do after it is what the model does with the answer. -/
theorem wp_ask (requestId : ReqId) (address message : GoString)
    (next : Option Bytes → Procedure (CallAction Action) (CallResult Result)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.gate ∗
        callsInv State names ∗ (App.withCalls initial step procedure).isApp names.app ∗
        (App.withCalls initial step procedure).remaining names.app requestId
          (.ask ⟨address, message⟩ next) }}
      (App (App (Val (@! ask)) (Val #address)) (Val #message))
    {{ (answer : GoString) (ok : Bool), RET (PairV #answer #ok);
        (App.withCalls initial step procedure).remaining names.app requestId
          (next (if ok then some answer else none)) }} := by
  wp_start as ⟨#Hcalls, #Happ, Hleft⟩
  wp_auto
  wp_apply tcp.wp_Dial names requestId ⟨address, message⟩ next $$ [$Hcalls $Happ $Hleft]
    as %c %ok Hleft
  cases ok with
  | false =>
    wp_auto
    iapply HΦ $$ %(go!"") %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    iexact Hleft
  | true =>
  simp only [↓reduceIte]
  icases Hleft with ⟨%number, Hcall, Hleft⟩
  wp_auto
  wp_apply tcp.wp_WriteDialed names c message ⟨address, message⟩ number [] [] (by simp)
    $$ [$Hcalls $Hcall] as %ok ⟨%sent, %whole, Hcall⟩
  cases ok with
  | false =>
    wp_auto
    imod App.failCall names requestId c _ number _ _ next $$ Hcalls Happ Hcall Hleft with Hleft
    wp_apply tcp.wp_CloseDialed names c $$ [$Hcalls]
    iapply HΦ $$ %(go!"") %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    iexact Hleft
  | true =>
  rw [show sent = message from whole rfl]
  wp_auto
  wp_apply wp_readLine names c ⟨address, message⟩ number _ $$ [$Hcalls $Hcall]
    as %line %ok ⟨%received, %same, Hcall⟩
  cases ok with
  | false =>
    imod App.failCall names requestId c _ number _ _ next $$ Hcalls Happ Hcall Hleft with Hleft
    wp_apply tcp.wp_CloseDialed names c $$ [$Hcalls]
    iapply HΦ $$ %line %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    iexact Hleft
  | true =>
    obtain rfl := same rfl
    imod App.answerCall names requestId c ⟨address, message⟩ number _ next
      $$ Hcalls Happ Hcall Hleft with Hleft
    wp_apply tcp.wp_CloseDialed names c $$ [$Hcalls]
    iapply HΦ $$ %line %true
    simp only [↓reduceIte]
    iexact Hleft

end call

/-! ## The handler -/

variable (names : CallNames)

def isGate (g : Loc) : IProp GF :=
  iprop("#Hchecker" ∷ g.[gate, go!"checker"] ↦□ (ascii "localhost:8081" : GoString) ∗
    "#Hcontent" ∷ g.[gate, go!"content"] ↦□ (ascii "The plan is secret.\n" : GoString) ∗
    "#Hcalls" ∷ callsInv Unit names ∗
    "#Happ" ∷ planApp.isApp names.app)

instance isGate_persistent (g : Loc) : Persistent (isGate (GF := GF) names g) := by
  unfold isGate named; infer_instance

theorem wp_ServeHTTP (g w r : Loc) (requestId : ReqId) (request : Wandler.Request) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.gate ∗
        isGate names g ∗ ownWriter w .initial ∗ ownRequest r request ∗
        planApp.remaining names.app requestId (planApp.procedure request) }}
      (App (App (Val (g @!! go.GoType.PointerType gate.ty @!! go!"ServeHTTP")) (Val #w))
        (Val #r))
    {{ (response : Response), RET #(); ownWriter w response ∗ ⌜response.Valid⌝ ∗
        planApp.remaining names.app requestId (.respond response) }} := by
  wp_start as ⟨#Hgate, Hw, Hr, Hleft⟩
  unfold isGate
  iNamed Hgate
  wp_auto
  wp_apply wandler.wp_Request_Header r request (go!"token") $$ [$Hr] as ⟨Hr, %Hn⟩
  by_cases one : ∃ token, request.header (ascii "token") = [token]
  · obtain ⟨token, isToken⟩ := one
    rw [show planApp.procedure request = .ask ⟨ascii "localhost:8081", token ++ go!"\n"⟩
        fun answer => .respond (Gate.responseTo (ascii "The plan is secret.\n") answer) by
      show Gate.procedure _ _ request = _
      unfold Gate.procedure; rw [isToken]; rfl,
      show request.header (go!"token") = [token] from isToken, show [token].headD [] = token from rfl]
    rw [decide_true_of (by simp)]
    wp_auto
    wp_apply wp_ask (initial := ()) (step := fun _ _ _ _ => False)
      (procedure := Gate.procedure (ascii "localhost:8081") (ascii "The plan is secret.\n")) names
      requestId (ascii "localhost:8081") (token ++ go!"\n") (fun answer =>
        .respond (Gate.responseTo (ascii "The plan is secret.\n") answer))
      $$ [$Hpkg $Hcalls $Happ $Hleft] as %answer %ok Hleft
    cases ok with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      wp_auto
      wp_apply wandler.wp_ResponseWriter_WriteHeader w _ 502 (by omega) $$ [$Hw] as Hw
      wp_apply wandler.wp_ResponseWriter_Write $$ [$Hw] as Hw
      iapply HΦ $$ %Gate.badGateway
      iframe
      ipureintro; decide
    | true =>
    simp only [↓reduceIte]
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
  · rw [show planApp.procedure request = .respond Gate.unauthorized by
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
      isGate names g -∗
      isHandler (Contract.ofApp planApp names.app).pre (Contract.ofApp planApp names.app).post
        (interface.mk (go.PointerType gate.ty) #g) := by
  iintro #Hpkg #Hgate
  unfold isHandler
  rw [show (Contract.ofApp planApp names.app : Contract GF).pre = fun requestId request =>
      planApp.remaining names.app requestId (planApp.procedure request) from rfl,
    show (Contract.ofApp planApp names.app : Contract GF).post = fun requestId _ response =>
      planApp.remaining names.app requestId (.respond response) from rfl]
  iintro !> %w %r %requestId %request %Φ !> ⟨Hr, Hw, Hleft⟩ HΦ
  wp_apply wp_ServeHTTP names g w r requestId request $$ [$Hpkg $Hgate $Hw $Hr $Hleft]
    as %response Hanswer
  iapply HΦ $$ Hanswer

/-! ## The program -/

omit [HasExt tcpExt] [HasExt dialExt] in
theorem wp_fail (message : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! fail)) (Val #message)) {{ RET #(); True }} := by
  wp_start
  iapply HΦ; itrivial

theorem wp_main :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.gate ∗
        httpInv Limits.default (Contract.ofApp planApp names.app).toOrdered.onWire ∗
        planApp.isApp names.app ∗ callsInv Unit names }}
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
  ihave #Hgate : isGate names g $$ []
  · unfold isGate
    rw [show ascii "localhost:8081" = go!"localhost:8081" from rfl,
      show ascii "The plan is secret.\n" = go!"The plan is secret.\n" from rfl]
    iframe #
  wp_apply wandler.wp_Serve (Contract.ofApp planApp names.app).toOrdered l
    (interface.mk (go.PointerType gate.ty) #g) _ $$ []
  · rw [limitsOf_zero]
    iframe #
    rw [Contract.toOrdered_pre, Contract.toOrdered_post]
    iapply isGate_isHandler names g $$ [] Hgate
    iPkgInit
  iapply HΦ; itrivial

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
  wp_apply wandler.tcp.wp_initialize' _ Hinit.2.2.1 $$ Hown as ⟨Hown, #Htcp⟩
  wp_apply wandler.wp_initialize' _ Hinit.2.1 $$ Hown as ⟨Hown, #Hwandler⟩
  iframe Hown
  is_pkg_init_finish

/-- What each package has after its initialization. -/
def table (package : GoString) : IProp GF :=
  if package = pkg_id.github_com.iasakura.wandler.cmd.gate then
    isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.gate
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
    GetIsPkgInitProp pkg_id.github_com.iasakura.wandler.cmd.gate (table (GF := GF)) := by
  have h1 : table (GF := GF) pkg_id.github_com.iasakura.wandler.cmd.gate = isPkgInit _ := rfl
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
    ⊢@{IProp GF} httpInv Limits.default (Contract.ofApp planApp names.app).toOrdered.onWire -∗
      planApp.isApp names.app -∗ callsInv Unit names -∗ ownGoState ∅ -∗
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
      planApp.ProducesWithCalls WithCalls.calls (httpOf Limits.default history)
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
      planApp.ProducesWithCalls WithCalls.calls (httpOf Limits.default history)
        (exchanges dialed) :=
  ⟨(program_adequate execution).1.1, inOrder_httpOf Limits.default history,
    (program_adequate execution).1.2⟩

theorem program_safe (execution : DialExecution program history dialed threads machine) :
    ∀ thread ∈ threads, RealNotStuck thread machine ∧ ¬ UnrecoveredPanic thread :=
  (program_adequate execution).2

/-- A response with the status 200 to the request `requestId` has left. -/
def Shown (history : List Event) (requestId : ReqId) : Prop :=
  ∃ response : Response, .resp requestId response ∈ history ∧ response.status = 200

/-- Each request that got the document has a connection to `localhost:8081` of its own, the one with
the number `connectionOf requestId`. There the program sent the token of this request and a newline,
and received "yes" and a newline, and nothing else. So no approval is used twice: the server asks
again for each request, also when the token is the same. -/
theorem approved_each_time (execution : DialExecution program history dialed threads machine) :
    ∃ connectionOf : ReqId → Nat,
      (∀ requestId : ReqId, Shown (httpOf Limits.default history) requestId →
        ∃ (request : Wandler.Request) (token : Bytes),
          .req requestId request ∈ httpOf Limits.default history ∧
          request.header (ascii "token") = [token] ∧
          (exchanges dialed)[connectionOf requestId]? =
            some ⟨ascii "localhost:8081", token ++ ascii "\n", ascii "yes\n"⟩) ∧
      ∀ requestId requestId' : ReqId, Shown (httpOf Limits.default history) requestId →
        Shown (httpOf Limits.default history) requestId' →
        connectionOf requestId = connectionOf requestId' → requestId = requestId' := by
  obtain ⟨⟨-, trace, state, pending, run, onWire, carried⟩, -⟩ := program_adequate execution
  rw [← onWire]
  have approved : ∀ requestId : ReqId, ∃ number : Nat,
      Shown (wire (httpEvents trace)) requestId →
      ∃ (request : Wandler.Request) (token : Bytes),
        .req requestId request ∈ httpEvents trace ∧ request.header (ascii "token") = [token] ∧
        Performed trace requestId (.start (Gate.question (ascii "localhost:8081") token))
          (.started number) ∧
        state.calls[number]? =
          some ⟨Gate.question (ascii "localhost:8081") token, .answered Gate.yes⟩ := by
    intro requestId
    by_cases shown : Shown (wire (httpEvents trace)) requestId
    · obtain ⟨response, sent, isShown⟩ := shown
      obtain ⟨before, after, split⟩ := List.append_of_mem sent
      obtain ⟨before', answer, after', answers, -, rfl, -⟩ := wire_split split
      rw [Response.onWire_status] at isShown
      obtain ⟨request, token, number, found⟩ :=
        Gate.shown_only_if_approved run (requestId := requestId) (by rw [answers]; simp) isShown
      exact ⟨number, fun _ => ⟨request, token, found⟩⟩
    · exact ⟨0, fun h => absurd h shown⟩
  obtain ⟨connectionOf, approved⟩ := Classical.axiomOfChoice approved
  refine ⟨connectionOf, fun requestId shown => ?_, fun requestId requestId' shown shown' same => ?_⟩
  · obtain ⟨request, token, arrived, isToken, -, called⟩ := approved requestId shown
    refine ⟨request, token, mem_wire_req.2 arrived, isToken, ?_⟩
    obtain ⟨⟨address, sent, received⟩, here, carries⟩ := forall₂_nth carried called
    obtain ⟨rfl, -, answered⟩ := carries
    obtain ⟨rfl, rfl⟩ := answered _ rfl
    exact here
  · obtain ⟨_, _, -, -, started, -⟩ := approved requestId shown
    obtain ⟨_, _, -, -, started', -⟩ := approved requestId' shown'
    rw [← same] at started'
    exact App.Run.started_once run started started'

/-- If a response with the status 200 has left, its request had one token, and the server at
`localhost:8081` has answered "yes" to it. -/
theorem shown_only_if_approved (execution : DialExecution program history dialed threads machine)
    {requestId : ReqId} {response : Response}
    (sent : .resp requestId response ∈ httpOf Limits.default history)
    (isShown : response.status = 200) :
    ∃ (request : Wandler.Request) (token : Bytes),
      .req requestId request ∈ httpOf Limits.default history ∧
      request.header (ascii "token") = [token] ∧
      { address := ascii "localhost:8081", sent := token ++ ascii "\n",
        received := ascii "yes\n" } ∈ exchanges dialed :=
  let ⟨_, approved, _⟩ := approved_each_time execution
  let ⟨request, token, arrived, isToken, here⟩ := approved requestId ⟨response, sent, isShown⟩
  ⟨request, token, arrived, isToken, List.mem_of_getElem? here⟩

/-- On every connection that the program opened, it has sent a token of a request that had arrived,
and a newline, or the start of that, and only to `localhost:8081`. -/
theorem sends_only_tokens (execution : DialExecution program history dialed threads machine)
    {exchange : Exchange} (opened : exchange ∈ exchanges dialed) :
    exchange.address = ascii "localhost:8081" ∧
    ∃ (requestId : ReqId) (request : Wandler.Request) (token : Bytes),
      .req requestId request ∈ httpOf Limits.default history ∧
      request.header (ascii "token") = [token] ∧ exchange.sent <+: token ++ ascii "\n" := by
  obtain ⟨⟨-, trace, state, pending, run, onWire, carried⟩, -⟩ := program_adequate execution
  rw [← onWire]
  obtain ⟨called, made, carries⟩ := forall₂_left carried opened
  obtain ⟨requestId, request, token, arrived, isToken, asked⟩ := Gate.asks_only_tokens run made
  have address := carries.address
  have message := carries.message
  rw [asked] at address message
  exact ⟨address, requestId, request, token, mem_wire_req.2 arrived, isToken, message⟩

end executions

end github_com.iasakura.wandler.cmd.gate

end Perennial
