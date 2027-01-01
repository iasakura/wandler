/-
The program `cmd/expiry/main.go`, whose state changes without a request: the server makes the
document expire by itself. The proof of the method that does this, `wp_expire`, uses
`App.commitEnvironment`.

The last section has theorems about the executions of the program, which the operational semantics
of Go defines (`Execution`, Wandler/App/Adequacy.lean). They do not mention Iris:

* `program_correct`: the HTTP history is well-formed and in the order of HTTP/1.1, and it is one that
  the model `documentApp` produces.
* `program_safe`: no thread panics or gets stuck.
* `gone_for_good`: after a response that says that the document is gone, every request that arrives
  is told the same.
-/
module

public import Perennial.Proof.sync.Link
public import Wandler.App.Adequacy
public import Wandler.Examples.Expiry
public import Wandler.Proof.Init
public import Wandler.Proof.Serve
public import Wandler.Proof.Writer
public import Wandler.GeneratedProof.github_com.iasakura.wandler.cmd.expiry

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Wandler.Expiry

open Perennial

instance status_countable : Pos.Countable Status :=
  .ofInjective (fun
    | .shown => Pos.Countable.encode false
    | .expired => Pos.Countable.encode true) fun s t h => by
    cases s <;> cases t <;> have h := Pos.encode_inj h <;> simp_all

instance (content : Bytes) : Pos.Countable (expiryApp content).State := status_countable
instance (content : Bytes) : Pos.Countable (expiryApp content).Result := status_countable

end Wandler.Expiry

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.iasakura.wandler.cmd.expiry

/-- What the program implements. -/
abbrev documentApp : Wandler.App := Expiry.expiryApp (ascii "The plan is secret.\n")

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.cmd.expiry.Assumptions]

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.github_com.iasakura.wandler.cmd.expiry :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.github_com.iasakura.wandler.cmd.expiry :=
  build_get_is_pkg_init_wf

/-! ## The document -/

variable (names : AppNames)

def isExpired : Expiry.Status → Bool
  | .shown => false
  | .expired => true

/-- What `mu` protects: the field `expired`, and the state of the model, which it represents. -/
def documentInv (d : Loc) : IProp GF :=
  iprop(∃ status : Expiry.Status,
    "Hexpired" ∷ d.[document, go!"expired"] ↦ isExpired status ∗
    "Hstate" ∷ documentApp.modelState names status)

def isDocument (d : Loc) : IProp GF :=
  iprop(∃ (mu : Loc) (γ : internal.sync.LockNames),
    "#Hcontent" ∷ d.[document, go!"content"] ↦□
      (ascii "The plan is secret.\n" : GoString) ∗
    "#HmuField" ∷ d.[document, go!"mu"] ↦□ mu ∗
    "#Hmu" ∷ sync.isMutex γ mu (documentInv names d) ∗
    "#Happ" ∷ documentApp.isApp names)

instance isDocument_persistent (d : Loc) : Persistent (isDocument (GF := GF) names d) := by
  unfold isDocument named; infer_instance

/-- No request asks for this change, so it takes nothing off the procedure of one. -/
theorem wp_expire (d : Loc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.expiry ∗
        isDocument names d }}
      (App (Val (d @!! go.GoType.PointerType document.ty @!! go!"expire")) (Val #()))
    {{ RET #(); True }} := by
  wp_start as #Hdocument
  unfold isDocument
  iNamed Hdocument
  wp_auto
  wp_apply sync.Mutex.wp_Lock $$ [$Hmu] as ⟨Hlocked, Hinv⟩
  unfold documentInv
  iNamed Hinv
  wp_auto
  ihave Hstate : iprop(|={⊤}=> documentApp.modelState (GF := GF) names .expired) $$ [Hstate]
  · cases status with
    | shown =>
      iapply documentApp.commitEnvironment names (fun _ _ => CoPset.mem_full) .shown .expired
        ⟨rfl, rfl⟩ $$ Happ Hstate
    | expired => imodintro; iexact Hstate
  imod Hstate
  wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlocked Hexpired Hstate]
  · inext
    iexists .expired
    iframe
  iapply HΦ; itrivial

theorem wp_ServeHTTP (d w r : Loc) (requestId : ReqId) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.expiry ∗
        isDocument names d ∗ ownWriter w .initial ∗
        documentApp.remaining names requestId (.perform .look fun status =>
          .respond (Expiry.responseOf (ascii "The plan is secret.\n") status)) }}
      (App (App (Val (d @!! go.GoType.PointerType document.ty @!! go!"ServeHTTP")) (Val #w))
        (Val #r))
    {{ (response : Response), RET #(); ownWriter w response ∗ ⌜response.Valid⌝ ∗
        documentApp.remaining names requestId (.respond response) }} := by
  wp_start as ⟨#Hdocument, Hw, Hleft⟩
  unfold isDocument
  iNamed Hdocument
  wp_auto
  wp_apply sync.Mutex.wp_Lock $$ [$Hmu] as ⟨Hlocked, Hinv⟩
  unfold documentInv
  iNamed Hinv
  wp_auto
  imod documentApp.commit names (fun _ _ => CoPset.mem_full) requestId .look _ status status status
    ⟨rfl, rfl⟩ $$ Happ Hstate Hleft with ⟨Hstate, Hleft⟩
  wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlocked Hexpired Hstate]
  · inext
    iexists status
    iframe
  cases status with
  | expired =>
    simp only [isExpired]
    wp_auto
    wp_apply wp_ResponseWriter_WriteHeader w _ 410 (by omega) $$ [$Hw] as Hw
    wp_apply wp_ResponseWriter_Write $$ [$Hw] as Hw
    iapply HΦ $$ %Expiry.goneResponse
    iframe
    ipureintro; decide
  | shown =>
    simp only [isExpired]
    wp_auto
    wp_apply wp_ResponseWriter_Write $$ [$Hw] as Hw
    iapply HΦ $$ %(Expiry.shownResponse (ascii "The plan is secret.\n"))
    iframe
    ipureintro; decide

theorem isDocument_isHandler (d : Loc) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.expiry -∗
      isDocument names d -∗
      isHandler (Contract.ofApp documentApp names).pre (Contract.ofApp documentApp names).post
        (interface.mk (go.PointerType document.ty) #d) := by
  iintro #Hpkg #Hdocument
  unfold isHandler
  rw [show (Contract.ofApp documentApp names : Contract GF).pre = fun requestId _ =>
      documentApp.remaining names requestId (.perform .look fun status =>
        .respond (Expiry.responseOf (ascii "The plan is secret.\n") status)) from rfl,
    show (Contract.ofApp documentApp names : Contract GF).post = fun requestId _ response =>
      documentApp.remaining names requestId (.respond response) from rfl]
  iintro !> %w %r %requestId %request %Φ !> ⟨-, Hw, Hleft⟩ HΦ
  wp_apply wp_ServeHTTP names d w r requestId $$ [$Hpkg $Hdocument $Hw $Hleft] as %response Hanswer
  iapply HΦ $$ Hanswer

/-! ## The program -/

omit [HasExt tcpExt] in
theorem wp_fail (message : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! fail)) (Val #message)) {{ RET #(); True }} := by
  wp_start
  iapply HΦ; itrivial

omit [HasExt tcpExt] in
theorem wp_waitAnHour :
    {{ (True : IProp GF) }} (App (Val (@! waitAnHour)) (Val #())) {{ RET #(); True }} := by
  wp_start
  iapply HΦ; itrivial

theorem wp_main :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.expiry ∗
        httpInv Limits.default (Contract.ofApp documentApp names).toOrdered.onWire ∗
        documentApp.isApp names ∗
        documentApp.modelState names .shown }}
      (App (Val (@! main)) (Val #()))
    {{ RET #(); True }} := by
  wp_start as ⟨#Hhttp, #Happ, Hstate⟩
  wp_apply wandler.wp_Listen as %l %ok _
  cases ok
  · wp_auto
    wp_apply wp_fail
    iapply HΦ; itrivial
  wp_auto
  irename «$v1» => Hmu
  irename «$r0» => Hfields
  irename d => Hd
  generalize «$r0_ptr» = d at *
  generalize «$v1_ptr» = mu at *
  iStructNamed Hfields
  ipersist Hd
  ipersist content
  ipersist mu
  imod sync.init_Mutex (documentInv names d) ⊤ mu $$ Hmu [expired Hstate] with ⟨%γ, #Hmu⟩
  · inext
    unfold documentInv
    iexists .shown
    iframe
  ihave #Hdocument : isDocument names d $$ []
  · unfold isDocument
    iexists mu, γ
    rw [show ascii "The plan is secret.\n" = go!"The plan is secret.\n" from rfl]
    iframe #
  wp_apply wp_fork $$ []
  · wp_auto
    wp_apply wp_waitAnHour
    wp_apply wp_expire names d $$ [$Hpkg $Hdocument]
    itrivial
  wp_apply wandler.wp_Serve (Contract.ofApp documentApp names).toOrdered l
    (interface.mk (go.PointerType document.ty) #d) _ $$ []
  · rw [limitsOf_zero]
    ihave #Hlog := isLog_nil
    iframe #
    rw [Contract.toOrdered_pre, Contract.toOrdered_post]
    iapply isDocument_isHandler names d $$ [] Hdocument
    iPkgInit
  iapply HΦ; itrivial

/-! ## The whole program: the packages, then `main` -/

theorem wp_initialize' (table : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.github_com.iasakura.wandler.cmd.expiry table) :
    {{ ownInitializing table }}
      (App (Val initialize') (Val #()))
    {{ RET #(); ownInitializing table ∗
        isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.expiry }} := by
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
  if package = pkg_id.github_com.iasakura.wandler.cmd.expiry then
    isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.expiry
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
    GetIsPkgInitProp pkg_id.github_com.iasakura.wandler.cmd.expiry (table (GF := GF)) := by
  have h1 : table (GF := GF) pkg_id.github_com.iasakura.wandler.cmd.expiry = isPkgInit _ := rfl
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
    ⊢@{IProp GF} httpInv Limits.default (Contract.ofApp documentApp names).toOrdered.onWire -∗
      documentApp.isApp names -∗ documentApp.modelState names .shown -∗ ownGoState ∅ -∗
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
    (Wf (httpOf Limits.default history) ∧
      documentApp.ProducesOnWire (httpOf Limits.default history)) ∧
      ∀ thread ∈ threads, RealNotStuck thread machine ∧ ¬ UnrecoveredPanic thread := by
  refine documentApp.adequacy Limits.default program (fun {hG} names sameContext => ?_) execution
  obtain ⟨G, ⟨Lexts, Llctx, Lheap, Lgs, Lthr, Lcr⟩⟩ := hG
  cases sameContext
  letI hG : HeapGS .hasLC serverGF := ⟨G, ⟨Lexts, Llctx, Lheap, Lgs, Lthr, Lcr⟩⟩
  exact wp_program names

/-- What clients see is what the framework promises to every application (`Wf`), the order of
HTTP/1.1 (`InOrder`) and what the model allows (`App.ProducesOnWire`). -/
theorem program_correct (execution : Execution program history threads machine) :
    Wf (httpOf Limits.default history) ∧ InOrder (httpOf Limits.default history) ∧
      documentApp.ProducesOnWire (httpOf Limits.default history) :=
  ⟨(program_adequate execution).1.1, inOrder_httpOf Limits.default history,
    (program_adequate execution).1.2⟩

theorem program_safe (execution : Execution program history threads machine) :
    ∀ thread ∈ threads, RealNotStuck thread machine ∧ ¬ UnrecoveredPanic thread :=
  (program_adequate execution).2

/-- Once a response with the status 410 has left, a request that arrives later does not get the
document. It is told that the document is gone; for a `HEAD` request, this is sent without its
body. -/
theorem gone_for_good (execution : Execution program history threads machine)
    {beforeResponse between afterArrival later : List Event}
    {goneId laterId : ReqId} {laterRequest : Wandler.Request} {gone response : Response}
    (order : httpOf Limits.default history = beforeResponse ++ .resp goneId gone :: (between ++
      .req laterId laterRequest :: (afterArrival ++ .resp laterId response :: later)))
    (isGone : gone.status = 410) :
    response = Response.onWire laterRequest.method { status := 410, body := ascii "Gone\n" } := by
  obtain ⟨⟨wf, answers, produces, onWire⟩, -⟩ := program_adequate execution
  have wf' : Wf answers := (wf_wire answers).1 (by rw [onWire]; exact wf)
  -- the same events, in the history of what the model answered
  rw [order] at onWire
  obtain ⟨before', gone', rest, rfl, rfl, sentAs, onWire⟩ := wire_split onWire
  obtain ⟨between', rest, rfl, -, onWire⟩ := wireFrom_eq_append onWire
  obtain ⟨arrival, rest, rfl, isRequest, onWire⟩ := wireFrom_eq_cons onWire
  obtain rfl := wireEvent_eq_req isRequest
  obtain ⟨afterArrival', rest, rfl, -, onWire⟩ := wireFrom_eq_append onWire
  obtain ⟨answer, later', rfl, isResponse, -⟩ := wireFrom_eq_cons onWire
  obtain ⟨response', rfl, rfl⟩ := wireEvent_eq_resp isResponse
  have goneAnswer : gone'.status = 410 := by rw [← isGone, ← sentAs, Response.onWire_status]
  rw [Expiry.gone_for_good produces wf' goneAnswer, methodIn_req (r := laterRequest) ?_ (by simp)]
  · rfl
  · rw [show before' ++ .resp goneId gone' :: (between' ++ .req laterId laterRequest ::
      (afterArrival' ++ .resp laterId response' :: later')) =
      ([] ++ before' ++ [.resp goneId gone'] ++ between' ++ [.req laterId laterRequest] ++
        afterArrival') ++ .resp laterId response' :: later' by simp] at wf'
    simpa using ((wf_append _ _).1 wf').1

/-- To a client that sends no `HEAD` request, every response after a 410 is the same. Its type is the
one that the server adds (`defaultType`): the handler says none. -/
theorem gone_for_good_of_no_head (execution : Execution program history threads machine)
    (noHead : ∀ (i : ReqId) (request : Wandler.Request),
      .req i request ∈ httpOf Limits.default history → request.method ≠ ascii "HEAD")
    {beforeResponse between afterArrival later : List Event}
    {goneId laterId : ReqId} {laterRequest : Wandler.Request} {gone response : Response}
    (order : httpOf Limits.default history = beforeResponse ++ .resp goneId gone :: (between ++
      .req laterId laterRequest :: (afterArrival ++ .resp laterId response :: later)))
    (isGone : gone.status = 410) :
    response = { status := 410, fields := [Wandler.defaultType], body := ascii "Gone\n" } := by
  rw [gone_for_good execution order isGone,
    Response.onWire_of_ne (noHead laterId laterRequest (by rw [order]; simp))]
  rfl

end executions

end github_com.iasakura.wandler.cmd.expiry

end Perennial
