/-
The program `cmd/herald/main.go`, which says hello, and tells another server when it starts.

It is an example of a job (`Wandler/App/Jobs.lean`): `main` starts a thread with a `go` statement,
and the thread calls the other server. No request asks for this. `wp_main` starts the job of the
model where the program starts the thread (`App.startJob`), and gives the thread what is left of
the job. `wp_announce` is the proof of the thread.

The last section has theorems about the executions of the program on several nodes, each of which
may crash and start again (`ServiceExecution`, Wandler/Service/Machine.lean). They do not mention
Iris. `history` is the record of the clients' connections of all the nodes and all their runs
together, and `dialed` that of the connections that all of them opened:

* `nodes_correct`: the HTTP history is well-formed and in the order of HTTP/1.1, and there is one
  run of the model `heraldApp` that has this history and made the calls which the network carried.
* `nodes_safe`: no thread of any node panics or gets stuck, also not the threads of jobs.
* `nodes_sends_only_up`: on every connection that a node opened, it has sent the line "up", or the
  start of it, and only to `localhost:8081`.

A node that starts again starts the job again, so the other server may be told more than once.
-/
module

public import Wandler.Examples.Herald
public import Wandler.Proof.Init
public import Wandler.Proof.Jobs
public import Wandler.Proof.Serve
public import Wandler.Proof.Writer
public import Wandler.Service.JobsAdequacy
public import Wandler.GeneratedProof.github_com.iasakura.wandler.cmd.herald

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.iasakura.wandler.cmd.herald

/-- The server that the program tells. -/
def peer : Bytes := ascii "localhost:8081"

/-- What the program implements. -/
abbrev heraldApp : Wandler.App := Herald.heraldApp peer

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt dialExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.cmd.herald.Assumptions]

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.github_com.iasakura.wandler.cmd.herald :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.github_com.iasakura.wandler.cmd.herald :=
  build_get_is_pkg_init_wf

variable (names : JobNames)

/-! ## The handler -/

def isHerald (h : Loc) : IProp GF :=
  iprop("#Hgreeting" ∷ h.[herald, go!"greeting"] ↦□ (ascii "hello\n" : GoString) ∗
    "#Happ" ∷ heraldApp.isApp names.calls.app)

instance isHerald_persistent (h : Loc) : Persistent (isHerald (GF := GF) names h) := by
  unfold isHerald named; infer_instance

theorem wp_ServeHTTP (h w r : Loc) (requestId : ReqId) (request : Wandler.Request) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.herald ∗
        isHerald names h ∗ ownWriter w .initial ∗ ownRequest r request ∗
        heraldApp.remaining names.calls.app requestId (heraldApp.procedure request) }}
      (App (App (Val (h @!! go.GoType.PointerType herald.ty @!! go!"ServeHTTP")) (Val #w))
        (Val #r))
    {{ (response : Response), RET #(); ownWriter w response ∗ ⌜response.Valid⌝ ∗
        heraldApp.remaining names.calls.app requestId (.respond response) }} := by
  wp_start as ⟨#Hherald, Hw, Hr, Hleft⟩
  unfold isHerald
  iNamed Hherald
  rw [show heraldApp.procedure request = .respond Herald.hello from rfl]
  wp_auto
  wp_apply wandler.wp_ResponseWriter_Write $$ [$Hw] as Hw
  iapply HΦ $$ %Herald.hello
  iframe
  ipureintro; decide

theorem isHerald_isHandler (h : Loc) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.herald -∗
      isHerald names h -∗
      isHandler (Contract.ofApp heraldApp names.calls.app).pre
        (Contract.ofApp heraldApp names.calls.app).post
        (interface.mk (go.PointerType herald.ty) #h) := by
  iintro #Hpkg #Hherald
  unfold isHandler
  rw [show (Contract.ofApp heraldApp names.calls.app : Contract GF).pre =
      fun requestId request =>
        heraldApp.remaining names.calls.app requestId (heraldApp.procedure request) from rfl,
    show (Contract.ofApp heraldApp names.calls.app : Contract GF).post =
      fun requestId _ response =>
        heraldApp.remaining names.calls.app requestId (.respond response) from rfl]
  iintro !> %w %r %requestId %request %Φ !> ⟨Hr, Hw, Hleft⟩ HΦ
  wp_apply wp_ServeHTTP names h w r requestId request $$ [$Hpkg $Hherald $Hw $Hr $Hleft]
    as %response Hanswer
  iapply HΦ $$ Hanswer

/-! ## The job -/

/-- The thread of the job: it starts the call of the job, sends the line, and closes. It does not
wait for an answer, so the call of the model stays without one. -/
theorem wp_announce (number : Nat) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.herald ∗
        callsInv (WithJobs Unit Unit (CallResult Empty)) names.calls ∗
        heraldApp.isApp names.calls.app ∗
        jobsInv Unit Empty names (fun _ : Unit => iprop(True)) ∗
        jobLeft (Herald.work peer) names number (Herald.work peer ()) }}
      (App (Val (@! announce)) (Val #(go!"localhost:8081")))
    {{ RET #(); True }} := by
  wp_start as ⟨#Hcalls, #Happ, #Hjobs, Hleft⟩
  rw [show Herald.work peer () = .ask ⟨go!"localhost:8081", go!"up\n"⟩ fun _ => .done from rfl]
  wp_auto
  wp_apply wandler.tcp.wp_DialJob names (fun _ : Unit => iprop(True)) number
    ⟨go!"localhost:8081", go!"up\n"⟩ (fun _ => .done) $$ [$Hcalls $Happ $Hjobs $Hleft]
    as %c %ok Hleft
  cases ok with
  | false =>
    wp_auto
    iapply HΦ; itrivial
  | true =>
    simp only [↓reduceIte]
    icases Hleft with ⟨%callNumber, Hcall, Hleft⟩
    wp_auto
    wp_apply wandler.tcp.wp_WriteDialed names.calls c (go!"up\n")
      ⟨go!"localhost:8081", go!"up\n"⟩ callNumber [] [] List.prefix_rfl $$ [$Hcalls $Hcall]
      as %sent ⟨%some, %whole, Hcall⟩
    wp_apply wandler.tcp.wp_CloseDialed names.calls c $$ [$Hcalls]
    iapply HΦ; itrivial

/-! ## The program -/

omit [HasExt tcpExt] [HasExt dialExt] in
theorem wp_fail (message : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! fail)) (Val #message)) {{ RET #(); True }} := by
  wp_start
  iapply HΦ; itrivial

theorem wp_main :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.herald ∗
        httpInv Limits.default (Contract.ofApp heraldApp names.calls.app).toOrdered.onWire ∗
        heraldApp.isApp names.calls.app ∗
        callsInv (WithJobs Unit Unit (CallResult Empty)) names.calls ∗
        jobsInv Unit Empty names (fun _ : Unit => iprop(True)) }}
      (App (Val (@! main)) (Val #()))
    {{ RET #(); True }} := by
  wp_start as ⟨#Hhttp, #Happ, #Hcalls, #Hjobs⟩
  wp_apply wandler.wp_Listen as %l %ok _
  cases ok
  · wp_auto
    wp_apply wp_fail
    iapply HΦ; itrivial
  wp_auto
  -- the job starts where its thread does
  imod App.startJob (work := Herald.work peer) names (fun _ : Unit => iprop(True)) ()
    $$ Hcalls Happ Hjobs with ⟨%number, Hleft⟩
  wp_apply wp_fork $$ [Hleft]
  · wp_auto
    wp_apply wp_announce names number $$ [$Hpkg $Hcalls $Happ $Hjobs $Hleft]
    itrivial
  wp_alloc h as Hfields
  iStructNamed Hfields
  ipersist greeting
  ihave #Hherald : isHerald names h $$ []
  · unfold isHerald
    rw [show ascii "hello\n" = go!"hello\n" from rfl]
    iframe #
  wp_auto
  wp_apply wandler.wp_Serve (Contract.ofApp heraldApp names.calls.app).toOrdered l
    (interface.mk (go.PointerType herald.ty) #h) _ $$ []
  · rw [limitsOf_zero]
    ihave #Hlog := isLog_nil
    iframe #
    rw [Contract.toOrdered_pre, Contract.toOrdered_post]
    iapply isHerald_isHandler names h $$ [] Hherald
    iPkgInit
  iapply HΦ; itrivial

/-! ## The whole program: the packages, then `main` -/

theorem wp_initialize' (table : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.github_com.iasakura.wandler.cmd.herald table) :
    {{ ownInitializing table }}
      (App (Val initialize') (Val #()))
    {{ RET #(); ownInitializing table ∗
        isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.herald }} := by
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
  if package = pkg_id.github_com.iasakura.wandler.cmd.herald then
    isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.herald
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

omit [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt dialExt] go_gctx hG sem
  package_sem in
theorem table_ok :
    GetIsPkgInitProp pkg_id.github_com.iasakura.wandler.cmd.herald (table (GF := GF)) := by
  have h1 : table (GF := GF) pkg_id.github_com.iasakura.wandler.cmd.herald = isPkgInit _ := rfl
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
    ⊢@{IProp GF}
      httpInv Limits.default (Contract.ofApp heraldApp names.calls.app).toOrdered.onWire -∗
      heraldApp.isApp names.calls.app -∗
      callsInv (WithJobs Unit Unit (CallResult Empty)) names.calls -∗
      jobsInv Unit Empty names (fun _ : Unit => iprop(True)) -∗ ownGoState ∅ -∗
      WP program @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro #Hhttp #Happ #Hcalls #Hjobs Hgs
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
attribute [local instance] serviceExts serviceExtsSemantics serviceExtsInterp serviceExts_hasTcp
  serviceExts_hasKv serviceExts_hasDial serviceExts_hasClock serviceExts_hasReflect
  serviceExts_hasSettings serviceExtsCrashInterp

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics] [Assumptions]
  {store : KvStore} {history : List NetEvent} {dialed : List DialEvent} {system : DistCfg}

/-- The program reads no settings: the theorems hold whatever they are. -/
def AnySettings (_ : Settings) : Prop := True

theorem nodes_adequate
    (execution : ServiceExecution program AnySettings store history dialed system) :
    (Wf (httpOf Limits.default history) ∧
      heraldApp.ProducesWithCalls WithCalls.calls (httpOf Limits.default history)
        (exchanges dialed)) ∧
      ∀ (node : Nat) (threads : List Expr) (σ : state),
        system.nodes[node]? = some (threads, σ) →
        ∀ thread ∈ threads,
          RealNotStuck thread (σ, system.global) ∧ ¬ UnrecoveredPanic thread := by
  refine App.adequacy_service_jobs () _ _ (Herald.work peer) Limits.default program AnySettings
    store (fun {hG} names sameContext _ => ?_) execution
  obtain ⟨G, ⟨Lexts, Llctx, Lheap, Lgs, Lthr, Lcr⟩⟩ := hG
  cases sameContext
  letI hG : HeapGS .hasLC serverGF := ⟨G, ⟨Lexts, Llctx, Lheap, Lgs, Lthr, Lcr⟩⟩
  exact wp_program names

/-- What clients see of all the nodes together is what the framework promises to every application
(`Wf`), the order of HTTP/1.1 (`InOrder`) and what the model allows, in a run whose calls, those of
its jobs, are the connections that the nodes opened (`App.ProducesWithCalls`). -/
theorem nodes_correct
    (execution : ServiceExecution program AnySettings store history dialed system) :
    Wf (httpOf Limits.default history) ∧ InOrder (httpOf Limits.default history) ∧
      heraldApp.ProducesWithCalls WithCalls.calls (httpOf Limits.default history)
        (exchanges dialed) :=
  ⟨(nodes_adequate execution).1.1, inOrder_httpOf Limits.default history,
    (nodes_adequate execution).1.2⟩

/-- No thread of any node has panicked, and none is stuck: not the threads that answer requests,
and not the thread of the job. -/
theorem nodes_safe
    (execution : ServiceExecution program AnySettings store history dialed system)
    {node : Nat} {threads : List Expr} {σ : state}
    (at_node : system.nodes[node]? = some (threads, σ)) :
    ∀ thread ∈ threads, RealNotStuck thread (σ, system.global) ∧ ¬ UnrecoveredPanic thread :=
  (nodes_adequate execution).2 node threads σ at_node

/-- On every connection that a node opened, it has sent the line "up", or the start of it, and only
to `localhost:8081`. So the job sends to other servers what the model says, and the requests send
nothing. -/
theorem nodes_sends_only_up
    (execution : ServiceExecution program AnySettings store history dialed system)
    {exchange : Exchange} (opened : exchange ∈ exchanges dialed) :
    exchange.address = ascii "localhost:8081" ∧ exchange.sent <+: ascii "up\n" := by
  obtain ⟨⟨-, trace, state, pending, run, -, carried⟩, -⟩ := nodes_adequate execution
  obtain ⟨called, made, carries⟩ := forall₂_left carried opened
  have isUp : called.call = Herald.up peer := Herald.sends_only_up run made
  have address := carries.address
  have message := carries.message
  rw [isUp] at address message
  exact ⟨address, message⟩

end executions

end github_com.iasakura.wandler.cmd.herald

end Perennial
