/-
The program `cmd/docsdb/main.go`, which serves the document application with its data in a
database. The last section has theorems about its executions, which the operational semantics of Go
defines (`DbCrashExecution`, Wandler/Kv/Adequacy.lean): the program may crash and start again, any
number of times. They do not mention Iris, and hold whatever the database `store` holds when the
program first starts. The history is that of all the runs together:

* `program_correct`: the HTTP history is well-formed and in the order of HTTP/1.1, and it is one
  that the model produces. The model is that of examples/docs (`Wandler/Examples/Docs.lean`), with
  the passwords, documents, readers and sessions that `store` holds (`Docs.settingsOf`).
* `program_safe`: no thread panics or gets stuck.
* `content_needs_login`: a response that shows the content of a document leaves only after a
  request with the password of one of its readers arrived.
* `logout_works`: after a logout, a GET request with the token does not succeed, also if the
  server has crashed and started again in between.

`go.Semantics` and `Assumptions`, which they take as hypotheses, are Perennial's model of Go and the
translation of the program.
-/
module

public import Wandler.Kv.Adequacy
public import Wandler.Examples.DocsDbProof
public import Wandler.Examples.DocsWire
public import Wandler.Proof.Init
public import Wandler.Proof.Serve
public import Wandler.GeneratedProof.github_com.iasakura.wandler.cmd.docsdb

@[expose] public section

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.iasakura.wandler.cmd.docsdb

/-- What the program implements when it starts with the database `store`. -/
abbrev docsApp (store : KvStore) : Wandler.App :=
  Docs.docApp (Docs.settingsOf store) Docs.docProcedure

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt kvExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.cmd.docsdb.Assumptions]

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.github_com.iasakura.wandler.cmd.docsdb :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.github_com.iasakura.wandler.cmd.docsdb :=
  build_get_is_pkg_init_wf

/-! ## Tokens -/

omit [HasExt tcpExt] [HasExt kvExt] in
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

omit [HasExt tcpExt] [HasExt kvExt] in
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

omit [HasExt tcpExt] [HasExt kvExt] in
theorem newToken_isTokenSource : ⊢ examples.docs.isTokenSource (GF := GF) (functions newToken []) := by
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

omit [HasExt tcpExt] [HasExt kvExt] in
theorem wp_fail (message : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! fail)) (Val #message)) {{ RET #(); True }} := by
  wp_start
  iapply HΦ; itrivial

omit [HasExt tcpExt] [HasExt kvExt] in
theorem wp_waitForSignal :
    {{ (True : IProp GF) }} (App (Val (@! waitForSignal)) (Val #())) {{ RET #(); True }} := by
  wp_start
  iapply HΦ; itrivial

omit [HasExt tcpExt] [HasExt kvExt] in
/-- `halt` does not return. -/
theorem halt_isStop : ⊢ examples.docsdb.isStop (GF := GF) (functions halt []) := by
  unfold examples.docsdb.isStop
  iintro !> %Φ !> - HΦ
  wp_func_call
  iloeb as IH
  wp_call
  iapply IH $$ HΦ

omit [HasExt tcpExt] [HasExt kvExt] in
theorem wp_connect :
    {{ (True : IProp GF) }} (App (Val (@! connect)) (Val #())) {{ RET #(); True }} := by
  wp_start
  iapply HΦ; itrivial

theorem wp_main (store : KvStore) (names : AppNames) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.docsdb ∗
        httpInv Limits.default (Contract.ofApp (docsApp store) names).toOrdered.onWire ∗
        (docsApp store).isApp names ∗
        (docsApp store).inDatabase names (Docs.Stores (Docs.settingsOf store)) }}
      (App (Val (@! main)) (Val #()))
    {{ RET #(); True }} := by
  wp_start as ⟨#Hhttp, #Happ, #Hdb⟩
  wp_apply wp_connect
  wp_apply wandler.wp_Listen as %l %ok _
  cases ok
  · wp_auto
    wp_apply wp_fail
    iapply HΦ; itrivial
  wp_auto
  ipersist l
  wp_apply wp_fork
  · wp_apply wp_waitForSignal
    wp_apply wandler.wp_CloseListener
    ipureintro; simp
  wp_apply examples.docsdb.wp_New (Docs.settingsOf store) names (functions newToken [])
    (functions halt []) $$ [] as %s #Hserver
  · iframe #
    isplit
    · iapply newToken_isTokenSource
    · iapply halt_isStop
  wp_apply wandler.wp_Serve (Contract.ofApp (docsApp store) names).toOrdered l
    (interface.mk (go.PointerType examples.docsdb.Server.ty) #s) _ $$ []
  · rw [limitsOf_zero]
    ihave #Hlog := isLog_nil
    iframe #
    rw [Contract.toOrdered_pre, Contract.toOrdered_post,
      show (Contract.ofApp (docsApp store) names : Contract GF) =
        Docs.docContract (Docs.settingsOf store) Docs.docProcedure names from rfl]
    iapply examples.docsdb.isServer_isHandler (Docs.settingsOf store) names s $$ [] Hserver
    iPkgInit
  iapply HΦ; itrivial

/-! ## The whole program: the packages, then `main` -/

omit [HasExt tcpExt] [HasExt kvExt] in
theorem examples_docsdb_initialize' (table : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.github_com.iasakura.wandler.examples.docsdb table) :
    {{ ownInitializing table }}
      (App (Val examples.docsdb.initialize') (Val #()))
    {{ RET #(); ownInitializing table ∗
        isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.docsdb }} := by
  wp_start as Hown
  iapply wp_package_init (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  wp_apply kv.retry.wp_initialize' _ Hinit.2.2.2.1 $$ Hown as ⟨Hown, #Hretry⟩
  wp_apply kv.wp_initialize' _ Hinit.2.2.1 $$ Hown as ⟨Hown, #Hkv⟩
  wp_apply wandler.wp_initialize' _ Hinit.2.1 $$ Hown as ⟨Hown, #Hwandler⟩
  iframe Hown
  is_pkg_init_finish

omit [HasExt tcpExt] [HasExt kvExt] in
theorem wp_initialize' (table : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.github_com.iasakura.wandler.cmd.docsdb table) :
    {{ ownInitializing table }}
      (App (Val initialize') (Val #()))
    {{ RET #(); ownInitializing table ∗
        isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.docsdb }} := by
  wp_start as Hown
  iapply wp_package_init (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  wp_apply wandler.tcp.wp_initialize' _ Hinit.2.2.2.1 $$ Hown as ⟨Hown, #Htcp⟩
  wp_apply examples_docsdb_initialize' _ Hinit.2.2.1 $$ Hown as ⟨Hown, #Hdocs⟩
  wp_apply wandler.wp_initialize' _ Hinit.2.1 $$ Hown as ⟨Hown, #Hwandler⟩
  iframe Hown
  is_pkg_init_finish

/-- What each package has after its initialization. -/
def table (package : GoString) : IProp GF :=
  if package = pkg_id.github_com.iasakura.wandler.cmd.docsdb then
    isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.docsdb
  else if package = pkg_id.github_com.iasakura.wandler.examples.docsdb then
    isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.docsdb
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
  else if package = pkg_id.github_com.iasakura.wandler.kv.retry then
    isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.kv.retry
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

omit [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt kvExt] go_gctx hG sem
  package_sem in
theorem table_ok :
    GetIsPkgInitProp pkg_id.github_com.iasakura.wandler.cmd.docsdb (table (GF := GF)) := by
  have h1 : table (GF := GF) pkg_id.github_com.iasakura.wandler.cmd.docsdb = isPkgInit _ := rfl
  have h2 : table (GF := GF) pkg_id.github_com.iasakura.wandler.examples.docsdb = isPkgInit _ :=
    rfl
  have h3 : table (GF := GF) pkg_id.github_com.iasakura.wandler = isPkgInit _ := rfl
  have h4 : table (GF := GF) pkg_id.github_com.iasakura.wandler.tcp = isPkgInit _ := rfl
  have hpack : table (GF := GF) pkg_id.github_com.iasakura.wandler.hpack = isPkgInit _ := rfl
  have h2 : table (GF := GF) pkg_id.github_com.iasakura.wandler.h2 = isPkgInit _ := rfl
  have h5 : table (GF := GF) pkg_id.github_com.iasakura.wandler.kv = isPkgInit _ := rfl
  have hretry : table (GF := GF) pkg_id.github_com.iasakura.wandler.kv.retry = isPkgInit _ := rfl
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

theorem wp_program (store : KvStore) (names : AppNames) :
    ⊢@{IProp GF} httpInv Limits.default (Contract.ofApp (docsApp store) names).toOrdered.onWire -∗
      (docsApp store).isApp names -∗
      (docsApp store).inDatabase names (Docs.Stores (Docs.settingsOf store)) -∗ ownGoState ∅ -∗
      WP program @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro #Hhttp #Happ #Hdb Hgs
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
  wp_apply wp_main store names $$ []
  · iframe #
  ipureintro; rfl

end proof

/-! ## Every execution of the program -/

section executions
attribute [local instance] dbExts dbExtsSemantics dbExtsInterp dbExts_hasTcp dbExts_hasKv
  dbExtsCrashInterp

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics] [Assumptions]
  {store : KvStore} {history : List NetEvent} {threads : List Expr} {machine : CfgState}

theorem program_adequate (execution : DbCrashExecution program store history threads machine) :
    (Wf (httpOf Limits.default history) ∧
      (docsApp store).ProducesOnWire (httpOf Limits.default history)) ∧
      ∀ thread ∈ threads, RealNotStuck thread machine ∧ ¬ UnrecoveredPanic thread := by
  refine (docsApp store).adequacy_database_crash Limits.default program store
    (Docs.Stores (Docs.settingsOf store)) (Docs.stores_stateOf store)
    (fun {hG} names sameContext => ?_) execution
  obtain ⟨G, ⟨Lexts, Llctx, Lheap, Lgs, Lthr, Lcr⟩⟩ := hG
  cases sameContext
  letI hG : HeapGS .hasLC serverGF := ⟨G, ⟨Lexts, Llctx, Lheap, Lgs, Lthr, Lcr⟩⟩
  exact wp_program store names

/-- `program_adequate`, for the parts of responses. Whatever a client has of a response, also of one
that a crash or a lost connection cut off, is the beginning of a response that the model could have
given when the last of it left. -/
theorem program_parts (execution : DbCrashExecution program store history threads machine) :
    PartsFit (docsApp store).ProducesOnWire (streamOf Limits.default history) := by
  refine (docsApp store).adequacy_database_crash_parts Limits.default program store
    (Docs.Stores (Docs.settingsOf store)) (Docs.stores_stateOf store)
    (fun {hG} names sameContext => ?_) execution
  obtain ⟨G, ⟨Lexts, Llctx, Lheap, Lgs, Lthr, Lcr⟩⟩ := hG
  cases sameContext
  letI hG : HeapGS .hasLC serverGF := ⟨G, ⟨Lexts, Llctx, Lheap, Lgs, Lthr, Lcr⟩⟩
  exact wp_program store names

/-- What clients see of all the runs of the server together is what the framework promises to every
application (`Wf`), the order of HTTP/1.1 (`InOrder`) and what the model allows
(`App.ProducesOnWire`), for the passwords, documents, readers and sessions that the database holds
when the program first starts. -/
theorem program_correct (execution : DbCrashExecution program store history threads machine) :
    Wf (httpOf Limits.default history) ∧ InOrder (httpOf Limits.default history) ∧
      (docsApp store).ProducesOnWire (httpOf Limits.default history) :=
  ⟨(program_adequate execution).1.1, inOrder_httpOf Limits.default history,
    (program_adequate execution).1.2⟩

theorem program_safe (execution : DbCrashExecution program store history threads machine) :
    ∀ thread ∈ threads, RealNotStuck thread machine ∧ ¬ UnrecoveredPanic thread :=
  (program_adequate execution).2

omit [GoGlobalContext] lctx sem [Assumptions] in
/-- `content_needs_login`, of any history that the model produces for the database `store`. -/
theorem content_needs_login_of_produces
    (noSessions : ∀ token : Docs.Token, store !! (ascii "sessions", token) = none)
    {before after : List Event} {requestId : ReqId} {response : Response}
    (produces : (docsApp store).ProducesOnWire (before ++ .resp requestId response :: after))
    (notFixed : response.body ∉ Docs.fixedBodies) (notRefused : ∀ why, response ≠ .refusal why)
    (notHead : response.body = [] → ∀ request : Wandler.Request,
      .req requestId request ∈ before → request.method ≠ ascii "HEAD") :
    ∃ doc : Docs.DocName, response.body = (store !! (ascii "contents", doc)).getD [] ∧
      ∃ (loginId : ReqId) (login : Wandler.Request) (user : Docs.UserName)
        (password : Docs.Password),
        (store !! (ascii "readers/" ++ doc, user)).isSome ∧
        store !! (ascii "passwords", user) = some password ∧
        .req loginId login ∈ before ∧
        login.method = ascii "POST" ∧ login.pathSegments = some [ascii "login", user] ∧
        login.body = password := by
  obtain ⟨doc, content, loginId, login, user, password, reader, right, arrived, asks⟩ :=
    Docs.document_needs_login_onWire (settings := Docs.settingsOf store) rfl rfl
      (fun token user h => by
        have status := (Docs.stores_stateOf store).token token
        rw [noSessions token] at status
        exact absurd (h.symm.trans status) (by simp [Docs.sessionStatus])) produces notFixed
      notRefused notHead
  obtain ⟨post, path, body⟩ := Docs.loginOf_some asks
  exact ⟨doc, content.trans ((Docs.stores_stateOf store).content doc), loginId, login, user,
    password, ((Docs.stores_stateOf store).reader doc user).1 reader, right, arrived, post, path,
    body⟩

/-- Before a response shows the content of a document, a request arrived that logs in, with the
password that the database had for them, a user whom the database named as a reader of the
document. The database had no session when the program first started. The response to a `HEAD`
request shows nothing: it has no body. -/
theorem content_needs_login (execution : DbCrashExecution program store history threads machine)
    (noSessions : ∀ token : Docs.Token, store !! (ascii "sessions", token) = none)
    {before after : List Event} {requestId : ReqId} {response : Response}
    (sent : httpOf Limits.default history = before ++ .resp requestId response :: after)
    (notFixed : response.body ∉ Docs.fixedBodies) (notRefused : ∀ why, response ≠ .refusal why)
    (notHead : response.body = [] → ∀ request : Wandler.Request,
      .req requestId request ∈ before → request.method ≠ ascii "HEAD") :
    ∃ doc : Docs.DocName, response.body = (store !! (ascii "contents", doc)).getD [] ∧
      ∃ (loginId : ReqId) (login : Wandler.Request) (user : Docs.UserName)
        (password : Docs.Password),
        (store !! (ascii "readers/" ++ doc, user)).isSome ∧
        store !! (ascii "passwords", user) = some password ∧
        .req loginId login ∈ before ∧
        login.method = ascii "POST" ∧ login.pathSegments = some [ascii "login", user] ∧
        login.body = password := by
  obtain ⟨⟨_, produces⟩, -⟩ := program_adequate execution
  rw [sent] at produces
  exact content_needs_login_of_produces noSessions produces notFixed notRefused notHead

/-- `content_needs_login` asks nothing more of a client that sends no `HEAD` request: then it holds
of every response, with or without a body. -/
theorem content_needs_login_of_no_head
    (execution : DbCrashExecution program store history threads machine)
    (noHead : ∀ (i : ReqId) (request : Wandler.Request),
      .req i request ∈ httpOf Limits.default history → request.method ≠ ascii "HEAD")
    (noSessions : ∀ token : Docs.Token, store !! (ascii "sessions", token) = none)
    {before after : List Event} {requestId : ReqId} {response : Response}
    (sent : httpOf Limits.default history = before ++ .resp requestId response :: after)
    (notFixed : response.body ∉ Docs.fixedBodies) (notRefused : ∀ why, response ≠ .refusal why) :
    ∃ doc : Docs.DocName, response.body = (store !! (ascii "contents", doc)).getD [] ∧
      ∃ (loginId : ReqId) (login : Wandler.Request) (user : Docs.UserName)
        (password : Docs.Password),
        (store !! (ascii "readers/" ++ doc, user)).isSome ∧
        store !! (ascii "passwords", user) = some password ∧
        .req loginId login ∈ before ∧
        login.method = ascii "POST" ∧ login.pathSegments = some [ascii "login", user] ∧
        login.body = password :=
  content_needs_login execution noSessions sent notFixed notRefused fun _ request arrived =>
    noHead _ request (by rw [sent]; exact List.mem_append_left _ arrived)

omit [GoGlobalContext] lctx sem [Assumptions] in
/-- `content_needs_login_shown`, of any history with parts that the model explains for the database
`store`. -/
theorem content_needs_login_of_parts
    (noSessions : ∀ token : Docs.Token, store !! (ascii "sessions", token) = none)
    {stream before after : List StreamEvent} {requestId : ReqId} {now : Bytes}
    (fits : PartsFit (docsApp store).ProducesOnWire stream)
    (sent : stream = before ++ .data requestId now :: after)
    (notFixed : ∀ fixed ∈ Docs.fixedBodies, ¬ shownOf before requestId ++ now <+: fixed)
    (notRefused : ∀ why, ¬ shownOf before requestId ++ now <+: (Response.refusal why).body) :
    ∃ doc : Docs.DocName,
      shownOf before requestId ++ now <+: (store !! (ascii "contents", doc)).getD [] ∧
      ∃ (loginId : ReqId) (login : Wandler.Request) (user : Docs.UserName)
        (password : Docs.Password),
        (store !! (ascii "readers/" ++ doc, user)).isSome ∧
        store !! (ascii "passwords", user) = some password ∧
        .req loginId login ∈ wholeOf before ∧
        login.method = ascii "POST" ∧ login.pathSegments = some [ascii "login", user] ∧
        login.body = password := by
  obtain ⟨doc, content, loginId, login, user, password, reader, right, arrived, asks⟩ :=
    Docs.document_needs_login_shown (settings := Docs.settingsOf store) rfl rfl
      (fun token user h => by
        have status := (Docs.stores_stateOf store).token token
        rw [noSessions token] at status
        exact absurd (h.symm.trans status) (by simp [Docs.sessionStatus])) fits sent notFixed
      notRefused
  obtain ⟨post, path, body⟩ := Docs.loginOf_some asks
  exact ⟨doc, (Docs.stores_stateOf store).content doc ▸ content, loginId, login, user,
    password, ((Docs.stores_stateOf store).reader doc user).1 reader, right, arrived, post, path,
    body⟩

/-- `content_needs_login`, for what a client has of a response, whether or not the response ever
becomes complete: the connection may be lost after any byte, and the server may crash. When the
bytes `now` of a body leave, the client has `shownOf before requestId ++ now` of it. If this is not
the beginning of one of the other bodies that the server sends, it is the beginning of the content
of a document. And before these bytes left, a request arrived that logs in, with the password that
the database had for them, a user whom the database named as a reader of the document. -/
theorem content_needs_login_shown
    (execution : DbCrashExecution program store history threads machine)
    (noSessions : ∀ token : Docs.Token, store !! (ascii "sessions", token) = none)
    {before after : List StreamEvent} {requestId : ReqId} {now : Bytes}
    (sent : streamOf Limits.default history = before ++ .data requestId now :: after)
    (notFixed : ∀ fixed ∈ Docs.fixedBodies, ¬ shownOf before requestId ++ now <+: fixed)
    (notRefused : ∀ why, ¬ shownOf before requestId ++ now <+: (Response.refusal why).body) :
    ∃ doc : Docs.DocName,
      shownOf before requestId ++ now <+: (store !! (ascii "contents", doc)).getD [] ∧
      ∃ (loginId : ReqId) (login : Wandler.Request) (user : Docs.UserName)
        (password : Docs.Password),
        (store !! (ascii "readers/" ++ doc, user)).isSome ∧
        store !! (ascii "passwords", user) = some password ∧
        .req loginId login ∈ wholeOf before ∧
        login.method = ascii "POST" ∧ login.pathSegments = some [ascii "login", user] ∧
        login.body = password :=
  content_needs_login_of_parts noSessions (program_parts execution) sent notFixed notRefused

/-- Once the response to a logout has left, a GET request that arrives later with the same token
does not succeed, in the same run of the server or in a later one. -/
theorem logout_works (execution : DbCrashExecution program store history threads machine)
    {beforeResponse between afterArrival later : List Event}
    {logoutId getId : ReqId} {logout get : Wandler.Request} {loggedOut response : Response}
    (order : httpOf Limits.default history = beforeResponse ++ .resp logoutId loggedOut ::
      (between ++
      .req getId get :: (afterArrival ++ .resp getId response :: later)))
    (asked : .req logoutId logout ∈ beforeResponse)
    (isLogout : logout.method = ascii "POST" ∧ logout.pathSegments = some [ascii "logout"])
    (succeeded : loggedOut.status = 200)
    (isGet : get.method = ascii "GET")
    (sameToken : get.cookie (ascii "token") = logout.cookie (ascii "token")) :
    response.status ≠ 200 := by
  obtain ⟨⟨wf, produces⟩, -⟩ := program_adequate execution
  rw [order] at wf produces
  exact Docs.no_get_after_logout_onWire produces wf asked isLogout succeeded isGet sameToken

end executions

end github_com.iasakura.wandler.cmd.docsdb

end Perennial
