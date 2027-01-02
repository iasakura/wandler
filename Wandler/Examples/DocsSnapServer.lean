/-
The program `cmd/docssnap/main.go`, which serves the document application with its data in a
database with snapshot isolation. The last section has theorems about its executions, which the
operational semantics of Go defines (`SnapExecution`, Wandler/SnapKv/Adequacy.lean). They do not
mention Iris, and hold whatever the database `store` holds when the program starts:

* `program_runs_transactions`: the HTTP history is well-formed, and it is one of the server of
  `Wandler/Examples/DocsSnap.lean`, which runs a transaction of the database for each action and
  tries it up to four times.
* `program_correct`: so the history is one that the model produces (`DocsSnap.snapDocs_produces`).
  The model is that of examples/docs (`Wandler/Examples/Docs.lean`), with the passwords,
  documents, readers and sessions that `store` holds.
* `program_safe`: no thread panics or gets stuck.
* `content_needs_login`: a response that shows the content of a document leaves only after a
  request with the password of one of its readers arrived.
* `logout_works`: after a logout, a GET request with the token does not succeed.

`go.Semantics` and `Assumptions`, which they take as hypotheses, are Perennial's model of Go and the
translation of the program.
-/
module

public import Wandler.SnapKv.Adequacy
public import Wandler.Examples.DocsSnapProof
public import Wandler.Examples.DocsWire
public import Wandler.Proof.Init
public import Wandler.Proof.Serve
public import Wandler.GeneratedProof.github_com.iasakura.wandler.cmd.docssnap

@[expose] public section

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.iasakura.wandler.cmd.docssnap

/-- What the code follows when it starts with the database `store`: the transactions of
`Wandler/Examples/DocsSnap.lean`, each tried up to four times. -/
abbrev serverApp (store : SnapStore) : Wandler.App := DocsSnap.snapDocs store 3

/-- What the program implements when it starts with the database `store`: the model of
examples/docs, with what `store` holds. -/
abbrev docsApp (store : SnapStore) : Wandler.App :=
  Docs.docApp (Docs.settingsOf (DocsSnap.present store)) Docs.docProcedure

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt snapExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.cmd.docssnap.Assumptions]

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.github_com.iasakura.wandler.cmd.docssnap :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.github_com.iasakura.wandler.cmd.docssnap :=
  build_get_is_pkg_init_wf

/-! ## Tokens -/

omit [HasExt tcpExt] [HasExt snapExt] in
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

omit [HasExt tcpExt] [HasExt snapExt] in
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

omit [HasExt tcpExt] [HasExt snapExt] in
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

omit [HasExt tcpExt] [HasExt snapExt] in
theorem wp_fail (message : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! fail)) (Val #message)) {{ RET #(); True }} := by
  wp_start
  iapply HΦ; itrivial

omit [HasExt tcpExt] [HasExt snapExt] in
theorem wp_waitForSignal :
    {{ (True : IProp GF) }} (App (Val (@! waitForSignal)) (Val #())) {{ RET #(); True }} := by
  wp_start
  iapply HΦ; itrivial

omit [HasExt tcpExt] [HasExt snapExt] in
/-- `halt` does not return. -/
theorem halt_isStop : ⊢ examples.docssnap.isStop (GF := GF) (functions halt []) := by
  unfold examples.docssnap.isStop
  iintro !> %Φ !> - HΦ
  wp_func_call
  iloeb as IH
  wp_call
  iapply IH $$ HΦ

omit [HasExt tcpExt] [HasExt snapExt] in
theorem wp_connect :
    {{ (True : IProp GF) }} (App (Val (@! connect)) (Val #())) {{ RET #(); True }} := by
  wp_start
  iapply HΦ; itrivial

theorem wp_main (store : SnapStore) (names : AppNames) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.docssnap ∗
        httpInv Limits.default (Contract.ofApp (serverApp store) names).toOrdered.onWire ∗
        (serverApp store).isApp names ∗
        (serverApp store).modelState names (serverApp store).initial ∗
        snapStored { store := store, commits := [] } }}
      (App (Val (@! main)) (Val #()))
    {{ RET #(); True }} := by
  wp_start as ⟨#Hhttp, #Happ, Hstate, Hstored⟩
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
  imod Snapshot.inDatabase_alloc store examples.docssnap.procedure names $$ Hstored Hstate
    with #Hdb
  wp_apply examples.docssnap.wp_New store names (functions newToken []) (functions halt [])
    $$ [] as %s #Hserver
  · iframe #
    isplit
    · iapply newToken_isTokenSource
    · iapply halt_isStop
  wp_apply wandler.wp_Serve (Contract.ofApp (serverApp store) names).toOrdered l
    (interface.mk (go.PointerType examples.docssnap.Server.ty) #s) _ $$ []
  · rw [limitsOf_zero]
    ihave #Hlog := isLog_nil
    iframe #
    rw [Contract.toOrdered_pre, Contract.toOrdered_post]
    iapply examples.docssnap.isServer_isHandler store names s $$ [] Hserver
    iPkgInit
  iapply HΦ; itrivial

/-! ## The whole program: the packages, then `main` -/

omit [HasExt tcpExt] [HasExt snapExt] in
theorem examples_docssnap_initialize' (table : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.github_com.iasakura.wandler.examples.docssnap table) :
    {{ ownInitializing table }}
      (App (Val examples.docssnap.initialize') (Val #()))
    {{ RET #(); ownInitializing table ∗
        isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.docssnap }} := by
  wp_start as Hown
  iapply wp_package_init (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  wp_apply snapkv.wp_initialize' _ Hinit.2.2.2.1 $$ Hown as ⟨Hown, #Hsnapkv⟩
  wp_apply input.wp_initialize' _ Hinit.2.2.1 $$ Hown as ⟨Hown, #Hinput⟩
  wp_apply wandler.wp_initialize' _ Hinit.2.1 $$ Hown as ⟨Hown, #Hwandler⟩
  iframe Hown
  is_pkg_init_finish

omit [HasExt tcpExt] [HasExt snapExt] in
theorem wp_initialize' (table : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.github_com.iasakura.wandler.cmd.docssnap table) :
    {{ ownInitializing table }}
      (App (Val initialize') (Val #()))
    {{ RET #(); ownInitializing table ∗
        isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.docssnap }} := by
  wp_start as Hown
  iapply wp_package_init (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  wp_apply wandler.tcp.wp_initialize' _ Hinit.2.2.2.1 $$ Hown as ⟨Hown, #Htcp⟩
  wp_apply examples_docssnap_initialize' _ Hinit.2.2.1 $$ Hown as ⟨Hown, #Hdocs⟩
  wp_apply wandler.wp_initialize' _ Hinit.2.1 $$ Hown as ⟨Hown, #Hwandler⟩
  iframe Hown
  is_pkg_init_finish

/-- What each package has after its initialization. -/
def table (package : GoString) : IProp GF :=
  if package = pkg_id.github_com.iasakura.wandler.cmd.docssnap then
    isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.docssnap
  else if package = pkg_id.github_com.iasakura.wandler.examples.docssnap then
    isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.docssnap
  else if package = pkg_id.github_com.iasakura.wandler then
    isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler
  else if package = pkg_id.github_com.iasakura.wandler.input then
    isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.input
  else if package = pkg_id.github_com.iasakura.wandler.tcp then
    isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.tcp
  else if package = pkg_id.github_com.iasakura.wandler.hpack then
    isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.hpack
  else if package = pkg_id.github_com.iasakura.wandler.h2 then
    isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.h2
  else if package = pkg_id.github_com.iasakura.wandler.snapkv then
    isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.snapkv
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

omit [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt snapExt] go_gctx hG sem
  package_sem in
theorem table_ok :
    GetIsPkgInitProp pkg_id.github_com.iasakura.wandler.cmd.docssnap (table (GF := GF)) := by
  have h1 : table (GF := GF) pkg_id.github_com.iasakura.wandler.cmd.docssnap = isPkgInit _ := rfl
  have h2 : table (GF := GF) pkg_id.github_com.iasakura.wandler.examples.docssnap = isPkgInit _ :=
    rfl
  have h3 : table (GF := GF) pkg_id.github_com.iasakura.wandler = isPkgInit _ := rfl
  have hinput : table (GF := GF) pkg_id.github_com.iasakura.wandler.input = isPkgInit _ := rfl
  have h4 : table (GF := GF) pkg_id.github_com.iasakura.wandler.tcp = isPkgInit _ := rfl
  have hpack : table (GF := GF) pkg_id.github_com.iasakura.wandler.hpack = isPkgInit _ := rfl
  have h2 : table (GF := GF) pkg_id.github_com.iasakura.wandler.h2 = isPkgInit _ := rfl
  have h5 : table (GF := GF) pkg_id.github_com.iasakura.wandler.snapkv = isPkgInit _ := rfl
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

theorem wp_program (store : SnapStore) (names : AppNames) :
    ⊢@{IProp GF} httpInv Limits.default (Contract.ofApp (serverApp store) names).toOrdered.onWire -∗
      (serverApp store).isApp names -∗
      (serverApp store).modelState names (serverApp store).initial -∗
      snapStored { store := store, commits := [] } -∗ ownGoState ∅ -∗
      WP program @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro #Hhttp #Happ Hstate Hstored Hgs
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
  wp_apply wp_main store names $$ [Hstate Hstored]
  · iframe # ∗
  ipureintro; rfl

end proof

/-! ## Every execution of the program -/

section executions
attribute [local instance] snapExts snapExtsSemantics snapExtsInterp snapExts_hasTcp
  snapExts_hasSnap

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics] [Assumptions]
  {store : SnapStore} {history : List NetEvent} {threads : List Expr} {machine : CfgState}

theorem program_adequate (execution : SnapExecution program store history threads machine) :
    (Wf (httpOf Limits.default history) ∧
      (serverApp store).ProducesOnWire (httpOf Limits.default history)) ∧
      ∀ thread ∈ threads, RealNotStuck thread machine ∧ ¬ UnrecoveredPanic thread := by
  refine (serverApp store).adequacy_snapshot Limits.default program store
    (fun {hG} names sameContext => ?_)
    execution
  obtain ⟨G, ⟨Lexts, Llctx, Lheap, Lgs, Lthr, Lcr⟩⟩ := hG
  cases sameContext
  letI hG : HeapGS .hasLC serverGF := ⟨G, ⟨Lexts, Llctx, Lheap, Lgs, Lthr, Lcr⟩⟩
  exact wp_program store names

/-- What clients see is what the framework promises to every application (`Wf`), and what they see
of the server that runs the transactions of `Wandler/Examples/DocsSnap.lean` on a database with
snapshot isolation (`App.ProducesOnWire`). -/
theorem program_runs_transactions
    (execution : SnapExecution program store history threads machine) :
    Wf (httpOf Limits.default history) ∧
      (serverApp store).ProducesOnWire (httpOf Limits.default history) :=
  (program_adequate execution).1

/-- What clients see is what the framework promises to every application (`Wf`), the order of
HTTP/1.1 (`InOrder`) and what the model allows, for the passwords, documents, readers and sessions
that the database holds when the program starts. -/
theorem program_correct (execution : SnapExecution program store history threads machine) :
    Wf (httpOf Limits.default history) ∧ InOrder (httpOf Limits.default history) ∧
      (docsApp store).ProducesOnWire (httpOf Limits.default history) :=
  ⟨(program_adequate execution).1.1, inOrder_httpOf Limits.default history,
    (program_adequate execution).1.2.mono fun _ => DocsSnap.snapDocs_produces store 3⟩

theorem program_safe (execution : SnapExecution program store history threads machine) :
    ∀ thread ∈ threads, RealNotStuck thread machine ∧ ¬ UnrecoveredPanic thread :=
  (program_adequate execution).2

/-- Before a response shows the content of a document, a request arrived that logs in, with the
password that the database had for them, a user whom the database named as a reader of the
document. The database had no session when the program started. The response to a `HEAD` request
shows nothing: it has no body. -/
theorem content_needs_login (execution : SnapExecution program store history threads machine)
    (noSessions : ∀ token : Docs.Token, store.valueOf (ascii "sessions", token) = none)
    {before after : List Event} {requestId : ReqId} {response : Response}
    (sent : httpOf Limits.default history = before ++ .resp requestId response :: after)
    (notFixed : response.body ∉ Docs.fixedBodies) (notRefused : ∀ why, response ≠ .refusal why)
    (notHead : response.body = [] → ∀ request : Wandler.Request,
      .req requestId request ∈ before → request.method ≠ ascii "HEAD") :
    ∃ doc : Docs.DocName, response.body = (store.valueOf (ascii "contents", doc)).getD [] ∧
      ∃ (loginId : ReqId) (login : Wandler.Request) (user : Docs.UserName)
        (password : Docs.Password),
        (store.valueOf (ascii "readers/" ++ doc, user)).isSome ∧
        store.valueOf (ascii "passwords", user) = some password ∧
        .req loginId login ∈ before ∧
        login.method = ascii "POST" ∧ login.pathSegments = some [ascii "login", user] ∧
        login.body = password := by
  obtain ⟨_, _, produces⟩ := program_correct execution
  rw [sent] at produces
  have holds := Docs.stores_stateOf (DocsSnap.present store)
  obtain ⟨doc, content, loginId, login, user, password, reader, right, arrived, asks⟩ :=
    Docs.document_needs_login_onWire (settings := Docs.settingsOf (DocsSnap.present store)) rfl rfl
      (fun token user h => by
        have status := holds.token token
        rw [DocsSnap.present_lookup, noSessions token] at status
        exact absurd (h.symm.trans status) (by simp [Docs.sessionStatus])) produces notFixed
      notRefused notHead
  obtain ⟨post, path, body⟩ := Docs.loginOf_some asks
  exact ⟨doc, content.trans (holds.content doc), loginId, login, user, password,
    (holds.reader doc user).1 reader, right, arrived, post, path, body⟩

/-- `content_needs_login` asks nothing more of a client that sends no `HEAD` request: then it holds
of every response, with or without a body. -/
theorem content_needs_login_of_no_head
    (execution : SnapExecution program store history threads machine)
    (noHead : ∀ (i : ReqId) (request : Wandler.Request),
      .req i request ∈ httpOf Limits.default history → request.method ≠ ascii "HEAD")
    (noSessions : ∀ token : Docs.Token, store.valueOf (ascii "sessions", token) = none)
    {before after : List Event} {requestId : ReqId} {response : Response}
    (sent : httpOf Limits.default history = before ++ .resp requestId response :: after)
    (notFixed : response.body ∉ Docs.fixedBodies) (notRefused : ∀ why, response ≠ .refusal why) :
    ∃ doc : Docs.DocName, response.body = (store.valueOf (ascii "contents", doc)).getD [] ∧
      ∃ (loginId : ReqId) (login : Wandler.Request) (user : Docs.UserName)
        (password : Docs.Password),
        (store.valueOf (ascii "readers/" ++ doc, user)).isSome ∧
        store.valueOf (ascii "passwords", user) = some password ∧
        .req loginId login ∈ before ∧
        login.method = ascii "POST" ∧ login.pathSegments = some [ascii "login", user] ∧
        login.body = password :=
  content_needs_login execution noSessions sent notFixed notRefused fun _ request arrived =>
    noHead _ request (by rw [sent]; exact List.mem_append_left _ arrived)

/-- Once the response to a logout has left, a GET request that arrives later with the same token
does not succeed. -/
theorem logout_works (execution : SnapExecution program store history threads machine)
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
  obtain ⟨wf, -, produces⟩ := program_correct execution
  rw [order] at wf produces
  exact Docs.no_get_after_logout_onWire produces wf asked isLogout succeeded isGet sameToken

end executions

end github_com.iasakura.wandler.cmd.docssnap

end Perennial
