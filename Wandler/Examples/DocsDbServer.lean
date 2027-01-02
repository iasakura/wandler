/-
The program `cmd/docsdb/main.go`, which serves the document application with its data in a
database. The last section has theorems about its executions, which the operational semantics of Go
defines (`DbCrashExecution`, Wandler/Kv/Adequacy.lean): the program may crash and start again, any
number of times. They do not mention Iris, and hold whatever the database `store` holds when the
program first starts. The history is that of all the runs together:

* `program_correct`: the HTTP history is well-formed and in the order of HTTP/1.1, and it is one
  that the model produces. The model is that of `Wandler/Examples/DocsDbModel.lean`, and it starts with
  the accounts, documents, readers and sessions that `store` holds (`DocsDb.stateOf`).
* `program_safe`: no thread panics or gets stuck.
* `content_needs_login`: a response that shows the content of a document leaves only after a
  request with the password of one of its readers arrived.
* `logout_works` and `logout_all_works`: after a logout, a GET request with the token does not succeed,
  also if the server has crashed and started again in between.
* `change_works`: after a change of the password, a login with the one from before does not succeed, unless it fits the
  same text as a later one.

`go.Semantics` and `Assumptions`, which they take as hypotheses, are Perennial's model of Go and the
translation of the program.
-/
module

public import Wandler.Kv.Adequacy
public import Wandler.Examples.DocsDbProof
public import Wandler.Examples.DocsDbHistory
public import Wandler.Proof.KvServe
public import Wandler.GeneratedProof.github_com.iasakura.wandler.cmd.docsdb

@[expose] public section

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.iasakura.wandler.cmd.docsdb

/-- What the program implements when it starts with the database `store`: a cookie that is also for HTTP, and sessions
of 12 hours. -/
abbrev docsApp (store : KvStore) : Wandler.App :=
  DocsDb.app false (12 * 60 * 60) (DocsDb.stateOf store)

/-- `docsApp`, with its state in the database. -/
abbrev docsStored (store : KvStore) : StoredApp :=
  examples.docsdb.stored false (12 * 60 * 60) (DocsDb.stateOf store)

section initialization
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt kvExt] [HasExt secretExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.cmd.docsdb.Assumptions]

package_initialization pkg_id.github_com.iasakura.wandler.cmd.docsdb

end initialization

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt kvExt] [HasExt secretExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.cmd.docsdb.Assumptions]

theorem wp_newMux (store : KvStore) (names : AppNames) (stop : GoFunc) (health : Loc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.docsdb ∗ isStop stop ∗
        (docsStored store).inDatabase names }}
      (App (App (Val (@! newMux)) (Val #stop)) (Val #health))
    {{ (m : Loc), RET #m; (docsApp store).serves names m }} := by
  wp_start as ⟨#Hstop, #Hdb⟩
  wp_auto
  wp_apply account.wp_New (W64 43200) false stop (by decide) $$ [$Hstop] as %accounts #Haccounts
  rw [show (43200 : Nat) = 12 * 60 * 60 from rfl]
  wp_apply examples.docsdb.wp_New false (12 * 60 * 60) (DocsDb.stateOf store) names accounts stop
    $$ [$Haccounts $Hstop $Hdb] as %m #Hserves
  iapply HΦ $$ Hserves

theorem wp_main (store : KvStore) (names : AppNames) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.docsdb ∗
        (docsApp store).httpShared names ∗ (docsStored store).inDatabase names }}
      (App (Val (@! main)) (Val #()))
    {{ RET #(); True }} := by
  wp_start as ⟨#Hhttp, #Hdb⟩
  wp_apply secret.wp_Hash as %alice -
  wp_apply secret.wp_Hash as %bob -
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %first -
  wp_auto
  wp_apply (docsStored store).wp_Run names $$ [$Hhttp]
  · iintro !> %stop %health %Ψ !> ⟨#Hstop, -⟩ HΨ
    wp_apply wp_newMux store names stop health $$ [$Hpkg $Hstop $Hdb] HΨ
  iapply HΦ; itrivial

end proof

/-- What Go runs. -/
def program [GooseExts] [GoGlobalContext] : Expr := goProgram initialize' main

/-! ## Every execution of the program -/

section executions
attribute [local instance] dbExts dbExtsSemantics dbExtsInterp dbExts_hasTcp dbExts_hasKv
  dbExts_hasSecret dbExts_hasClock dbExts_hasReflect dbExtsCrashInterp

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics] [Assumptions]
  {store : KvStore} {history : List NetEvent} {threads : List Expr} {machine : CfgState}

/-- Each process that runs the program follows the application. -/
theorem runs (store : KvStore) : (docsStored store).IsRunBy program := by
  intro hG names sameContext
  obtain ⟨G, ⟨Lexts, Llctx, Lheap, Lgs, Lthr, Lcr⟩⟩ := hG
  cases sameContext
  letI hG : HeapGS .hasLC serverGF := ⟨G, ⟨Lexts, Llctx, Lheap, Lgs, Lthr, Lcr⟩⟩
  exact (docsStored store).wp_goProgram names main (by init_table) wp_initialize' (wp_main store names)

theorem program_adequate (execution : DbCrashExecution program store history threads machine) :
    (Wf (httpOf Limits.default history) ∧
      (docsApp store).ProducesOnWire (httpOf Limits.default history)) ∧
      ∀ thread ∈ threads, RealNotStuck thread machine ∧ ¬ UnrecoveredPanic thread :=
  (docsApp store).adequacy_database_crash Limits.default program store DocsDb.Stores (DocsDb.stores_stateOf store) (runs store)
    execution

/-- `program_adequate`, for the parts of responses. Whatever a client has of a response, also of one
that a crash or a lost connection cut off, is the beginning of a response that the model could have
given when the last of it left. -/
theorem program_parts (execution : DbCrashExecution program store history threads machine) :
    PartsFit (docsApp store).ProducesOnWire (streamOf Limits.default history) :=
  (docsApp store).adequacy_database_crash_parts Limits.default program store DocsDb.Stores (DocsDb.stores_stateOf store) (runs store)
    execution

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
    (noSessions : ∀ digest : Account.Text, store !! (ascii "sessions", digest) = none)
    {before after : List Event} {requestId : ReqId} {response : Response}
    (produces : (docsApp store).ProducesOnWire (before ++ .resp requestId response :: after))
    (notFixed : response.body ∉ DocsDb.fixedBodies) (notRefused : ∀ why, response ≠ .refusal why)
    (notHead : response.body = [] → ∀ request : Wandler.Request,
      .req requestId request ∈ before → request.method ≠ ascii "HEAD") :
    ∃ doc : DocsDb.DocName, response.body = (store !! (ascii "contents", doc)).getD [] ∧
      ∃ (loginId : ReqId) (login : Wandler.Request) (user : Account.UserName)
        (text : Account.Text),
        (store !! (ascii "readers/" ++ doc, user)).isSome ∧
        DocsDb.TextAfter (store !! (ascii "passwords", user)) user before text ∧
        Secret.fits text login.body = true ∧
        .req loginId login ∈ before ∧
        login.method = ascii "POST" ∧ login.pathSegments = some [ascii "login", user] := by
  obtain ⟨doc, content, loginId, login, user, text, reader, hasText, fits, arrived, post, path⟩ :=
    DocsDb.document_needs_login (DocsDb.noSessions_stateOf noSessions) produces notFixed notRefused notHead
  have stores := DocsDb.stores_stateOf store
  exact ⟨doc, content.trans (stores.content doc), loginId, login, user, text, (stores.reader doc user).1 reader,
    stores.accounts.text user ▸ hasText, fits, arrived, post, path⟩

/-- Before a response shows the content of a document, a request arrived that logs in, with the right password, a
user whom the database named as a reader of the document. The right password fits the text that the database had for
the user at the start, or the one of a later change of the password (`DocsDb.TextAfter`). The database had no session
when the program first started. The response to a `HEAD` request shows nothing: it has no body. -/
theorem content_needs_login (execution : DbCrashExecution program store history threads machine)
    (noSessions : ∀ digest : Account.Text, store !! (ascii "sessions", digest) = none)
    {before after : List Event} {requestId : ReqId} {response : Response}
    (sent : httpOf Limits.default history = before ++ .resp requestId response :: after)
    (notFixed : response.body ∉ DocsDb.fixedBodies) (notRefused : ∀ why, response ≠ .refusal why)
    (notHead : response.body = [] → ∀ request : Wandler.Request,
      .req requestId request ∈ before → request.method ≠ ascii "HEAD") :
    ∃ doc : DocsDb.DocName, response.body = (store !! (ascii "contents", doc)).getD [] ∧
      ∃ (loginId : ReqId) (login : Wandler.Request) (user : Account.UserName)
        (text : Account.Text),
        (store !! (ascii "readers/" ++ doc, user)).isSome ∧
        DocsDb.TextAfter (store !! (ascii "passwords", user)) user before text ∧
        Secret.fits text login.body = true ∧
        .req loginId login ∈ before ∧
        login.method = ascii "POST" ∧ login.pathSegments = some [ascii "login", user] := by
  obtain ⟨⟨_, produces⟩, -⟩ := program_adequate execution
  rw [sent] at produces
  exact content_needs_login_of_produces noSessions produces notFixed notRefused notHead

/-- `content_needs_login` asks nothing more of a client that sends no `HEAD` request: then it holds
of every response, with or without a body. -/
theorem content_needs_login_of_no_head
    (execution : DbCrashExecution program store history threads machine)
    (noHead : ∀ (i : ReqId) (request : Wandler.Request),
      .req i request ∈ httpOf Limits.default history → request.method ≠ ascii "HEAD")
    (noSessions : ∀ digest : Account.Text, store !! (ascii "sessions", digest) = none)
    {before after : List Event} {requestId : ReqId} {response : Response}
    (sent : httpOf Limits.default history = before ++ .resp requestId response :: after)
    (notFixed : response.body ∉ DocsDb.fixedBodies) (notRefused : ∀ why, response ≠ .refusal why) :
    ∃ doc : DocsDb.DocName, response.body = (store !! (ascii "contents", doc)).getD [] ∧
      ∃ (loginId : ReqId) (login : Wandler.Request) (user : Account.UserName)
        (text : Account.Text),
        (store !! (ascii "readers/" ++ doc, user)).isSome ∧
        DocsDb.TextAfter (store !! (ascii "passwords", user)) user before text ∧
        Secret.fits text login.body = true ∧
        .req loginId login ∈ before ∧
        login.method = ascii "POST" ∧ login.pathSegments = some [ascii "login", user] :=
  content_needs_login execution noSessions sent notFixed notRefused fun _ request arrived =>
    noHead _ request (by rw [sent]; exact List.mem_append_left _ arrived)

omit [GoGlobalContext] lctx sem [Assumptions] in
/-- `content_needs_login_shown`, of any history with parts that the model explains for the database
`store`. -/
theorem content_needs_login_of_parts
    (noSessions : ∀ digest : Account.Text, store !! (ascii "sessions", digest) = none)
    {stream before after : List StreamEvent} {requestId : ReqId} {now : Bytes}
    (fits : PartsFit (docsApp store).ProducesOnWire stream)
    (sent : stream = before ++ .data requestId now :: after)
    (notFixed : ∀ fixed ∈ DocsDb.fixedBodies, ¬ shownOf before requestId ++ now <+: fixed)
    (notRefused : ∀ why, ¬ shownOf before requestId ++ now <+: (Response.refusal why).body) :
    ∃ doc : DocsDb.DocName,
      shownOf before requestId ++ now <+: (store !! (ascii "contents", doc)).getD [] ∧
      ∃ (loginId : ReqId) (login : Wandler.Request) (user : Account.UserName)
        (text : Account.Text),
        (store !! (ascii "readers/" ++ doc, user)).isSome ∧
        DocsDb.TextAfter (store !! (ascii "passwords", user)) user (wholeOf before) text ∧
        Secret.fits text login.body = true ∧
        .req loginId login ∈ wholeOf before ∧
        login.method = ascii "POST" ∧ login.pathSegments = some [ascii "login", user] := by
  obtain ⟨doc, content, loginId, login, user, text, reader, hasText, isPassword, arrived, post, path⟩ :=
    DocsDb.document_needs_login_shown (DocsDb.noSessions_stateOf noSessions) fits sent notFixed notRefused
  have stores := DocsDb.stores_stateOf store
  exact ⟨doc, stores.content doc ▸ content, loginId, login, user, text, (stores.reader doc user).1 reader,
    stores.accounts.text user ▸ hasText, isPassword, arrived, post, path⟩

/-- `content_needs_login`, for what a client has of a response, whether or not the response ever
becomes complete: the connection may be lost after any byte, and the server may crash. When the
bytes `now` of a body leave, the client has `shownOf before requestId ++ now` of it. If this is not
the beginning of one of the other bodies that the server sends, it is the beginning of the content
of a document. And before these bytes left, a request arrived that logs in, with the right password, a
user whom the database named as a reader of the document. -/
theorem content_needs_login_shown
    (execution : DbCrashExecution program store history threads machine)
    (noSessions : ∀ digest : Account.Text, store !! (ascii "sessions", digest) = none)
    {before after : List StreamEvent} {requestId : ReqId} {now : Bytes}
    (sent : streamOf Limits.default history = before ++ .data requestId now :: after)
    (notFixed : ∀ fixed ∈ DocsDb.fixedBodies, ¬ shownOf before requestId ++ now <+: fixed)
    (notRefused : ∀ why, ¬ shownOf before requestId ++ now <+: (Response.refusal why).body) :
    ∃ doc : DocsDb.DocName,
      shownOf before requestId ++ now <+: (store !! (ascii "contents", doc)).getD [] ∧
      ∃ (loginId : ReqId) (login : Wandler.Request) (user : Account.UserName)
        (text : Account.Text),
        (store !! (ascii "readers/" ++ doc, user)).isSome ∧
        DocsDb.TextAfter (store !! (ascii "passwords", user)) user (wholeOf before) text ∧
        Secret.fits text login.body = true ∧
        .req loginId login ∈ wholeOf before ∧
        login.method = ascii "POST" ∧ login.pathSegments = some [ascii "login", user] :=
  content_needs_login_of_parts noSessions (program_parts execution) sent notFixed notRefused

omit [GoGlobalContext] lctx sem [Assumptions] in
theorem no_get_after_logout
    {beforeResponse between afterArrival later : List Event}
    {logoutId getId : ReqId} {logout get : Wandler.Request} {loggedOut response : Response}
    (serves : Wf (httpOf Limits.default history) ∧ (docsApp store).ProducesOnWire (httpOf Limits.default history))
    (order : httpOf Limits.default history = beforeResponse ++ .resp logoutId loggedOut ::
      (between ++
      .req getId get :: (afterArrival ++ .resp getId response :: later)))
    (asked : .req logoutId logout ∈ beforeResponse)
    (isLogout : logout.method = ascii "POST" ∧
      (logout.pathSegments = some [ascii "logout"] ∨ logout.pathSegments = some [ascii "logout-all"]))
    (succeeded : loggedOut.status = 200)
    (isGet : get.method = ascii "GET")
    (sameToken : Account.tokenOf get = Account.tokenOf logout) :
    response.status ≠ 200 := by
  obtain ⟨wf, produces⟩ := serves
  rw [order] at wf produces
  exact DocsDb.no_get_after_logout produces wf ⟨beforeResponse, between, _, _, _, rfl⟩
    (by simp [asked]) (by simp) (by simp) (by simp) isLogout succeeded isGet sameToken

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
    (sameToken : Account.tokenOf get = Account.tokenOf logout) :
    response.status ≠ 200 :=
  no_get_after_logout (program_adequate execution).1 order asked ⟨isLogout.1, .inl isLogout.2⟩ succeeded isGet sameToken

/-- `logout_works`, for the request that ends all sessions of the user. -/
theorem logout_all_works (execution : DbCrashExecution program store history threads machine)
    {beforeResponse between afterArrival later : List Event}
    {logoutId getId : ReqId} {logout get : Wandler.Request} {loggedOut response : Response}
    (order : httpOf Limits.default history = beforeResponse ++ .resp logoutId loggedOut ::
      (between ++
      .req getId get :: (afterArrival ++ .resp getId response :: later)))
    (asked : .req logoutId logout ∈ beforeResponse)
    (isLogout : logout.method = ascii "POST" ∧ logout.pathSegments = some [ascii "logout-all"])
    (succeeded : loggedOut.status = 200)
    (isGet : get.method = ascii "GET")
    (sameToken : Account.tokenOf get = Account.tokenOf logout) :
    response.status ≠ 200 :=
  no_get_after_logout (program_adequate execution).1 order asked ⟨isLogout.1, .inr isLogout.2⟩ succeeded isGet sameToken

/-- Once the response to a change of the password has left, a login as this user that arrives later, in the same run or
in a later one, succeeds only with a password that fits a text which the new password fits too, or that of another
request for a change. So the password from before is of no use, unless one text fits both. -/
theorem change_works (execution : DbCrashExecution program store history threads machine)
    {changeId loginId : ReqId} {change login : Wandler.Request} {changed response : Response}
    {user : Account.UserName} {current next : Account.Password}
    (later : ArrivesAfter (httpOf Limits.default history) loginId changeId)
    (asked : .req changeId change ∈ httpOf Limits.default history)
    (told : .resp changeId changed ∈ httpOf Limits.default history)
    (arrived : .req loginId login ∈ httpOf Limits.default history)
    (answered : .resp loginId response ∈ httpOf Limits.default history)
    (isChange : DocsDb.AsksChange change user current next) (succeeded : changed.status = 200)
    (isLogin : login.method = ascii "POST" ∧ login.pathSegments = some [ascii "login", user])
    (ok : response.status = 200) :
    ∃ (last : Account.Password) (text : Account.Text),
      Secret.fits text last = true ∧ Secret.fits text login.body = true ∧
      (last = next ∨ ∃ (requestId : ReqId) (request : Wandler.Request) (former : Account.Password),
        .req requestId request ∈ httpOf Limits.default history ∧ DocsDb.AsksChange request user former last) :=
  DocsDb.login_after_change (program_adequate execution).1.2 (program_adequate execution).1.1 later asked told arrived answered
    isChange succeeded isLogin ok

end executions

end github_com.iasakura.wandler.cmd.docsdb

end Perennial
