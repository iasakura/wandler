/-
The program `cmd/docstls/main.go`: the application of `cmd/docs`, for clients that speak HTTP/1.1 or
HTTP/2 inside TLS. It calls `tcp.ListenTLS` and `ServeAll`. Its settings and its model are those of
`cmd/docs` (`settings` and `docsApp`, Wandler/Examples/DocsServer.lean).

The last section has theorems about its executions, which the operational semantics of Go defines
(`Execution`, Wandler/App/Adequacy.lean). They do not mention Iris. The HTTP history is
`historyOf`, which reads each connection in the version that its client speaks
(Wandler/Http/Versions.lean), from the data inside TLS:

* `program_correct`: the HTTP history is well-formed, and it is one that the model `docsApp`
  produces.
* `program_safe`: no thread panics or gets stuck.
* `plan_needs_alice`: a response whose body is the document leaves only after a request with
  Alice's password arrived.
* `logout_works`: after a logout, a GET request with the token does not succeed.

That only the client and the server can read the password, the token and the document is not among
them: the model of `tcp.ListenTLS` does not say it.
-/
module

public import Perennial.Proof.sync.Link
public import Wandler.App.ServerAll
public import Wandler.Examples.DocsServer
public import Wandler.Proof.Init
public import Wandler.Proof.ServeAll
public import Wandler.GeneratedProof.github_com.iasakura.wandler.cmd.docstls

@[expose] public section

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.iasakura.wandler.cmd.docstls

open cmd.docs (settings docsApp represents_initial)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.cmd.docstls.Assumptions]

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.github_com.iasakura.wandler.cmd.docstls :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.github_com.iasakura.wandler.cmd.docstls :=
  build_get_is_pkg_init_wf

/-! ## Tokens -/

omit [HasExt tcpExt] in
theorem wp_random :
    {{ (True : IProp GF) }} (App (Val (@! random)) (Val #()))
    {{ (n : w64), RET #n; True }} := by
  wp_start
  wp_apply wp_ArbitraryInt as %n
  iapply HΦ

omit [HasExt tcpExt] in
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
  · obtain ⟨digit, Hdigit, Hslice⟩ := cmd.docs.digit_slice (k := n % W64 16)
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

omit [HasExt tcpExt] in
theorem newToken_isTokenSource :
    ⊢ examples.docs.isTokenSource (GF := GF) (functions newToken []) := by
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

omit [HasExt tcpExt] in
theorem wp_fail (message : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! fail)) (Val #message)) {{ RET #(); True }} := by
  wp_start
  iapply HΦ; itrivial

omit [HasExt tcpExt] in
theorem wp_waitForSignal :
    {{ (True : IProp GF) }} (App (Val (@! waitForSignal)) (Val #())) {{ RET #(); True }} := by
  wp_start
  iapply HΦ; itrivial

theorem wp_main (names : AppNames) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.docstls ∗
        httpInvAll Limits.default (Contract.ofApp docsApp names).onWire ∗
        docsApp.isApp names ∗
        docsApp.modelState names settings.initial }}
      (App (Val (@! main)) (Val #()))
    {{ RET #(); True }} := by
  haveI := examples.docs.access_intoValInj GF
  wp_start as ⟨#Hhttp, #Happ, Hstate⟩
  wp_apply wandler.wp_ListenTLS as %l %ok _
  cases ok
  · wp_auto
    wp_apply wp_fail
    iapply HΦ; itrivial
  wp_auto
  ipersist l
  wp_apply (wp_map_make1 (K := GoString) (V := GoString)) with %passwordsMap Hpasswords
  wp_apply wp_mapInsert $$ Hpasswords with Hpasswords
  wp_apply wp_mapInsert $$ Hpasswords with Hpasswords
  wp_apply (wp_map_make1 (K := GoString) (V := GoString)) with %contentsMap Hcontents
  wp_apply wp_mapInsert $$ Hcontents with Hcontents
  wp_apply (wp_map_make1 (K := examples.docs.Access) (V := Bool)) with %readersMap Hreaders
  wp_apply wp_mapInsert $$ Hreaders with Hreaders
  wp_apply wp_fork
  · wp_apply wp_waitForSignal
    wp_apply wandler.wp_CloseListener
    ipureintro; simp
  wp_apply examples.docs.wp_New settings names (functions newToken []) passwordsMap contentsMap
    readersMap _ _ _ represents_initial $$ [Hpasswords Hcontents Hreaders Hstate] as %s #Hserver
  · iframe # ∗
    iapply newToken_isTokenSource
  wp_apply wandler.wp_ServeAll (Contract.ofApp docsApp names) l
    (interface.mk (go.PointerType examples.docs.Server.ty) #s) _ $$ []
  · rw [limitsOf_zero]
    ihave #Hlog := isLog_nil
    iframe #
    rw [show (Contract.ofApp docsApp names : Contract GF) =
      Docs.docContract settings Docs.docProcedure names from rfl]
    iapply examples.docs.isServer_isHandler settings names s $$ [] Hserver
    iPkgInit
  iapply HΦ; itrivial

/-! ## The whole program: the packages, then `main` -/

theorem examples_docs_initialize' (table : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.github_com.iasakura.wandler.examples.docs table) :
    {{ ownInitializing table }}
      (App (Val examples.docs.initialize') (Val #()))
    {{ RET #(); ownInitializing table ∗
        isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.docs }} := by
  wp_start as Hown
  iapply wp_package_init (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  wp_apply input.wp_initialize' _ Hinit.2.2.2.1 $$ Hown as ⟨Hown, #Hinput⟩
  wp_apply wandler.wp_initialize' _ Hinit.2.2.1 $$ Hown as ⟨Hown, #Hwandler⟩
  wp_apply sync.wp_initialize' _ Hinit.2.1 $$ Hown as ⟨Hown, #Hsync⟩
  iframe Hown
  is_pkg_init_finish

theorem wp_initialize' (table : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.github_com.iasakura.wandler.cmd.docstls table) :
    {{ ownInitializing table }}
      (App (Val initialize') (Val #()))
    {{ RET #(); ownInitializing table ∗
        isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.docstls }} := by
  wp_start as Hown
  iapply wp_package_init (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  wp_apply wandler.tcp.wp_initialize' _ Hinit.2.2.2.1 $$ Hown as ⟨Hown, #Htcp⟩
  wp_apply examples_docs_initialize' _ Hinit.2.2.1 $$ Hown as ⟨Hown, #Hdocs⟩
  wp_apply wandler.wp_initialize' _ Hinit.2.1 $$ Hown as ⟨Hown, #Hwandler⟩
  iframe Hown
  is_pkg_init_finish

/-- What each package has after its initialization. -/
def table (package : GoString) : IProp GF :=
  if package = pkg_id.github_com.iasakura.wandler.cmd.docstls then
    isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.cmd.docstls
  else if package = pkg_id.github_com.iasakura.wandler.examples.docs then
    isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.docs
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
    GetIsPkgInitProp pkg_id.github_com.iasakura.wandler.cmd.docstls (table (GF := GF)) := by
  have h1 : table (GF := GF) pkg_id.github_com.iasakura.wandler.cmd.docstls = isPkgInit _ := rfl
  have h2 : table (GF := GF) pkg_id.github_com.iasakura.wandler.examples.docs = isPkgInit _ := rfl
  have h3 : table (GF := GF) pkg_id.github_com.iasakura.wandler = isPkgInit _ := rfl
  have hinput : table (GF := GF) pkg_id.github_com.iasakura.wandler.input = isPkgInit _ := rfl
  have h4 : table (GF := GF) pkg_id.github_com.iasakura.wandler.tcp = isPkgInit _ := rfl
  have hpack : table (GF := GF) pkg_id.github_com.iasakura.wandler.hpack = isPkgInit _ := rfl
  have h2 : table (GF := GF) pkg_id.github_com.iasakura.wandler.h2 = isPkgInit _ := rfl
  have h5 : table (GF := GF) pkg_id.sync = isPkgInit _ := rfl
  have h6 : table (GF := GF) pkg_id.sync.atomic = isPkgInit _ := rfl
  have h7 : table (GF := GF) pkg_id.internal.gomodel = isPkgInit _ := rfl
  have h8 : table (GF := GF) pkg_id.internal.race = isPkgInit _ := rfl
  have h9 : table (GF := GF) pkg_id.internal.sync = isPkgInit _ := rfl
  have h10 : table (GF := GF) pkg_id.internal.synctest = isPkgInit _ := rfl
  have h11 : table (GF := GF) pkg_id.unsafe = isPkgInit _ := rfl
  repeat' first | exact trivial | assumption | refine ⟨?_, ?_⟩

/-- What Go runs. -/
def program : Expr :=
  Seq (App (Val initialize') (Val #()))
    (App (App (Val (GoInstruction (FuncResolve main []))) (Val #())) (Val #()))

theorem wp_program (names : AppNames) :
    ⊢@{IProp GF} httpInvAll Limits.default (Contract.ofApp docsApp names).onWire -∗
      docsApp.isApp names -∗
      docsApp.modelState names settings.initial -∗ ownGoState ∅ -∗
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
      docsApp.ProducesOnWire (historyOf Limits.default H2.hpack history)) ∧
      ∀ thread ∈ threads, RealNotStuck thread machine ∧ ¬ UnrecoveredPanic thread := by
  refine docsApp.adequacy_all Limits.default program (fun {hG} names sameContext => ?_) execution
  obtain ⟨G, ⟨Lexts, Llctx, Lheap, Lgs, Lthr, Lcr⟩⟩ := hG
  cases sameContext
  letI hG : HeapGS .hasLC serverGF := ⟨G, ⟨Lexts, Llctx, Lheap, Lgs, Lthr, Lcr⟩⟩
  exact wp_program names

/-- What clients see is what the framework promises to every application (`Wf`) and what the model
allows (`App.ProducesOnWire`). The responses need not be in the order of the requests, as they are
in HTTP/1.1 (`InOrder`): in HTTP/2 they may leave in any order. -/
theorem program_correct (execution : Execution program history threads machine) :
    Wf (historyOf Limits.default H2.hpack history) ∧
      docsApp.ProducesOnWire (historyOf Limits.default H2.hpack history) :=
  (program_adequate execution).1

theorem program_safe (execution : Execution program history threads machine) :
    ∀ thread ∈ threads, RealNotStuck thread machine ∧ ¬ UnrecoveredPanic thread :=
  (program_adequate execution).2

/-- Before a response shows the document, a request with Alice's password arrived. -/
theorem plan_needs_alice (execution : Execution program history threads machine)
    {before after : List Event} {requestId : ReqId} {response : Response}
    (sent : historyOf Limits.default H2.hpack history =
      before ++ .resp requestId response :: after)
    (shown : response.body = ascii "The plan is secret.\n") :
    ∃ (loginId : ReqId) (login : Wandler.Request), .req loginId login ∈ before ∧
      login.method = ascii "POST" ∧
      login.pathSegments = some [ascii "login", ascii "alice"] ∧
      login.body = ascii "a-secret" := by
  obtain ⟨⟨_, produces⟩, -⟩ := program_adequate execution
  rw [sent] at produces
  obtain ⟨doc, content, i, login, user, password, reader, right, arrived, asks⟩ :=
    Docs.document_needs_login_onWire rfl rfl (fun token user h => by
        simp [settings, Docs.DocState.tokenStatus] at h) produces
      (by rw [shown]; decide)
      (fun why h => absurd (shown.symm.trans (congrArg _ h)) (by cases why <;> decide))
      (fun h => absurd (shown.symm.trans h) (by decide))
  obtain ⟨post, path, body⟩ := Docs.loginOf_some asks
  -- the only document with this content is "plan", and only Alice may read it
  obtain rfl : user = ascii "alice" := by
    rw [Docs.DocState.readersOf, settings, GMap.lookup_insert_eq_iff] at reader
    split at reader
    · exact List.mem_singleton.1 reader
    · simp at reader
  cases right
  exact ⟨i, login, arrived, post, path, body⟩

/-- Once the response to a logout has left, a GET request that arrives later with the same token
does not succeed. -/
theorem logout_works (execution : Execution program history threads machine)
    {beforeResponse between afterArrival later : List Event}
    {logoutId getId : ReqId} {logout get : Wandler.Request} {loggedOut response : Response}
    (order : historyOf Limits.default H2.hpack history =
      beforeResponse ++ .resp logoutId loggedOut ::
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

end github_com.iasakura.wandler.cmd.docstls

end Perennial
