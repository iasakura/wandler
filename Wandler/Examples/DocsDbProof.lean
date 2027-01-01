/-
The handlers of examples/docsdb/docsdb.go follow the model of `Wandler/Examples/Docs.lean`.

The server keeps nothing in memory. Nobody owns the state of the model: it is in an invariant with
what the database holds (`App.inDatabase`), and `Docs.Stores` says how the two agree. Each handler
takes its action at the step at which its transaction commits (`wp_transact`), or refuses it. A
transaction that fails takes no action, so the handler may try again.
-/
module

public import Wandler.App.Mux
public import Wandler.Examples.DocsDb
public import Wandler.Examples.DocsProof
public import Wandler.Proof.Kv
public import Wandler.Proof.Retry
public import Wandler.GeneratedProof.github_com.iasakura.wandler.examples.docsdb

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.iasakura.wandler.examples.docsdb

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt kvExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.examples.docsdb.Assumptions]

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.github_com.iasakura.wandler.examples.docsdb :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.github_com.iasakura.wandler.examples.docsdb :=
  build_get_is_pkg_init_wf

/-! ## What a `Server` is -/

variable (settings : Docs.DocSettings) (names : AppNames)

/-- The application that the server follows: that of examples/docs. -/
abbrev app : Wandler.App := Docs.docApp settings Docs.docProcedure

/-- `f()` does not return. -/
def isStop (f : GoFunc) : IProp GF :=
  iprop(□ {{ True }} (App (Val #f) (Val #())) {{ RET #(); False }})

instance isStop_persistent (f : GoFunc) : Persistent (isStop (GF := GF) f) := by
  unfold isStop; infer_instance

/-- The functions of the routes that `New` adds, with what they do in the model. -/
def serverRoutes (s : Loc) : List (Route (GoFunc × RouteProcedure Docs.DocAction Docs.DocResult)) :=
  let method (name : GoString) : GoFunc := methods (go.GoType.PointerType Server.ty) name #s
  List.zipWith (fun f route => route.map (f, ·))
    [method go!"serveLogin", method go!"serveLogout", method go!"serveRead", method go!"serveShare",
      method go!"serveUnshare"]
    Docs.docRoutes

def isServer (s : Loc) : IProp GF :=
  iprop(∃ (server : Server),
    "#Hs" ∷ s ↦□ server ∗
    "#HnewToken" ∷ examples.docs.isTokenSource server.newToken' ∗
    "#Hstop" ∷ isStop server.stop' ∗
    "#Hmux" ∷ wandler.isMux server.mux' ((serverRoutes (GF := GF) s).map (Route.map (·.1))) ∗
    "#Happ" ∷ (app settings).isApp names ∗
    "#Hdb" ∷ (app settings).inDatabase names (Docs.Stores settings))

instance isServer_persistent (s : Loc) : Persistent (isServer (GF := GF) settings names s) := by
  unfold isServer named; infer_instance

theorem isServer_db (s : Loc) :
    ⊢ isServer (GF := GF) settings names s -∗
      (app settings).isApp names ∗ (app settings).inDatabase names (Docs.Stores settings) := by
  iintro #Hserver
  unfold isServer
  iNamed Hserver
  iframe #

theorem isServer_newToken (s : Loc) :
    ⊢ isServer (GF := GF) settings names s -∗
      ∃ server : Server, s ↦□ server ∗ examples.docs.isTokenSource server.newToken' := by
  iintro #Hserver
  unfold isServer
  iNamed Hserver
  iexists server
  iframe #

theorem isServer_stop (s : Loc) :
    ⊢ isServer (GF := GF) settings names s -∗
      ∃ server : Server, s ↦□ server ∗ isStop server.stop' := by
  iintro #Hserver
  unfold isServer
  iNamed Hserver
  iexists server
  iframe #

theorem wp_forbid (w : Loc) (v : Response) :
    {{ (ownWriter w v : IProp GF) }} (App (Val (@! forbid)) (Val #w))
    {{ RET #(); ownWriter w { v with status := 403, body := v.body ++ ascii "Forbidden\n" } }} := by
  wp_start as Hw
  wp_auto
  wp_apply wp_ResponseWriter_WriteHeader w v 403 (by omega) $$ [$Hw] as Hw
  wp_apply wp_ResponseWriter_Write $$ [$Hw] as Hw
  rw [show ascii "Forbidden\n" = go!"Forbidden\n" from rfl]
  iapply HΦ $$ Hw

/-- An action that the server refuses without a transaction is denied. -/
theorem deny (s : Loc) (requestId : ReqId) (action : Docs.DocAction)
    (next : Docs.DocResult → Procedure Docs.DocAction Docs.DocResult)
    (denies : next .denied = .respond Docs.forbidden) :
    ⊢ isServer (GF := GF) settings names s -∗
      (app settings).remaining names requestId (.perform action next) ={⊤}=∗
      (app settings).remaining names requestId (.respond Docs.forbidden) := by
  iintro #Hserver Hleft
  unfold isServer
  iNamed Hserver
  rw [← denies]
  iapply (app settings).refuse names (Docs.Stores settings) requestId action next .denied
    (fun _ => .denied) $$ Hdb Happ Hleft

/-- `transact` takes the action `action` at the step at which a transaction that `f` has built
commits, or denies it. It does not return when the database cannot say which: the transaction is then
in doubt, and the action is taken if the database commits it later. Each run of `f` begins with `before`
and a new transaction, and if it returns true, the transaction is the action, with some result, and
`f` has found out `after result`. -/
theorem wp_transact (s : Loc) (requestId : ReqId) (action : Docs.DocAction)
    (next : Docs.DocResult → Procedure Docs.DocAction Docs.DocResult)
    (denies : next .denied = .respond Docs.forbidden) (f : GoFunc) (before : IProp GF)
    (after : Docs.DocResult → IProp GF)
    (again : ∀ result : Docs.DocResult, after result ⊢ before) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.docsdb ∗
        isServer settings names s ∗
        (app settings).remaining names requestId (.perform action next) ∗ before ∗
        □ (∀ t : w64, {{ before ∗ kvTxn t {} }} (App (Val #f) (Val #t))
          {{ (ok : Bool) (txn : KvTxn), RET #ok; kvTxn t txn ∗
            if ok then ∃ result : Docs.DocResult,
              ⌜(app settings).Commits (Docs.Stores settings) txn action result⌝ ∗ after result
            else before }}) }}
      (App (Val (s @!! go.GoType.PointerType Server.ty @!! go!"transact")) (Val #f))
    {{ (committed : Bool), RET #committed;
        if committed then ∃ result : Docs.DocResult,
          (app settings).remaining names requestId (next result) ∗ after result
        else (app settings).remaining names requestId (.respond Docs.forbidden) }} := by
  wp_start as ⟨#Hserver, Hleft, Hbefore, #Hf⟩
  icases isServer_db settings names s $$ Hserver with ⟨#Happ, #Hdb⟩
  icases isServer_stop settings names s $$ Hserver with ⟨%server, #Hs, #Hstop⟩
  ihave #Hfields := Hs
  iStructNamed Hfields
  wp_auto
  wp_apply kv.retry.wp_Do (app settings) names (Docs.Stores settings) requestId action next _ f
    before after again $$ [$Hdb $Happ $Hleft $Hbefore $Hf] as %outcome Hout
  have notUnknown : decide (kvCommitted = W64 2) = false ∧ decide (kvFailed = W64 2) = false ∧
      decide (retryRefused = W64 2) = false ∧ decide (kvUnknown = W64 2) = true := by decide
  icases Hout with (⟨%Hc, Hout⟩ | ⟨%Hf, Hleft, -⟩ | %Hu)
  · subst Hc
    rw [notUnknown.1]
    wp_auto
    iapply HΦ $$ %true
    simp only [↓reduceIte]
    iexact Hout
  · imod deny settings names s requestId action next denies $$ Hserver Hleft with Hleft
    rcases Hf with rfl | rfl
    · rw [notUnknown.2.1]
      wp_auto
      iapply HΦ $$ %false
      simp only [Bool.false_eq_true, ↓reduceIte]
      iexact Hleft
    · rw [notUnknown.2.2.1]
      wp_auto
      iapply HΦ $$ %false
      simp only [Bool.false_eq_true, ↓reduceIte]
      iexact Hleft
  · subst Hu
    rw [notUnknown.2.2.2]
    wp_auto
    unfold isStop
    wp_apply Hstop as %Hfalse
    exact Hfalse.elim

/-! ## The handlers -/

omit [HasExt tcpExt] [HasExt kvExt] package_sem in
/-- `value[1:]`. -/
theorem slice_from_one {value : GoString} {e : Expr} (h : value.length < 2 ^ 63)
    (ne : value ≠ []) :
    (if 0 ≤ sint.Z (W64 1) ∧ sint.Z (W64 1) ≤ sint.Z (W64 (value.length : Int)) ∧
        sint.Z (W64 (value.length : Int)) ≤ (value.length : Int) then
      Val #(List.take (sint.nat (W64 (value.length : Int)) - 1) (List.drop 1 value))
      else e) = Val #(value.drop 1) := by
  have hs : sint.Z (W64 (value.length : Int)) = (value.length : Int) := by word
  have h1 : sint.Z (W64 1) = 1 := by word
  have hpos : 1 ≤ value.length := by cases value <;> simp_all
  rw [ite_eq_left (by omega), show sint.nat (W64 (value.length : Int)) = value.length by word,
    List.take_of_length_le (by simp)]

/-- What `mayRead` has read when it says yes: in a database where that is current, the token has a
valid session, and the table of the document names its user. -/
def Allowed (txn : KvTxn) (token doc : GoString) : Prop :=
  ∀ store : KvStore, txn.Current store → ∃ (first : Byte) (user : GoString),
    store !! (ascii "sessions", token) = some (first :: user) ∧
    (store !! (ascii "readers/" ++ doc, user)).isSome

theorem wp_mayRead (t : w64) (token doc : GoString) :
    {{ (app settings).inDatabase (GF := GF) names (Docs.Stores settings) ∗
        (app settings).isApp names ∗ kvTxn t {} }}
      (App (App (App (Val (@! mayRead)) (Val #t)) (Val #token)) (Val #doc))
    {{ (allowed : Bool) (txn : KvTxn), RET #allowed; kvTxn t txn ∗
        ⌜txn.writes = [] ∧ (allowed = true → Allowed txn token doc)⌝ }} := by
  wp_start as ⟨#Hdb, #Happ, Ht⟩
  wp_auto
  wp_apply kv.wp_Get (app settings) names (Docs.Stores settings) $$ [$Hdb $Happ $Ht] as %session Ht
  cases Hsession : session.join with
  | none =>
    simp only [Option.isSome_none, Option.getD_none]
    wp_auto
    iapply HΦ $$ %false %_
    iframe Ht
    ipureintro; exact ⟨rfl, fun h => nomatch h⟩
  | some value =>
    simp only [Option.isSome_some, Option.getD_some]
    wp_auto
    by_cases Hempty : value = []
    · rw [decide_true_of Hempty]
      wp_auto
      iapply HΦ $$ %false %_
      iframe Ht
      ipureintro; exact ⟨rfl, fun h => nomatch h⟩
    rw [decide_false_of Hempty]
    wp_auto
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hlen
    rw [slice_from_one Hlen Hempty]
    wp_auto
    wp_apply kv.wp_Get (app settings) names (Docs.Stores settings) $$ [$Hdb $Happ $Ht] as %reader Ht
    iapply HΦ $$ %reader.join.isSome %_
    iframe Ht
    ipureintro
    refine ⟨rfl, fun isReader store current => ?_⟩
    simp only [KvTxn.current_read, KvTxn.current_empty, _root_.true_and] at current
    obtain ⟨rfl, rfl⟩ := current
    obtain ⟨first, user, rfl⟩ : ∃ first user, value = first :: user := by
      cases value with
      | nil => exact absurd rfl Hempty
      | cons first user => exact ⟨first, user, rfl⟩
    exact ⟨first, user, Hsession, isReader⟩

/-- `call` answers the request `requestId` on `w` as `procedure` says. -/
abbrev Answers (s w : Loc) (procedure : Procedure Docs.DocAction Docs.DocResult) (call : Expr) :
    Prop :=
  ∀ requestId : ReqId,
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.docsdb ∗
        isServer settings names s ∗ ownWriter w .initial ∗
        (app settings).remaining names requestId procedure }}
      call
    {{ (response : Response), RET #(); ownWriter w response ∗ ⌜response.Valid⌝ ∗
        (app settings).remaining names requestId (.respond response) }}

theorem wp_read (s w : Loc) (token doc : GoString) :
    Answers (GF := GF) settings names s w (Docs.readProcedure token doc)
      (App (App (App (Val (s @!! go.GoType.PointerType Server.ty @!! go!"read")) (Val #w))
        (Val #token)) (Val #doc)) := by
  intro requestId
  wp_start as ⟨#Hserver, Hw, Hleft⟩
  unfold Docs.readProcedure
  icases isServer_db settings names s $$ Hserver with ⟨#Happ, #Hdb⟩
  wp_auto
  ipersist doc
  ipersist token
  ihave Hcontent : (∃ content : GoString, content_ptr ↦ content : IProp GF) $$ [content]
  · iexists _
    iframe
  wp_apply wp_transact settings names s requestId (.read token doc) _ rfl _
    iprop(∃ content : GoString, content_ptr ↦ content)
    (fun result => iprop(∃ content : GoString, content_ptr ↦ content ∗ ⌜result = .content content⌝))
    (fun result => by iintro ⟨%content, content, -⟩; iexists content; iframe)
    $$ [$Hpkg $Hserver $Hleft $Hcontent] as %committed Hout
  · iintro !> %t %Ψ !> ⟨⟨%before, content⟩, Ht⟩ HΨ
    rw [← recv_eq_func_mk BAnon (BNamed "t")]
    wp_call
    wp_auto
    wp_apply wp_mayRead settings names $$ [$Hdb $Happ $Ht]
      as %allowed %txn ⟨Ht, %Hwrites, %Hallowed⟩
    cases allowed with
    | false =>
      wp_auto
      iapply HΨ $$ %false %txn
      iframe Ht
      simp only [Bool.false_eq_true, ↓reduceIte]
      iexists _
      iframe
    | true =>
      wp_auto
      wp_apply kv.wp_Get (app settings) names (Docs.Stores settings) $$ [$Hdb $Happ $Ht]
        as %content Ht
      have commits : (app settings).Commits (Docs.Stores settings)
          (txn.read (go!"contents", doc) content) (.read token doc)
          (.content (content.join.getD [])) := by
        intro store state stores current
        rw [KvTxn.current_read] at current
        obtain ⟨current, rfl⟩ := current
        obtain ⟨first, user, session, reader⟩ := Hallowed rfl store current
        refine ⟨state, ?_,
          by rw [KvTxn.apply_read, KvTxn.apply_of_writes_nil Hwrites]; exact stores⟩
        have content := stores.content doc
        rw [show ascii "contents" = go!"contents" from rfl] at content
        rw [Option.join_some, ← content]
        exact .read (stores.mayRead session reader)
      iapply HΨ $$ %true %_
      iframe Ht
      simp only [↓reduceIte]
      iexists _
      isplitr
      · ipureintro; exact commits
      iexists _
      iframe content
      ipureintro; rfl
  cases committed with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    wp_auto
    wp_apply wp_forbid $$ [$Hw] as Hw
    iapply HΦ $$ %Docs.forbidden
    iframe
    ipureintro; decide
  | true =>
    simp only [↓reduceIte]
    icases Hout with ⟨%result, Hleft, %content, content, %Hresult⟩
    subst Hresult
    wp_auto
    wp_apply wp_ResponseWriter_Write $$ [$Hw] as Hw
    iapply HΦ $$ %({ status := 200, body := content } : Response)
    iframe
    ipureintro
    exact ⟨by simp [Response.noBody], fun _ h => nomatch h⟩

theorem wp_logout (s w : Loc) (token : GoString) :
    Answers (GF := GF) settings names s w (Docs.logoutProcedure token)
      (App (App (Val (s @!! go.GoType.PointerType Server.ty @!! go!"logout")) (Val #w))
        (Val #token)) := by
  intro requestId
  wp_start as ⟨#Hserver, Hw, Hleft⟩
  unfold Docs.logoutProcedure
  icases isServer_db settings names s $$ Hserver with ⟨#Happ, #Hdb⟩
  wp_auto
  ipersist token
  wp_apply wp_transact settings names s requestId (.logout token) _ rfl _ iprop(True)
    (fun result => iprop(⌜result = .done⌝)) (fun _ => by iintro -; itrivial)
    $$ [$Hpkg $Hserver $Hleft] as %committed Hout
  · isplitl []
    · itrivial
    iintro !> %t %Ψ !> ⟨-, Ht⟩ HΨ
    rw [← recv_eq_func_mk BAnon (BNamed "t")]
    wp_call
    wp_auto
    wp_apply kv.wp_Get (app settings) names (Docs.Stores settings) $$ [$Hdb $Happ $Ht]
      as %session Ht
    cases Hsession : session.join with
    | none =>
      simp only [Option.isSome_none, Option.getD_none]
      wp_auto
      iapply HΨ $$ %false %_
      iframe Ht
      simp only [Bool.false_eq_true, ↓reduceIte]
      itrivial
    | some value =>
      simp only [Option.isSome_some, Option.getD_some]
      wp_auto
      by_cases Hempty : value = []
      · rw [decide_true_of Hempty]
        wp_auto
        iapply HΨ $$ %false %_
        iframe Ht
        simp only [Bool.false_eq_true, ↓reduceIte]
        itrivial
      rw [decide_false_of Hempty]
      wp_auto
      wp_apply kv.wp_Put $$ [$Ht] as Ht
      have commits : (app settings).Commits (Docs.Stores settings)
          ((({} : KvTxn).read (go!"sessions", token) session).write (go!"sessions", token)
            (some (go!""))) (.logout token) .done := by
        intro store state stores current
        simp only [KvTxn.current_write, KvTxn.current_read, KvTxn.current_empty,
          _root_.true_and] at current
        subst current
        obtain ⟨first, user, rfl⟩ : ∃ first user, value = first :: user := by
          cases value with
          | nil => exact absurd rfl Hempty
          | cons first user => exact ⟨first, user, rfl⟩
        have valid : state.tokenStatus token = .valid user := by
          rw [stores.token token, show ascii "sessions" = go!"sessions" from rfl,
            show store !! (go!"sessions", token) = some (first :: user) from Hsession]
          rfl
        refine ⟨_, .logout valid, ?_⟩
        rw [KvTxn.apply_put, KvTxn.apply_read, KvTxn.apply_empty]
        exact stores.setSession token []
      iapply HΨ $$ %true %_
      iframe Ht
      simp only [↓reduceIte]
      iexists _
      isplitr
      · ipureintro; exact commits
      ipureintro; rfl
  cases committed with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    wp_auto
    wp_apply wp_forbid $$ [$Hw] as Hw
    iapply HΦ $$ %Docs.forbidden
    iframe
    ipureintro; decide
  | true =>
    simp only [↓reduceIte]
    icases Hout with ⟨%result, Hleft, %Hresult⟩
    subst Hresult
    wp_auto
    wp_apply wp_ResponseWriter_Write $$ [$Hw] as Hw
    iapply HΦ $$ %{ status := 200, body := ascii "Logged out\n" }
    iframe
    ipureintro; decide

theorem wp_share (s w : Loc) (token doc user : GoString) :
    Answers (GF := GF) settings names s w (Docs.shareProcedure token doc user)
      (App (App (App (App (Val (s @!! go.GoType.PointerType Server.ty @!! go!"share")) (Val #w))
        (Val #token)) (Val #doc)) (Val #user)) := by
  intro requestId
  wp_start as ⟨#Hserver, Hw, Hleft⟩
  unfold Docs.shareProcedure
  icases isServer_db settings names s $$ Hserver with ⟨#Happ, #Hdb⟩
  wp_auto
  ipersist doc
  ipersist token
  ipersist user
  wp_apply wp_transact settings names s requestId (.share token doc user) _ rfl _ iprop(True)
    (fun result => iprop(⌜result = .done⌝)) (fun _ => by iintro -; itrivial)
    $$ [$Hpkg $Hserver $Hleft] as %committed Hout
  · isplitl []
    · itrivial
    iintro !> %t %Ψ !> ⟨-, Ht⟩ HΨ
    rw [← recv_eq_func_mk BAnon (BNamed "t")]
    wp_call
    wp_auto
    wp_apply wp_mayRead settings names $$ [$Hdb $Happ $Ht]
      as %allowed %txn ⟨Ht, %Hwrites, %Hallowed⟩
    cases allowed with
    | false =>
      wp_auto
      iapply HΨ $$ %false %txn
      iframe Ht
      simp only [Bool.false_eq_true, ↓reduceIte]
      itrivial
    | true =>
      wp_auto
      wp_apply kv.wp_Put $$ [$Ht] as Ht
      have commits : (app settings).Commits (Docs.Stores settings)
          (txn.write (go!"readers/" ++ doc, user) (some (go!""))) (.share token doc user) .done := by
        intro store state stores current
        obtain ⟨first, reader, session, isReader⟩ := Hallowed rfl store current
        refine ⟨_, .share (stores.mayRead session isReader), ?_⟩
        rw [KvTxn.apply_put, KvTxn.apply_of_writes_nil Hwrites]
        exact stores.share doc user []
      iapply HΨ $$ %true %_
      iframe Ht
      simp only [↓reduceIte]
      iexists _
      isplitr
      · ipureintro; exact commits
      ipureintro; rfl
  cases committed with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    wp_auto
    wp_apply wp_forbid $$ [$Hw] as Hw
    iapply HΦ $$ %Docs.forbidden
    iframe
    ipureintro; decide
  | true =>
    simp only [↓reduceIte]
    icases Hout with ⟨%result, Hleft, %Hresult⟩
    subst Hresult
    wp_auto
    wp_apply wp_ResponseWriter_Write $$ [$Hw] as Hw
    iapply HΦ $$ %{ status := 200, body := ascii "Shared\n" }
    iframe
    ipureintro; decide

theorem wp_unshare (s w : Loc) (token doc user : GoString) :
    Answers (GF := GF) settings names s w (Docs.unshareProcedure token doc user)
      (App (App (App (App (Val (s @!! go.GoType.PointerType Server.ty @!! go!"unshare")) (Val #w))
        (Val #token)) (Val #doc)) (Val #user)) := by
  intro requestId
  wp_start as ⟨#Hserver, Hw, Hleft⟩
  unfold Docs.unshareProcedure
  icases isServer_db settings names s $$ Hserver with ⟨#Happ, #Hdb⟩
  wp_auto
  ipersist doc
  ipersist token
  ipersist user
  wp_apply wp_transact settings names s requestId (.unshare token doc user) _ rfl _ iprop(True)
    (fun result => iprop(⌜result = .done⌝)) (fun _ => by iintro -; itrivial)
    $$ [$Hpkg $Hserver $Hleft] as %committed Hout
  · isplitl []
    · itrivial
    iintro !> %t %Ψ !> ⟨-, Ht⟩ HΨ
    rw [← recv_eq_func_mk BAnon (BNamed "t")]
    wp_call
    wp_auto
    wp_apply wp_mayRead settings names $$ [$Hdb $Happ $Ht]
      as %allowed %txn ⟨Ht, %Hwrites, %Hallowed⟩
    cases allowed with
    | false =>
      wp_auto
      iapply HΨ $$ %false %txn
      iframe Ht
      simp only [Bool.false_eq_true, ↓reduceIte]
      itrivial
    | true =>
      wp_auto
      wp_apply kv.wp_Delete $$ [$Ht] as Ht
      have commits : (app settings).Commits (Docs.Stores settings)
          (txn.write (go!"readers/" ++ doc, user) none) (.unshare token doc user) .done := by
        intro store state stores current
        obtain ⟨first, reader, session, isReader⟩ := Hallowed rfl store current
        refine ⟨_, .unshare (stores.mayRead session isReader), ?_⟩
        rw [KvTxn.apply_delete, KvTxn.apply_of_writes_nil Hwrites]
        exact stores.unshare doc user
      iapply HΨ $$ %true %_
      iframe Ht
      simp only [↓reduceIte]
      iexists _
      isplitr
      · ipureintro; exact commits
      ipureintro; rfl
  cases committed with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    wp_auto
    wp_apply wp_forbid $$ [$Hw] as Hw
    iapply HΦ $$ %Docs.forbidden
    iframe
    ipureintro; decide
  | true =>
    simp only [↓reduceIte]
    icases Hout with ⟨%result, Hleft, %Hresult⟩
    subst Hresult
    wp_auto
    wp_apply wp_ResponseWriter_Write $$ [$Hw] as Hw
    iapply HΦ $$ %{ status := 200, body := ascii "Unshared\n" }
    iframe
    ipureintro; decide

theorem wp_login (s w : Loc) (user password : GoString) :
    Answers (GF := GF) settings names s w (Docs.loginProcedure user password)
      (App (App (App (Val (s @!! go.GoType.PointerType Server.ty @!! go!"login")) (Val #w))
        (Val #user)) (Val #password)) := by
  intro requestId
  wp_start as ⟨#Hserver, Hw, Hleft⟩
  unfold Docs.loginProcedure
  icases isServer_db settings names s $$ Hserver with ⟨#Happ, #Hdb⟩
  icases isServer_newToken settings names s $$ Hserver with ⟨%server, #Hs, #HnewToken⟩
  ihave #Hfields := Hs
  iStructNamed Hfields
  wp_auto
  unfold examples.docs.isTokenSource
  wp_apply HnewToken as %token %Htoken
  ipersist token
  ipersist user
  ipersist password
  wp_apply wp_transact settings names s requestId (.login user password) _ rfl _ iprop(True)
    (fun result => iprop(⌜result = .issued token⌝)) (fun _ => by iintro -; itrivial)
    $$ [$Hpkg $Hserver $Hleft] as %committed Hout
  · isplitl []
    · itrivial
    iintro !> %t %Ψ !> ⟨-, Ht⟩ HΨ
    rw [← recv_eq_func_mk BAnon (BNamed "t")]
    wp_call
    wp_auto
    wp_apply kv.wp_Get (app settings) names (Docs.Stores settings) $$ [$Hdb $Happ $Ht]
      as %expected Ht
    cases Hexpected : expected.join with
    | none =>
      simp only [Option.isSome_none, Option.getD_none]
      wp_auto
      iapply HΨ $$ %false %_
      iframe Ht
      simp only [Bool.false_eq_true, ↓reduceIte]
      itrivial
    | some right =>
      simp only [Option.isSome_some, Option.getD_some]
      wp_auto
      by_cases Hpassword : password = right
      case neg =>
        rw [decide_false_of Hpassword]
        wp_auto
        iapply HΨ $$ %false %_
        iframe Ht
        simp only [Bool.false_eq_true, ↓reduceIte]
        itrivial
      rw [decide_true_of Hpassword]
      subst Hpassword
      wp_auto
      wp_apply kv.wp_Get (app settings) names (Docs.Stores settings) $$ [$Hdb $Happ $Ht]
        as %used Ht
      cases Hused : used.join.isSome with
      | true =>
        wp_auto
        iapply HΨ $$ %false %_
        iframe Ht
        simp only [Bool.false_eq_true, ↓reduceIte]
        itrivial
      | false =>
        wp_auto
        wp_apply kv.wp_Put $$ [$Ht] as Ht
        have commits : (app settings).Commits (Docs.Stores settings)
            ((((({} : KvTxn).read (go!"passwords", user) expected).read (go!"sessions", token)
              used).write (go!"sessions", token) (some (go!"+" ++ user))))
            (.login user password) (.issued token) := by
          intro store state stores current
          simp only [KvTxn.current_write, KvTxn.current_read, KvTxn.current_empty,
            _root_.true_and] at current
          obtain ⟨rfl, rfl⟩ := current
          have isRight : settings.passwordOf user = some password := by
            rw [stores.password user]; exact Hexpected
          have unused : state.tokenStatus token = .unused := by
            rw [stores.token token]
            have none : store !! (go!"sessions", token) = none := by
              cases h : store !! (go!"sessions", token) with
              | none => rfl
              | some _ => rw [Option.join_some, h] at Hused; cases Hused
            rw [show ascii "sessions" = go!"sessions" from rfl, none]
            rfl
          refine ⟨_, .login isRight unused, ?_⟩
          rw [KvTxn.apply_put, KvTxn.apply_read, KvTxn.apply_read, KvTxn.apply_empty]
          exact stores.setSession token (go!"+" ++ user)
        iapply HΨ $$ %true %_
        iframe Ht
        simp only [↓reduceIte]
        iexists _
        isplitr
        · ipureintro; exact commits
        ipureintro; rfl
  cases committed with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    wp_auto
    wp_apply wp_forbid $$ [$Hw] as Hw
    iapply HΦ $$ %Docs.forbidden
    iframe
    ipureintro; decide
  | true =>
    simp only [↓reduceIte]
    icases Hout with ⟨%result, Hleft, %Hresult⟩
    subst Hresult
    wp_auto
    have Hvalid := examples.docs.loggedIn_valid token Htoken
    have Hname : Bytes.toLower go!"Set-Cookie" = ascii "set-cookie" := by decide
    wp_apply wp_ResponseWriter_AddHeader w .initial ⟨go!"Set-Cookie",
      go!"token=" ++ token ++ go!"; Path=/; HttpOnly; SameSite=Strict"⟩
      ((Wandler.Field.addable_lower _).1 (by
        rw [Hname]; exact (Hvalid.2 _ (List.mem_singleton.2 rfl)).1)) $$ [$Hw] as Hw
    rw [Hname]
    wp_apply wp_ResponseWriter_Write $$ [$Hw] as Hw
    iapply HΦ $$ %(Docs.loggedIn token)
    iframe
    ipureintro; exact Hvalid

/-! ## The server -/

theorem wp_requireToken (w r : Loc) (request : Wandler.Request) :
    {{ (ownRequest r request ∗ ownWriter w .initial : IProp GF) }}
      (App (App (Val (@! requireToken)) (Val #w)) (Val #r))
    {{ RET (PairV #(Docs.tokenOf request) #(decide (Docs.tokenOf request ≠ [])));
        ownRequest r request ∗
        ownWriter w (if Docs.tokenOf request = [] then Docs.forbidden else .initial) }} := by
  wp_start as ⟨Hr, Hw⟩
  wp_auto
  wp_apply wp_Request_Cookie $$ [$Hr] as Hr
  rw [show request.cookie go!"token" = Docs.tokenOf request from rfl]
  by_cases Hempty : Docs.tokenOf request = []
  · rw [decide_true_of Hempty, ite_eq_left Hempty, decide_false_of (not_not_intro Hempty), Hempty]
    wp_auto
    wp_apply wp_forbid $$ [$Hw] as Hw
    iapply HΦ
    iframe
  · rw [decide_false_of Hempty, ite_eq_right Hempty, decide_true_of Hempty]
    wp_auto
    iapply HΦ
    iframe

theorem serveLogin_does (s : Loc) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.docsdb -∗
      isServer settings names s -∗
      (app settings).does names (methods (go.GoType.PointerType Server.ty) go!"serveLogin" #s)
        fun request values =>
          Docs.loginProcedure (segmentOf values (ascii "user")) request.body := by
  iintro #Hpkg #Hserver
  unfold App.does
  iintro !> %w %r %requestId %request %vs %values %Φ !> ⟨Hr, Hw, Hvalues, Hleft⟩ HΦ
  wp_method_call
  wp_call
  wp_auto
  wp_apply wandler.wp_Lookup $$ [$Hvalues] as -
  rw [show (Param.values values go!"user").headD [] = segmentOf values (ascii "user") from rfl]
  unfold ownRequest
  icases Hr with ⟨%fields, %addr, Hr, Hfields⟩
  wp_auto
  wp_apply wp_login $$ [$Hpkg $Hserver $Hw $Hleft] as %response Hanswer
  iapply HΦ $$ Hanswer

theorem serveLogout_does (s : Loc) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.docsdb -∗
      isServer settings names s -∗
      (app settings).does names (methods (go.GoType.PointerType Server.ty) go!"serveLogout" #s)
        fun request _ => Docs.withToken request Docs.logoutProcedure := by
  iintro #Hpkg #Hserver
  unfold App.does
  iintro !> %w %r %requestId %request %vs %values %Φ !> ⟨Hr, Hw, Hvalues, Hleft⟩ HΦ
  wp_method_call
  wp_call
  wp_auto
  wp_apply wp_requireToken $$ [$Hr $Hw] as ⟨Hr, Hw⟩
  by_cases Hempty : Docs.tokenOf request = []
  · simp only [Docs.withToken, Hempty, ↓reduceIte, _root_.decide_true, Bool.not_true]
    wp_auto
    iapply HΦ $$ %Docs.forbidden
    iframe
    ipureintro; decide
  · simp only [Docs.withToken, Hempty, ↓reduceIte, _root_.decide_false, Bool.not_false]
    wp_auto
    wp_apply wp_logout $$ [$Hpkg $Hserver $Hw $Hleft] as %response Hanswer
    iapply HΦ $$ Hanswer

theorem serveRead_does (s : Loc) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.docsdb -∗
      isServer settings names s -∗
      (app settings).does names (methods (go.GoType.PointerType Server.ty) go!"serveRead" #s)
        fun request values => Docs.withToken request fun token =>
          Docs.readProcedure token (segmentOf values (ascii "doc")) := by
  iintro #Hpkg #Hserver
  unfold App.does
  iintro !> %w %r %requestId %request %vs %values %Φ !> ⟨Hr, Hw, Hvalues, Hleft⟩ HΦ
  wp_method_call
  wp_call
  wp_auto
  wp_apply wp_requireToken $$ [$Hr $Hw] as ⟨Hr, Hw⟩
  by_cases Hempty : Docs.tokenOf request = []
  · simp only [Docs.withToken, Hempty, ↓reduceIte, _root_.decide_true, Bool.not_true]
    wp_auto
    iapply HΦ $$ %Docs.forbidden
    iframe
    ipureintro; decide
  · simp only [Docs.withToken, Hempty, ↓reduceIte, _root_.decide_false, Bool.not_false]
    wp_auto
    wp_apply wandler.wp_Lookup $$ [$Hvalues] as -
    rw [show (Param.values values go!"doc").headD [] = segmentOf values (ascii "doc") from rfl]
    wp_apply wp_read $$ [$Hpkg $Hserver $Hw $Hleft] as %response Hanswer
    iapply HΦ $$ Hanswer

theorem serveShare_does (s : Loc) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.docsdb -∗
      isServer settings names s -∗
      (app settings).does names (methods (go.GoType.PointerType Server.ty) go!"serveShare" #s)
        fun request values => Docs.withToken request fun token =>
          Docs.shareProcedure token (segmentOf values (ascii "doc")) request.body := by
  iintro #Hpkg #Hserver
  unfold App.does
  iintro !> %w %r %requestId %request %vs %values %Φ !> ⟨Hr, Hw, Hvalues, Hleft⟩ HΦ
  wp_method_call
  wp_call
  wp_auto
  wp_apply wp_requireToken $$ [$Hr $Hw] as ⟨Hr, Hw⟩
  by_cases Hempty : Docs.tokenOf request = []
  · simp only [Docs.withToken, Hempty, ↓reduceIte, _root_.decide_true, Bool.not_true]
    wp_auto
    iapply HΦ $$ %Docs.forbidden
    iframe
    ipureintro; decide
  · simp only [Docs.withToken, Hempty, ↓reduceIte, _root_.decide_false, Bool.not_false]
    wp_auto
    wp_apply wandler.wp_Lookup $$ [$Hvalues] as -
    rw [show (Param.values values go!"doc").headD [] = segmentOf values (ascii "doc") from rfl]
    unfold ownRequest
    icases Hr with ⟨%fields, %addr, Hr, Hfields⟩
    wp_auto
    wp_apply wp_share $$ [$Hpkg $Hserver $Hw $Hleft] as %response Hanswer
    iapply HΦ $$ Hanswer

theorem serveUnshare_does (s : Loc) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.docsdb -∗
      isServer settings names s -∗
      (app settings).does names (methods (go.GoType.PointerType Server.ty) go!"serveUnshare" #s)
        fun request values => Docs.withToken request fun token =>
          Docs.unshareProcedure token (segmentOf values (ascii "doc")) request.body := by
  iintro #Hpkg #Hserver
  unfold App.does
  iintro !> %w %r %requestId %request %vs %values %Φ !> ⟨Hr, Hw, Hvalues, Hleft⟩ HΦ
  wp_method_call
  wp_call
  wp_auto
  wp_apply wp_requireToken $$ [$Hr $Hw] as ⟨Hr, Hw⟩
  by_cases Hempty : Docs.tokenOf request = []
  · simp only [Docs.withToken, Hempty, ↓reduceIte, _root_.decide_true, Bool.not_true]
    wp_auto
    iapply HΦ $$ %Docs.forbidden
    iframe
    ipureintro; decide
  · simp only [Docs.withToken, Hempty, ↓reduceIte, _root_.decide_false, Bool.not_false]
    wp_auto
    wp_apply wandler.wp_Lookup $$ [$Hvalues] as -
    rw [show (Param.values values go!"doc").headD [] = segmentOf values (ascii "doc") from rfl]
    unfold ownRequest
    icases Hr with ⟨%fields, %addr, Hr, Hfields⟩
    wp_auto
    wp_apply wp_unshare $$ [$Hpkg $Hserver $Hw $Hleft] as %response Hanswer
    iapply HΦ $$ Hanswer

/-- Each function does what the model says of its route. -/
theorem serverRoutes_do (s : Loc) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.docsdb -∗
      isServer settings names s -∗
      [∗list] route ∈ serverRoutes (GF := GF) s,
        (app settings).does names route.handler.1 route.handler.2 := by
  iintro #Hpkg #Hserver
  unfold serverRoutes Docs.docRoutes
  simp only [List.zipWith, Route.map]
  iapply BigSepL.bigSepL_cons.2
  isplitl []
  · iapply serveLogin_does settings names s $$ Hpkg Hserver
  iapply BigSepL.bigSepL_cons.2
  isplitl []
  · iapply serveLogout_does settings names s $$ Hpkg Hserver
  iapply BigSepL.bigSepL_cons.2
  isplitl []
  · iapply serveRead_does settings names s $$ Hpkg Hserver
  iapply BigSepL.bigSepL_cons.2
  isplitl []
  · iapply serveShare_does settings names s $$ Hpkg Hserver
  iapply BigSepL.bigSepL_cons.2
  isplitl []
  · iapply serveUnshare_does settings names s $$ Hpkg Hserver
  iapply BigSepL.bigSepL_nil.2
  iempintro

theorem wp_ServeHTTP (s w r : Loc) (request : Wandler.Request) :
    ∀ requestId : ReqId,
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.docsdb ∗
        isServer settings names s ∗ ownRequest r request ∗ ownWriter w .initial ∗
        (app settings).remaining names requestId (Docs.docProcedure request) }}
      (App (App (Val (s @!! go.GoType.PointerType Server.ty @!! go!"ServeHTTP")) (Val #w)) (Val #r))
    {{ (response : Response), RET #(); ownWriter w response ∗ ⌜response.Valid⌝ ∗
        (app settings).remaining names requestId (.respond response) }} := by
  intro requestId
  wp_start as ⟨#Hserver, Hr, Hw, Hleft⟩
  ihave #Hroutes := serverRoutes_do settings names s $$ Hpkg Hserver
  unfold isServer
  iNamed Hserver
  ihave #Hhandler := (app settings).mux_isHandler names server.mux' (serverRoutes s) rfl
    $$ Hmux Hroutes
  iStructNamed Hs
  wp_auto
  unfold isHandler
  rw [show (Contract.ofApp (GF := GF) (app settings) names).pre = fun requestId request =>
      (app settings).remaining names requestId (Docs.docProcedure request) from rfl,
    show (Contract.ofApp (GF := GF) (app settings) names).post = fun requestId _ response =>
      (app settings).remaining names requestId (.respond response) from rfl]
  wp_apply Hhandler $$ [$Hr $Hw $Hleft] as %response Hanswer
  iapply HΦ $$ Hanswer

/-- `New` makes a server for a database that holds the state of the model. -/
theorem wp_New (newToken stop : GoFunc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.docsdb ∗
        examples.docs.isTokenSource newToken ∗ isStop stop ∗ (app settings).isApp names ∗
        (app settings).inDatabase names (Docs.Stores settings) }}
      (App (App (Val (@! New)) (Val #newToken)) (Val #stop))
    {{ (s : Loc), RET #s; isServer settings names s }} := by
  wp_start as ⟨#HnewToken, #Hstop, #Happ, #Hdb⟩
  wp_auto
  iapply wp_fupd
  wp_apply wandler.wp_NewMux as %m Hmux
  irename «$r0» => Hs
  generalize «$r0_ptr» = server at *
  wp_apply wandler.wp_Mux_Handle m _ go!"/login/{user}"
    ⟨go!"POST", [.constant go!"login", .named go!"user"],
      methods (go.GoType.PointerType Server.ty) go!"serveLogin" #server⟩
    rfl (of_decide_eq_true rfl) (of_decide_eq_true rfl) $$ [$Hmux] as Hmux
  wp_apply wandler.wp_Mux_Handle m _ go!"/logout" ⟨go!"POST", [.constant go!"logout"],
    methods (go.GoType.PointerType Server.ty) go!"serveLogout" #server⟩
    rfl (of_decide_eq_true rfl) (of_decide_eq_true rfl) $$ [$Hmux] as Hmux
  wp_apply wandler.wp_Mux_Handle m _ go!"/docs/{doc}"
    ⟨go!"GET", [.constant go!"docs", .named go!"doc"],
      methods (go.GoType.PointerType Server.ty) go!"serveRead" #server⟩
    rfl (of_decide_eq_true rfl) (of_decide_eq_true rfl) $$ [$Hmux] as Hmux
  wp_apply wandler.wp_Mux_Handle m _ go!"/share/{doc}"
    ⟨go!"POST", [.constant go!"share", .named go!"doc"],
      methods (go.GoType.PointerType Server.ty) go!"serveShare" #server⟩
    rfl (of_decide_eq_true rfl) (of_decide_eq_true rfl) $$ [$Hmux] as Hmux
  wp_apply wandler.wp_Mux_Handle m _ go!"/unshare/{doc}"
    ⟨go!"POST", [.constant go!"unshare", .named go!"doc"],
      methods (go.GoType.PointerType Server.ty) go!"serveUnshare" #server⟩
    rfl (of_decide_eq_true rfl) (of_decide_eq_true rfl) $$ [$Hmux] as Hmux
  have fold {routes : List (Route GoFunc)}
      (h : routes = (serverRoutes (GF := GF) server).map (Route.map (·.1))) :
      wandler.ownMux (GF := GF) m routes ⊢
        wandler.ownMux m ((serverRoutes (GF := GF) server).map (Route.map (·.1))) := h ▸ .rfl
  ihave Hmux : wandler.ownMux m ((serverRoutes (GF := GF) server).map (Route.map (·.1))) $$ [Hmux]
  · iapply fold ?_ $$ Hmux
    rfl
  imod wandler.ownMux_isMux $$ Hmux with #Hmux
  ipersist Hs
  imodintro
  iapply HΦ
  unfold isServer
  iexists _
  iframe #

/-- The server is a handler for the contract of the model. -/
theorem isServer_isHandler (s : Loc) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.docsdb -∗
      isServer settings names s -∗
      isHandler (Docs.docContract settings Docs.docProcedure names).pre
        (Docs.docContract settings Docs.docProcedure names).post
        (interface.mk (go.PointerType Server.ty) #s) := by
  iintro #Hpkg #Hserver
  unfold isHandler
  rw [show (Docs.docContract settings Docs.docProcedure names).pre = fun requestId request =>
      (app settings).remaining names requestId (Docs.docProcedure request) from rfl,
    show (Docs.docContract settings Docs.docProcedure names).post = fun requestId _ response =>
      (app settings).remaining names requestId (.respond response) from rfl]
  iintro !> %w %r %requestId %request %Φ !> ⟨Hr, Hw, Hleft⟩ HΦ
  wp_apply wp_ServeHTTP settings names s w r request requestId $$ [$Hpkg $Hserver $Hr $Hw $Hleft]
    as %response Hanswer
  iapply HΦ $$ Hanswer

end proof

end github_com.iasakura.wandler.examples.docsdb

end Perennial
