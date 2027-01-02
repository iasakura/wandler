/-
The handlers of examples/docsdb/docsdb.go follow the model of `Wandler/Examples/DocsDbModel.lean`.

The server keeps nothing in memory. Nobody owns the state of the model: it is in an invariant with
what the database holds (`StoredApp.inDatabase`), and `DocsDb.Stores` says how the two agree. Each request
takes its action at the step at which its transaction commits.

The logins and logouts are those of package account (`Wandler/Proof/Account.lean`). For them the application has
to show `StoredApp.HasAccounts` (`hasAccounts`).
-/
module

public import Wandler.App.Stored
public import Wandler.Examples.DocsDbStores
public import Wandler.Proof.Account
public import Wandler.Proof.Init
public import Wandler.GeneratedProof.github_com.iasakura.wandler.examples.docsdb

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.iasakura.wandler.examples.docsdb

instance : Pos.Countable DocsDb.State :=
  .ofInjective (fun state => Pos.Countable.encode (state.accounts, state.readers, state.contents)) fun s t h => by
    have h := Pos.encode_inj h
    cases s; cases t; cases h; rfl

instance : Pos.Countable DocsDb.Result :=
  .ofInjective (fun
    | .account result => Pos.Countable.encode (Sum.inl (Sum.inl result) : (Account.Result ⊕ Bytes) ⊕ Nat)
    | .content bytes => Pos.Countable.encode (Sum.inl (Sum.inr bytes) : (Account.Result ⊕ Bytes) ⊕ Nat)
    | .shared => Pos.Countable.encode (Sum.inr 0 : (Account.Result ⊕ Bytes) ⊕ Nat)
    | .unshared => Pos.Countable.encode (Sum.inr 1 : (Account.Result ⊕ Bytes) ⊕ Nat)
    | .denied => Pos.Countable.encode (Sum.inr 2 : (Account.Result ⊕ Bytes) ⊕ Nat)) fun s t h => by
      cases s <;> cases t <;> have h := Pos.encode_inj h <;> simp_all

variable (isSecure : Bool) (lifetime : Nat) (initial : DocsDb.State)

instance : Pos.Countable (DocsDb.app isSecure lifetime initial).State := inferInstanceAs (Pos.Countable DocsDb.State)
instance : Pos.Countable (DocsDb.app isSecure lifetime initial).Result := inferInstanceAs (Pos.Countable DocsDb.Result)

/-- The application, with its state in the database. -/
abbrev stored : StoredApp where
  app := DocsDb.app isSecure lifetime initial
  Stores := DocsDb.Stores
  response _ result := result.response isSecure lifetime
  response_valid _ result := by
    cases result with
    | account result => exact result.response_valid isSecure lifetime
    | content bytes => exact ⟨by simp [DocsDb.Result.response, Response.noBody], nofun⟩
    | _ => simp only [DocsDb.Result.response]; decide
  unavailable := .account .unavailable
  refuses _ _ := .unavailable

/-- It has the accounts of package account. -/
def hasAccounts : (stored isSecure lifetime initial).HasAccounts isSecure lifetime where
  app := DocsDb.hasAccounts isSecure lifetime initial
  commits := DocsDb.commits_account
  response _ _ := rfl
  unavailable := rfl

section initialization
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt kvExt] [HasExt secretExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.examples.docsdb.Assumptions]

package_initialization pkg_id.github_com.iasakura.wandler.examples.docsdb

end initialization

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt kvExt] [HasExt secretExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.examples.docsdb.Assumptions]

variable (names : AppNames)

/-! ## The server -/

def isServer (s : Loc) : IProp GF :=
  iprop(∃ (server : server),
    "#Hpkg" ∷ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.docsdb ∗
    "#Hs" ∷ s ↦□ server ∗
    "#Hstop" ∷ isStop server.stop' ∗
    "#Hdb" ∷ (stored isSecure lifetime initial).inDatabase names)

instance isServer_persistent (s : Loc) : Persistent (isServer (GF := GF) isSecure lifetime initial names s) := by
  unfold isServer named; infer_instance

/-- `call` answers a request on `w` after the action `action`. -/
abbrev Answers (w : Loc) (action : DocsDb.Action) (call : Expr) : Prop :=
  (stored isSecure lifetime initial).Answers (GF := GF) names
    pkg_id.github_com.iasakura.wandler.examples.docsdb w action call

theorem wp_respond (w : Loc) (status : Nat) (body : GoString) (isStatus : 200 ≤ status ∧ status ≤ 599) :
    {{ (ownWriter w .initial : IProp GF) }}
      (App (App (App (Val (@! respond)) (Val #w)) (Val #(W64 (status : Int)))) (Val #body))
    {{ RET #(); ownWriter w { status := status, body := body } }} := by
  wp_start as Hw
  wp_auto
  wp_apply wandler.wp_ResponseWriter_WriteHeader w _ status isStatus $$ [$Hw] as Hw
  wp_apply wandler.wp_ResponseWriter_Write $$ [$Hw] as Hw
  rw [show ({ status := status, body := body } : Response) =
    { status := status, body := [] ++ body } from rfl]
  iapply HΦ $$ Hw

/-! ## The transactions -/

/-- `mayRead` finds out whether the user who has the session of the token may read the document. What follows from it
is said by `DocsDb.FindsReader`. -/
theorem wp_mayRead (t : w64) (token : GoString) (now : w64) (doc : GoString) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.docsdb ∗
        (stored isSecure lifetime initial).inDatabase names ∗ kvTxn t {} }}
      (App (App (App (App (Val (@! mayRead)) (Val #t)) (Val #token)) (Val #now)) (Val #doc))
    {{ (isReader : Bool) (txn : KvTxn), RET #isReader; kvTxn t txn ∗
        ⌜DocsDb.FindsReader txn token (uint.nat now) doc isReader⌝ }} := by
  wp_start as ⟨#Hdb, Ht⟩
  wp_auto
  wp_apply account.wp_UserOf (stored isSecure lifetime initial) names t token now {} $$ [$Hdb $Ht]
    as %found %txn ⟨Ht, %finds⟩
  cases found with
  | none =>
    simp only [Option.isSome_none, Option.getD_none]
    wp_auto
    iapply HΦ
    iframe Ht
    ipureintro; exact DocsDb.findsReader_none finds doc
  | some user =>
    simp only [Option.isSome_some, Option.getD_some]
    wp_auto
    wp_apply (stored isSecure lifetime initial).wp_Get names t _ user txn $$ [$Hdb $Ht] as %seen Ht
    iapply HΦ
    iframe Ht
    ipureintro; exact DocsDb.findsReader_some finds doc seen

theorem wp_read (s w : Loc) (token doc : GoString) (requestId : ReqId) :
    {{ isServer (GF := GF) isSecure lifetime initial names s ∗ ownWriter w .initial ∗
        (stored isSecure lifetime initial).left names requestId (.read token doc) }}
      (App (App (App (Val (s @!! go.GoType.PointerType server.ty @!! go!"read")) (Val #w)) (Val #token)) (Val #doc))
    {{ (response : Response), RET #(); ownWriter w response ∗ ⌜response.Valid⌝ ∗
        (stored isSecure lifetime initial).app.remaining names requestId (.respond response) }} := by
  wp_start as ⟨#Hserver, Hw, Hleft⟩
  unfold isServer
  iNamed Hserver
  iStructNamed Hs
  wp_auto
  wp_apply clock.wp_Unix as %now -
  ipersist token
  ipersist doc
  ipersist now
  ihave Hfound : (∃ (isReader : Bool) (content : GoString), isReader_ptr ↦ isReader ∗ content_ptr ↦ content : IProp GF)
    $$ [isReader content]
  · iexists _, _
    iframe
  wp_apply (stored isSecure lifetime initial).wp_DoOrStop names requestId (.read token doc) _ _ _
    iprop(∃ (isReader : Bool) (content : GoString), isReader_ptr ↦ isReader ∗ content_ptr ↦ content)
    (fun result => iprop(∃ (isReader : Bool) (content : GoString), isReader_ptr ↦ isReader ∗ content_ptr ↦ content ∗
      ⌜result = if isReader then .content content else .denied⌝))
    (fun result => by iintro ⟨%isReader, %content, Hr, Hc, -⟩; iexists isReader, content; iframe)
    $$ [$Hdb $Hstop $Hleft $Hfound] as %committed Hout
  · iintro !> %t %Ψ !> ⟨⟨%before, %earlier, isReader, content⟩, Ht⟩ HΨ
    rw [← recv_eq_func_mk BAnon (BNamed "t")]
    wp_call
    wp_auto
    wp_apply wp_mayRead isSecure lifetime initial names t token now doc $$ [$Hpkg $Hdb $Ht]
      as %isReader %txn ⟨Ht, %finds⟩
    cases isReader with
    | false =>
      wp_auto
      iapply HΨ $$ %true %_
      iframe Ht
      simp only [↓reduceIte]
      iexists _
      isplitr
      · ipureintro; exact finds.commits_denied (.inl rfl)
      iexists false, _
      iframe isReader content
      ipureintro; rfl
    | true =>
      wp_auto
      wp_apply (stored isSecure lifetime initial).wp_Get names t _ doc txn $$ [$Hdb $Ht] as %seen Ht
      iapply HΨ $$ %true %_
      iframe Ht
      simp only [↓reduceIte]
      iexists _
      isplitr
      · ipureintro; exact finds.commits_read seen
      iexists true, _
      iframe isReader content
      ipureintro; rfl
  cases committed with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    icases Hout with ⟨Hleft, -⟩
    wp_auto
    wp_apply wp_respond w 503 _ (by omega) $$ [$Hw] as Hw
    stored_answer (stored isSecure lifetime initial) (.read token doc) (.account .unavailable)
  | true =>
    simp only [↓reduceIte]
    icases Hout with ⟨%result, Hleft, %isReader, %content, isReader, content, %isResult⟩
    subst isResult
    cases isReader with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      wp_auto
      wp_apply wp_respond w 403 _ (by omega) $$ [$Hw] as Hw
      stored_answer (stored isSecure lifetime initial) (.read token doc) .denied
    | true =>
      simp only [↓reduceIte]
      wp_auto
      wp_apply wp_respond w 200 _ (by omega) $$ [$Hw] as Hw
      stored_answer (stored isSecure lifetime initial) (.read token doc) (.content content)

/-- What `share` does: `isShared` says which of the two. -/
abbrev sharing (token doc user : GoString) (isShared : Bool) : DocsDb.Action :=
  if isShared then .share token doc user else .unshare token doc user

theorem wp_share (s w : Loc) (token doc user : GoString) (isShared : Bool) (requestId : ReqId)
    {action : DocsDb.Action} (isAction : sharing token doc user isShared = action) :
    {{ isServer (GF := GF) isSecure lifetime initial names s ∗ ownWriter w .initial ∗
        (stored isSecure lifetime initial).left names requestId action }}
      (App (App (App (App (App (Val (s @!! go.GoType.PointerType server.ty @!! go!"share")) (Val #w)) (Val #token))
        (Val #doc)) (Val #user)) (Val #isShared))
    {{ (response : Response), RET #(); ownWriter w response ∗ ⌜response.Valid⌝ ∗
        (stored isSecure lifetime initial).app.remaining names requestId (.respond response) }} := by
  subst isAction
  wp_start as ⟨#Hserver, Hw, Hleft⟩
  unfold isServer
  iNamed Hserver
  iStructNamed Hs
  wp_auto
  wp_apply clock.wp_Unix as %now -
  ipersist token
  ipersist doc
  ipersist user
  ipersist isShared
  ipersist now
  ihave Hfound : (∃ isReader : Bool, isReader_ptr ↦ isReader : IProp GF) $$ [isReader]
  · iexists _
    iframe
  wp_apply (stored isSecure lifetime initial).wp_DoOrStop names requestId (sharing token doc user isShared) _ _ _
    iprop(∃ isReader : Bool, isReader_ptr ↦ isReader)
    (fun result => iprop(∃ isReader : Bool, isReader_ptr ↦ isReader ∗
      ⌜result = if isReader then (if isShared then .shared else .unshared) else .denied⌝))
    (fun result => by iintro ⟨%isReader, Hr, -⟩; iexists isReader; iframe)
    $$ [$Hdb $Hstop $Hleft $Hfound] as %committed Hout
  · iintro !> %t %Ψ !> ⟨⟨%before, isReader⟩, Ht⟩ HΨ
    rw [← recv_eq_func_mk BAnon (BNamed "t")]
    wp_call
    wp_auto
    wp_apply wp_mayRead isSecure lifetime initial names t token now doc $$ [$Hpkg $Hdb $Ht]
      as %isReader %txn ⟨Ht, %finds⟩
    cases isReader with
    | false =>
      wp_auto
      iapply HΨ $$ %true %_
      iframe Ht
      simp only [↓reduceIte]
      iexists _
      isplitr
      · ipureintro
        refine finds.commits_denied ?_
        cases isShared
        · exact .inr (.inr ⟨_, rfl⟩)
        · exact .inr (.inl ⟨_, rfl⟩)
      iexists false
      iframe isReader
      ipureintro; rfl
    | true =>
      wp_auto
      cases isShared with
      | true =>
        wp_auto
        wp_apply kv.wp_Put $$ [$Ht] as Ht
        iapply HΨ $$ %true %_
        iframe Ht
        simp only [↓reduceIte]
        iexists _
        isplitr
        · ipureintro; exact finds.commits_share user
        iexists true
        iframe isReader
        ipureintro; rfl
      | false =>
        wp_auto
        wp_apply kv.wp_Delete $$ [$Ht] as Ht
        iapply HΨ $$ %true %_
        iframe Ht
        simp only [↓reduceIte]
        iexists _
        isplitr
        · ipureintro; exact finds.commits_unshare user
        iexists true
        iframe isReader
        ipureintro; rfl
  cases committed with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    icases Hout with ⟨Hleft, -⟩
    wp_auto
    wp_apply wp_respond w 503 _ (by omega) $$ [$Hw] as Hw
    stored_answer (stored isSecure lifetime initial) (sharing token doc user isShared) (.account .unavailable)
  | true =>
    simp only [↓reduceIte]
    icases Hout with ⟨%result, Hleft, %isReader, isReader, %isResult⟩
    subst isResult
    cases isReader with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      wp_auto
      wp_apply wp_respond w 403 _ (by omega) $$ [$Hw] as Hw
      stored_answer (stored isSecure lifetime initial) (sharing token doc user isShared) .denied
    | true =>
      cases isShared with
      | true =>
        simp only [↓reduceIte]
        wp_auto
        wp_apply wp_respond w 200 _ (by omega) $$ [$Hw] as Hw
        stored_answer (stored isSecure lifetime initial) (.share token doc user) .shared
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        wp_auto
        wp_apply wp_respond w 200 _ (by omega) $$ [$Hw] as Hw
        stored_answer (stored isSecure lifetime initial) (.unshare token doc user) .unshared

/-! ## The routes -/

theorem serveRead_does (s : Loc) :
    isServer (GF := GF) isSecure lifetime initial names s ⊢
      (stored isSecure lifetime initial).app.does names (methods (go.GoType.PointerType server.ty) go!"serveRead" #s)
        fun request values => DocsDb.act isSecure lifetime
          (.read (Account.tokenOf request) (segmentOf values (ascii "doc"))) := by
  iintro #Hserver
  wp_route
  wp_apply wandler.wp_Lookup $$ [$Hvalues] as ⟨Hvalues, -⟩
  rw [show (Param.values values go!"doc").headD [] = segmentOf values (ascii "doc") from rfl]
  wp_apply account.wp_Token $$ [$Hr] as -
  wp_apply wp_read isSecure lifetime initial names s w _ _ requestId $$ [$Hserver $Hw $Hleft] as %response Hanswer
  iapply HΦ $$ Hanswer

theorem serveShare_does (s : Loc) :
    isServer (GF := GF) isSecure lifetime initial names s ⊢
      (stored isSecure lifetime initial).app.does names (methods (go.GoType.PointerType server.ty) go!"serveShare" #s)
        fun request values =>
          if IsName request.body then DocsDb.act isSecure lifetime
            (.share (Account.tokenOf request) (segmentOf values (ascii "doc")) request.body)
          else .respond DocsDb.badName := by
  iintro #Hserver
  wp_route
  unfold ownRequest
  icases Hr with ⟨%fields, %addr, Hr, Hfields⟩
  wp_auto
  wp_apply input.wp_IsName
  by_cases isName : IsName request.body
  · simp only [isName, decide_true, Bool.not_true, ↓reduceIte]
    wp_auto
    wp_apply wandler.wp_Lookup $$ [$Hvalues] as ⟨Hvalues, -⟩
    rw [show (Param.values values go!"doc").headD [] = segmentOf values (ascii "doc") from rfl]
    ihave Hr : ownRequest r request $$ [Hr Hfields]
    · unfold ownRequest
      iexists fields, addr
      iframe
    wp_apply account.wp_Token $$ [$Hr] as Hr
    unfold ownRequest
    icases Hr with ⟨%fields, %addr, Hr, -⟩
    wp_auto
    wp_apply wp_share isSecure lifetime initial names s w _ _ _ true requestId
        (action := .share (Account.tokenOf request) (segmentOf values (ascii "doc")) request.body) rfl
      $$ [$Hserver $Hw $Hleft] as %response Hanswer
    iapply HΦ $$ Hanswer
  · simp only [isName, decide_false, Bool.not_false, ↓reduceIte]
    wp_auto
    wp_apply wp_respond w 400 _ (by omega) $$ [$Hw] as Hw
    iapply HΦ $$ %DocsDb.badName
    iframe Hleft
    rw [show DocsDb.badName = { status := 400, body := go!"Bad user name\n" } from rfl]
    iframe Hw
    ipureintro; decide

theorem serveUnshare_does (s : Loc) :
    isServer (GF := GF) isSecure lifetime initial names s ⊢
      (stored isSecure lifetime initial).app.does names (methods (go.GoType.PointerType server.ty) go!"serveUnshare" #s)
        fun request values => DocsDb.act isSecure lifetime
          (.unshare (Account.tokenOf request) (segmentOf values (ascii "doc")) request.body) := by
  iintro #Hserver
  wp_route
  wp_apply wandler.wp_Lookup $$ [$Hvalues] as ⟨Hvalues, -⟩
  rw [show (Param.values values go!"doc").headD [] = segmentOf values (ascii "doc") from rfl]
  wp_apply account.wp_Token $$ [$Hr] as Hr
  unfold ownRequest
  icases Hr with ⟨%fields, %addr, Hr, -⟩
  wp_auto
  wp_apply wp_share isSecure lifetime initial names s w _ _ _ false requestId
      (action := .unshare (Account.tokenOf request) (segmentOf values (ascii "doc")) request.body) rfl
    $$ [$Hserver $Hw $Hleft] as %response Hanswer
  iapply HΦ $$ Hanswer

/-- `New` makes a handler that follows the model. -/
theorem wp_New (accounts : Loc) (stop : GoFunc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.docsdb ∗
        account.isAccounts isSecure lifetime accounts ∗ isStop stop ∗
        (stored isSecure lifetime initial).inDatabase names }}
      (App (App (Val (@! New)) (Val #accounts)) (Val #stop))
    {{ (m : Loc), RET #m; (stored isSecure lifetime initial).app.serves names m }} := by
  wp_start as ⟨#Haccounts, #Hstop, #Hdb⟩
  wp_auto
  ipersist accounts
  iapply wp_fupd
  wp_apply wandler.wp_NewMux as %m Hmux
  irename «$r0» => Hs
  generalize «$r0_ptr» = s at *
  ipersist Hs
  let login (name : GoString) : GoFunc := methods (go.GoType.PointerType account.Accounts.ty) name #accounts
  let method (name : GoString) : GoFunc := methods (go.GoType.PointerType server.ty) name #s
  let functions := [login go!"ServeLogin", login go!"ServeLogout", login go!"ServeLogoutAll",
    login go!"ServeChangePassword", method go!"serveRead", method go!"serveShare", method go!"serveUnshare"]
  let routes := DocsDb.routes isSecure lifetime
  wp_add_routes m functions routes
  let S := stored isSecure lifetime initial
  let has := hasAccounts isSecure lifetime initial
  imod S.app.serves_of_routes names m functions routes rfl
    iprop(isServer isSecure lifetime initial names s ∗ S.inDatabase names ∗ account.isAccounts isSecure lifetime accounts)
    (each_does [sep_elim_right.trans (account.ServeLogin_does names has accounts),
      sep_elim_right.trans (account.ServeLogout_does names has accounts),
      sep_elim_right.trans (account.ServeLogoutAll_does names has accounts),
      sep_elim_right.trans (account.ServeChangePassword_does names has accounts),
      sep_elim_left.trans (serveRead_does isSecure lifetime initial names s),
      sep_elim_left.trans (serveShare_does isSecure lifetime initial names s),
      sep_elim_left.trans (serveUnshare_does isSecure lifetime initial names s)]) $$ Hmux [] with #Hserves
  · iframe #
    unfold isServer
    iexists _
    iframe #
  imodintro
  iapply HΦ $$ Hserves

end proof

end github_com.iasakura.wandler.examples.docsdb

end Perennial
