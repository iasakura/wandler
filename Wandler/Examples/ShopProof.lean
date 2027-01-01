/-
The handlers of examples/shop/shop.go follow the model of `Wandler/Examples/Shop.lean`: the
invariant of the server, and the routes that only use the database.

The server keeps nothing in memory. Nobody owns the state of the model: it is in an invariant with
what the database holds (`ownInDatabase`), and `Shop.Stores` says how the two agree. Each handler
takes its action at the step at which its transaction commits (`wp_commit`). If the transaction
fails, the action has the result `unavailable`.

The route `PUT /orders/{key}`, and the server as a whole, are in
`Wandler/Examples/ShopOrderProof.lean`.
-/
module

public import Wandler.App.Mux
public import Wandler.Examples.DocsProof
public import Wandler.Examples.ShopTransactions
public import Wandler.Proof.Health
public import Wandler.Service.Kv
public import Wandler.GeneratedProof.github_com.iasakura.wandler.examples.shop

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.iasakura.wandler.examples.shop

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt kvExt] [HasExt dialExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.examples.shop.Assumptions]

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.github_com.iasakura.wandler.examples.shop :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.github_com.iasakura.wandler.examples.shop :=
  build_get_is_pkg_init_wf

/-! ## What a `Server` is -/

variable (settings : Shop.Settings) (provider : Bytes) (initial : Shop.State) (names : CallNames)

/-- The application that the server follows. -/
abbrev app : Wandler.App := Shop.app settings provider initial

/-- The state of the shop is in the database. -/
abbrev inDatabase : IProp GF :=
  ownInDatabase initial (Shop.Step settings) (routedProcedure (Shop.routes provider)) names
    (Shop.Stores settings)

/-- `f()` does not return. -/
def isStop (f : GoFunc) : IProp GF :=
  iprop(□ {{ True }} (App (Val #f) (Val #())) {{ RET #(); False }})

instance isStop_persistent (f : GoFunc) : Persistent (isStop (GF := GF) f) := by
  unfold isStop; infer_instance

/-- The functions of the routes that `New` adds, with what they do in the model. -/
def serverRoutes (s : Loc) :
    List (Route (GoFunc × RouteProcedure (CallAction Shop.Action) (CallResult Shop.Result))) :=
  let method (name : GoString) : GoFunc := methods (go.GoType.PointerType Server.ty) name #s
  List.zipWith (fun f route => route.map (f, ·))
    [method go!"serveLogin", method go!"serveLogout", method go!"serveOrder", method go!"serveRead",
      method go!"serveHealth"]
    (Shop.routes provider)

/-- `s` is a server for the model whose state is in the database. -/
def isServer (s : Loc) : IProp GF :=
  iprop(∃ (server : Server),
    "#Hs" ∷ s ↦□ server ∗
    "%Hprovider" ∷ ⌜server.provider' = provider⌝ ∗
    "#HnewToken" ∷ examples.docs.isTokenSource server.newToken' ∗
    "#Hstop" ∷ isStop server.stop' ∗
    "#Hhealth" ∷ wandler.isHealth server.health' ∗
    "#Hmux" ∷ wandler.isMux server.mux' ((serverRoutes (GF := GF) provider s).map
      (Route.map (·.1))) ∗
    "#Happ" ∷ (app settings provider initial).isApp names.app ∗
    "#Hcalls" ∷ callsInv Shop.State names ∗
    "#Hdb" ∷ inDatabase settings provider initial names)

instance isServer_persistent (s : Loc) :
    Persistent (isServer (GF := GF) settings provider initial names s) := by
  unfold isServer named; infer_instance

/-- What a proof about a transaction needs. -/
theorem isServer_db (s : Loc) :
    ⊢ isServer (GF := GF) settings provider initial names s -∗
      (app settings provider initial).isApp names.app ∗ callsInv Shop.State names ∗
        inDatabase settings provider initial names := by
  iintro #Hserver
  unfold isServer
  iNamed Hserver
  iframe #

theorem isServer_newToken (s : Loc) :
    ⊢ isServer (GF := GF) settings provider initial names s -∗
      ∃ server : Server, s ↦□ server ∗ examples.docs.isTokenSource server.newToken' := by
  iintro #Hserver
  unfold isServer
  iNamed Hserver
  iexists server
  iframe #

theorem isServer_provider (s : Loc) :
    ⊢ isServer (GF := GF) settings provider initial names s -∗
      ∃ server : Server, s ↦□ server ∗ ⌜server.provider' = provider⌝ := by
  iintro #Hserver
  unfold isServer
  iNamed Hserver
  iexists server
  iframe #
  ipureintro; exact Hprovider

/-! ## Responses -/

theorem response_valid (result : Shop.Result)
    (isToken : ∀ token : Shop.Token, result = .issued token → token.all Byte.isToken) :
    result.response.Valid := by
  cases result with
  | issued token => exact examples.docs.loggedIn_valid token (isToken token rfl)
  | order found =>
    exact ⟨⟨(by decide : 200 ≤ 200), (by decide : 200 ≤ 599), fun h => nomatch h⟩,
      fun _ h => nomatch h⟩
  | settled outcome => cases outcome <;> decide
  | charge _ =>
    exact ⟨⟨(by decide : 200 ≤ 202), (by decide : 202 ≤ 599), fun h => nomatch h⟩,
      fun _ h => nomatch h⟩
  | _ => decide

theorem wp_forbid (w : Loc) :
    {{ (ownWriter w .initial : IProp GF) }} (App (Val (@! forbid)) (Val #w))
    {{ RET #(); ownWriter w Shop.Result.refused.response }} := by
  wp_start as Hw
  wp_auto
  wp_apply wp_ResponseWriter_WriteHeader w _ 403 (by omega) $$ [$Hw] as Hw
  wp_apply wp_ResponseWriter_Write $$ [$Hw] as Hw
  rw [show Shop.Result.refused.response =
    { status := 403, body := [] ++ go!"Forbidden\n" } from rfl]
  iapply HΦ $$ Hw

theorem wp_reject (w : Loc) :
    {{ (ownWriter w .initial : IProp GF) }} (App (Val (@! reject)) (Val #w))
    {{ RET #(); ownWriter w Shop.badRequest }} := by
  wp_start as Hw
  wp_auto
  wp_apply wp_ResponseWriter_WriteHeader w _ 400 (by omega) $$ [$Hw] as Hw
  wp_apply wp_ResponseWriter_Write $$ [$Hw] as Hw
  rw [show Shop.badRequest = { status := 400, body := [] ++ go!"Bad Request\n" } from rfl]
  iapply HΦ $$ Hw

theorem wp_unavailable (w : Loc) :
    {{ (ownWriter w .initial : IProp GF) }} (App (Val (@! unavailable)) (Val #w))
    {{ RET #(); ownWriter w Shop.Result.unavailable.response }} := by
  wp_start as Hw
  wp_auto
  wp_apply wp_ResponseWriter_WriteHeader w _ 503 (by omega) $$ [$Hw] as Hw
  wp_apply wp_ResponseWriter_Write $$ [$Hw] as Hw
  rw [show Shop.Result.unavailable.response =
    { status := 503, body := [] ++ go!"Service Unavailable\n" } from rfl]
  iapply HΦ $$ Hw

/-! ## Transactions -/

/-- `commit` takes the action `action` at the step at which the transaction commits, with the result
`result`. If the transaction fails, the action is `unavailable`. `commit` does not return when the
database cannot say which: the transaction is then in doubt, and the action is taken if the database
commits it later. -/
theorem wp_commit (s : Loc) (requestId : ReqId) (action : Shop.Action)
    (next : CallResult Shop.Result → Shop.ShopProcedure) (t : w64) (txn : KvTxn)
    (result : Shop.Result)
    (commits : CommitsOwn (Shop.Step settings) (Shop.Stores settings) txn action result) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.shop ∗
        isServer settings provider initial names s ∗ kvTxn t txn ∗
        (app settings provider initial).remaining names.app requestId
          (.perform (.own action) next) }}
      (App (Val (s @!! go.GoType.PointerType Server.ty @!! go!"commit")) (Val #t))
    {{ (committed : Bool), RET #committed;
        (app settings provider initial).remaining names.app requestId
          (next (.own (if committed then result else .unavailable))) }} := by
  wp_start as ⟨#Hserver, Ht, Hleft⟩
  unfold isServer
  iNamed Hserver
  ihave #Hfields := Hs
  iStructNamed Hfields
  wp_auto
  wp_apply kv.wp_CommitOwn names (Shop.Stores settings) requestId action next t txn result
    .unavailable commits (fun _ => .unavailable) $$ [$Hdb $Hcalls $Happ $Ht $Hleft]
    as %outcome Hout
  have notUnknown : decide (kvCommitted = W64 2) = false ∧ decide (kvFailed = W64 2) = false ∧
      decide (kvUnknown = W64 2) = true := by decide
  icases Hout with (⟨%Hc, Hleft⟩ | ⟨%Hf, Hleft⟩ | %Hu)
  · subst Hc
    rw [notUnknown.1]
    wp_auto
    iapply HΦ $$ %true
    simp only [↓reduceIte]
    iexact Hleft
  · subst Hf
    rw [notUnknown.2.1]
    wp_auto
    iapply HΦ $$ %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    iexact Hleft
  · subst Hu
    rw [notUnknown.2.2]
    wp_auto
    unfold isStop
    wp_apply Hstop as %Hfalse
    exact Hfalse.elim

/-- `call` answers the request `requestId` on `w` as `procedure` says. -/
abbrev Answers (s w : Loc) (procedure : Shop.ShopProcedure) (call : Expr) : Prop :=
  ∀ requestId : ReqId,
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.shop ∗
        isServer settings provider initial names s ∗ ownWriter w .initial ∗
        (app settings provider initial).remaining names.app requestId procedure }}
      call
    {{ (response : Response), RET #(); ownWriter w response ∗ ⌜response.Valid⌝ ∗
        (app settings provider initial).remaining names.app requestId (.respond response) }}

/-- `refuse` commits a transaction that has only read, and by what it has read, the action is
refused. -/
theorem wp_refuse (s w : Loc) (requestId : ReqId) (action : Shop.Action)
    (next : Shop.Result → Shop.ShopProcedure) (t : w64) (txn : KvTxn)
    (commits : CommitsOwn (Shop.Step settings) (Shop.Stores settings) txn action .refused)
    (refused : next .refused = .respond Shop.Result.refused.response)
    (unavailable : next .unavailable = .respond Shop.Result.unavailable.response) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.shop ∗
        isServer settings provider initial names s ∗ ownWriter w .initial ∗ kvTxn t txn ∗
        (app settings provider initial).remaining names.app requestId (Shop.act action next) }}
      (App (App (Val (s @!! go.GoType.PointerType Server.ty @!! go!"refuse")) (Val #w)) (Val #t))
    {{ (response : Response), RET #(); ownWriter w response ∗ ⌜response.Valid⌝ ∗
        (app settings provider initial).remaining names.app requestId (.respond response) }} := by
  wp_start as ⟨#Hserver, Hw, Ht, Hleft⟩
  unfold Shop.act
  wp_auto
  wp_apply wp_commit settings provider initial names s requestId action _ t txn .refused commits
    $$ [$Hpkg $Hserver $Ht $Hleft] as %committed Hleft
  cases committed with
  | false =>
    wp_auto
    wp_apply wp_unavailable $$ [$Hw] as Hw
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [unavailable]
    iapply HΦ $$ %Shop.Result.unavailable.response
    iframe
    ipureintro; decide
  | true =>
    wp_auto
    wp_apply wp_forbid $$ [$Hw] as Hw
    simp only [↓reduceIte]
    rw [refused]
    iapply HΦ $$ %Shop.Result.refused.response
    iframe
    ipureintro; decide

omit [HasExt tcpExt] [HasExt kvExt] [HasExt dialExt] package_sem in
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

/-- `tenantOf` reads the tenant of the user who has the session `token`, if there is one. -/
theorem wp_tenantOf (t : w64) (token : GoString) :
    {{ inDatabase (GF := GF) settings provider initial names ∗ callsInv Shop.State names ∗
        (app settings provider initial).isApp names.app ∗ kvTxn t {} }}
      (App (App (Val (@! tenantOf)) (Val #t)) (Val #token))
    {{ (tenant : Option GoString) (txn : KvTxn),
        RET (PairV #(tenant.getD (go!"")) #tenant.isSome);
        kvTxn t txn ∗ ⌜Shop.ReadsTenant settings txn token tenant⌝ }} := by
  wp_start as ⟨#Hdb, #Hcalls, #Happ, Ht⟩
  wp_auto
  rw [show (go!"sessions" : GoString) = ascii "sessions" from rfl,
    show (go!"tenants" : GoString) = ascii "tenants" from rfl]
  wp_apply kv.wp_GetOwn names (Shop.Stores settings) $$ [$Hdb $Hcalls $Happ $Ht] as %session Ht
  have noTenant : (PairV #(go!"") #false : val) =
      PairV #((none : Option GoString).getD (go!"")) #(none : Option GoString).isSome := rfl
  cases Hsession : session.join with
  | none =>
    simp only [Option.isSome_none, Option.getD_none]
    wp_auto
    rw [noTenant]
    iapply HΦ $$ %none %_
    iframe Ht
    ipureintro; exact Shop.readsTenant_closed (by rw [Hsession]; rfl)
  | some value =>
    simp only [Option.isSome_some, Option.getD_some]
    wp_auto
    by_cases Hempty : value = []
    · rw [decide_true_of Hempty]
      wp_auto
      rw [noTenant]
      iapply HΦ $$ %none %_
      iframe Ht
      ipureintro; exact Shop.readsTenant_closed (by rw [Hsession]; exact Hempty)
    rw [decide_false_of Hempty]
    wp_auto
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hlen
    rw [slice_from_one Hlen Hempty]
    wp_auto
    wp_apply kv.wp_GetOwn names (Shop.Stores settings) $$ [$Hdb $Hcalls $Happ $Ht] as %tenant Ht
    iapply HΦ $$ %tenant.join %_
    iframe Ht
    ipureintro; exact Shop.readsTenant_open Hsession Hempty

/-! ## The handlers -/

theorem wp_login (s w : Loc) (user password : GoString) :
    Answers (GF := GF) settings provider initial names s w (Shop.actOnce (.login user password))
      (App (App (App (Val (s @!! go.GoType.PointerType Server.ty @!! go!"login")) (Val #w))
        (Val #user)) (Val #password)) := by
  intro requestId
  wp_start as ⟨#Hserver, Hw, Hleft⟩
  icases isServer_db settings provider initial names s $$ Hserver with ⟨#Happ, #Hcalls, #Hdb⟩
  icases isServer_newToken settings provider initial names s $$ Hserver
    with ⟨%server, #Hs, #HnewToken⟩
  ihave #Hfields := Hs
  iStructNamed Hfields
  unfold Shop.actOnce
  wp_auto
  rw [show (go!"passwords" : GoString) = ascii "passwords" from rfl,
    show (go!"sessions" : GoString) = ascii "sessions" from rfl,
    show (go!"+" : GoString) = ascii "+" from rfl]
  unfold examples.docs.isTokenSource
  wp_apply HnewToken as %token %Htoken
  wp_apply kv.wp_Begin as %t Ht
  wp_apply kv.wp_GetOwn names (Shop.Stores settings) $$ [$Hdb $Hcalls $Happ $Ht] as %expected Ht
  cases Hexpected : expected.join with
  | none =>
    simp only [Option.isSome_none, Option.getD_none]
    wp_auto
    wp_apply wp_refuse settings provider initial names s w requestId (.login user password) _ t _
      (Shop.commits_loginRefused (by rw [Hexpected]; exact fun h => nomatch h)) rfl rfl
      $$ [$Hpkg $Hserver $Hw $Ht $Hleft] as %response Hanswer
    iapply HΦ $$ Hanswer
  | some right =>
    simp only [Option.isSome_some, Option.getD_some]
    wp_auto
    by_cases Hpassword : password = right
    case neg =>
      rw [decide_false_of Hpassword]
      wp_auto
      wp_apply wp_refuse settings provider initial names s w requestId (.login user password) _ t _
        (Shop.commits_loginRefused
          (by rw [Hexpected]; exact fun h => Hpassword (Option.some.inj h).symm)) rfl rfl
        $$ [$Hpkg $Hserver $Hw $Ht $Hleft] as %response Hanswer
      iapply HΦ $$ Hanswer
    rw [decide_true_of Hpassword]
    subst Hpassword
    wp_auto
    wp_apply kv.wp_GetOwn names (Shop.Stores settings) $$ [$Hdb $Hcalls $Happ $Ht] as %used Ht
    cases Hused : used.join.isSome with
    | true =>
      wp_auto
      unfold Shop.act
      wp_apply kv.wp_Abort $$ [$Ht]
      imod App.refuseOwn names (Shop.Stores settings) requestId _ _ .unavailable
        (fun _ => .unavailable) $$ Hdb Hcalls Happ Hleft with Hleft
      wp_apply wp_unavailable $$ [$Hw] as Hw
      iapply HΦ $$ %Shop.Result.unavailable.response
      iframe
      ipureintro; decide
    | false =>
      wp_auto
      wp_apply kv.wp_Put $$ [$Ht] as Ht
      unfold Shop.act
      wp_apply wp_commit settings provider initial names s requestId (.login user password) _ t _
        (.issued token) (Shop.commits_login Hexpected (by simpa using Hused))
        $$ [$Hpkg $Hserver $Ht $Hleft] as %committed Hleft
      cases committed with
      | false =>
        wp_auto
        wp_apply wp_unavailable $$ [$Hw] as Hw
        iapply HΦ $$ %Shop.Result.unavailable.response
        iframe
        ipureintro; decide
      | true =>
        wp_auto
        have Hvalid := response_valid (.issued token) (fun _ h => by cases h; exact Htoken)
        have Hname : Bytes.toLower go!"Set-Cookie" = ascii "set-cookie" := by decide
        wp_apply wp_ResponseWriter_AddHeader w .initial ⟨go!"Set-Cookie",
          go!"token=" ++ token ++ go!"; Path=/; HttpOnly; SameSite=Strict"⟩
          ((Wandler.Field.addable_lower _).1 (by
            rw [Hname]; exact (Hvalid.2 _ (List.mem_singleton.2 rfl)).1)) $$ [$Hw] as Hw
        rw [Hname]
        wp_apply wp_ResponseWriter_Write $$ [$Hw] as Hw
        iapply HΦ $$ %(Shop.Result.issued token).response
        iframe
        ipureintro; exact Hvalid

theorem wp_logout (s w : Loc) (token : GoString) :
    Answers (GF := GF) settings provider initial names s w (Shop.actOnce (.logout token))
      (App (App (Val (s @!! go.GoType.PointerType Server.ty @!! go!"logout")) (Val #w))
        (Val #token)) := by
  intro requestId
  wp_start as ⟨#Hserver, Hw, Hleft⟩
  icases isServer_db settings provider initial names s $$ Hserver with ⟨#Happ, #Hcalls, #Hdb⟩
  unfold Shop.actOnce
  wp_auto
  rw [show (go!"sessions" : GoString) = ascii "sessions" from rfl]
  wp_apply kv.wp_Begin as %t Ht
  wp_apply kv.wp_GetOwn names (Shop.Stores settings) $$ [$Hdb $Hcalls $Happ $Ht] as %session Ht
  cases Hsession : session.join with
  | none =>
    simp only [Option.isSome_none, Option.getD_none]
    wp_auto
    wp_apply wp_refuse settings provider initial names s w requestId (.logout token) _ t _
      (Shop.commits_logoutRefused (by rw [Hsession]; rfl)) rfl rfl
      $$ [$Hpkg $Hserver $Hw $Ht $Hleft] as %response Hanswer
    iapply HΦ $$ Hanswer
  | some value =>
    simp only [Option.isSome_some, Option.getD_some]
    wp_auto
    by_cases Hempty : value = []
    · rw [decide_true_of Hempty]
      wp_auto
      wp_apply wp_refuse settings provider initial names s w requestId (.logout token) _ t _
        (Shop.commits_logoutRefused (by rw [Hsession]; exact Hempty)) rfl rfl
        $$ [$Hpkg $Hserver $Hw $Ht $Hleft] as %response Hanswer
      iapply HΦ $$ Hanswer
    rw [decide_false_of Hempty]
    wp_auto
    wp_apply kv.wp_Put $$ [$Ht] as Ht
    unfold Shop.act
    wp_apply wp_commit settings provider initial names s requestId (.logout token) _ t _ .loggedOut
      (Shop.commits_logout Hsession Hempty) $$ [$Hpkg $Hserver $Ht $Hleft] as %committed Hleft
    cases committed with
    | false =>
      wp_auto
      wp_apply wp_unavailable $$ [$Hw] as Hw
      iapply HΦ $$ %Shop.Result.unavailable.response
      iframe
      ipureintro; decide
    | true =>
      wp_auto
      wp_apply wp_ResponseWriter_Write $$ [$Hw] as Hw
      iapply HΦ $$ %Shop.Result.loggedOut.response
      iframe
      ipureintro; decide

theorem wp_read (s w : Loc) (token key : GoString) :
    Answers (GF := GF) settings provider initial names s w (Shop.actOnce (.read token key))
      (App (App (App (Val (s @!! go.GoType.PointerType Server.ty @!! go!"read")) (Val #w))
        (Val #token)) (Val #key)) := by
  intro requestId
  wp_start as ⟨#Hserver, Hw, Hleft⟩
  icases isServer_db settings provider initial names s $$ Hserver with ⟨#Happ, #Hcalls, #Hdb⟩
  unfold Shop.actOnce
  wp_auto
  rw [show (go!"amounts/" : GoString) = ascii "amounts/" from rfl,
    show (go!"states/" : GoString) = ascii "states/" from rfl]
  wp_apply kv.wp_Begin as %t Ht
  wp_apply wp_tenantOf settings provider initial names $$ [$Hdb $Hcalls $Happ $Ht]
    as %found %txn ⟨Ht, %Hreads⟩
  cases found with
  | none =>
    simp only [Option.isSome_none, Option.getD_none]
    wp_auto
    wp_apply wp_refuse settings provider initial names s w requestId (.read token key) _ t _
      (Hreads.commits_refused fun _ h => h) rfl rfl
      $$ [$Hpkg $Hserver $Hw $Ht $Hleft] as %response Hanswer
    iapply HΦ $$ Hanswer
  | some tenant =>
    simp only [Option.isSome_some, Option.getD_some]
    wp_auto
    unfold Shop.act
    wp_apply kv.wp_GetOwn names (Shop.Stores settings) $$ [$Hdb $Hcalls $Happ $Ht] as %amount Ht
    wp_apply kv.wp_GetOwn names (Shop.Stores settings) $$ [$Hdb $Hcalls $Happ $Ht] as %text Ht
    wp_apply wp_commit settings provider initial names s requestId (.read token key) _ t _ _
      (Hreads.commits_read key amount text) $$ [$Hpkg $Hserver $Ht $Hleft] as %committed Hleft
    cases committed with
    | false =>
      wp_auto
      wp_apply wp_unavailable $$ [$Hw] as Hw
      iapply HΦ $$ %Shop.Result.unavailable.response
      iframe
      ipureintro; decide
    | true =>
    simp only [↓reduceIte]
    cases Hamount : amount.join with
    | none =>
      simp only [Option.isSome_none, Option.getD_none]
      wp_auto
      wp_apply wp_ResponseWriter_WriteHeader w _ 404 (by omega) $$ [$Hw] as Hw
      wp_apply wp_ResponseWriter_Write $$ [$Hw] as Hw
      iapply HΦ $$ %Shop.Result.missing.response
      iframe
      ipureintro; decide
    | some placedAmount =>
      simp only [Option.isSome_some, Option.getD_some]
      wp_auto
      generalize text.join = text
      have isOrder (state : Shop.OrderState) (isText : text.getD [] = state.text) :
          Shop.readResult (some placedAmount) text = .order ⟨placedAmount, state⟩ := by
        simp only [Shop.readResult, isText, Shop.orderStateOf_text]
      wp_if_destruct
      · rw [Hif, isOrder .placed Hif]
        wp_apply wp_ResponseWriter_Write $$ [$Hw] as Hw
        iapply HΦ $$ %(Shop.Result.order ⟨placedAmount, .placed⟩).response
        iframe
        ipureintro; exact response_valid _ fun _ h => nomatch h
      wp_if_destruct
      · rw [Hif, isOrder (.settled .paid) Hif]
        wp_apply wp_ResponseWriter_Write $$ [$Hw] as Hw
        iapply HΦ $$ %(Shop.Result.order ⟨placedAmount, (.settled .paid)⟩).response
        iframe
        ipureintro; exact response_valid _ fun _ h => nomatch h
      wp_if_destruct
      · rw [Hif, isOrder (.settled .declined) Hif]
        wp_apply wp_ResponseWriter_Write $$ [$Hw] as Hw
        iapply HΦ $$ %(Shop.Result.order ⟨placedAmount, (.settled .declined)⟩).response
        iframe
        ipureintro; exact response_valid _ fun _ h => nomatch h
      · rename_i notPlaced notPaid
        have isNone : Shop.readResult (some placedAmount) text = .unavailable := by
          simp only [Shop.readResult, Shop.orderStateOf_of_ne notPlaced notPaid Hif]
        rw [isNone]
        wp_apply wp_unavailable $$ [$Hw] as Hw
        iapply HΦ $$ %Shop.Result.unavailable.response
        iframe
        ipureintro; decide

end proof

end github_com.iasakura.wandler.examples.shop

end Perennial
