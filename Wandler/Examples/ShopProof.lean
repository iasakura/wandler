/-
The handlers of examples/shop/shop.go follow the model of `Wandler/Examples/Shop.lean`: the
invariant of the server, and the routes that only use the database.

The server keeps nothing in memory. Nobody owns the state of the model: it is in an invariant with
what the database holds (`ownInDatabase`), and `Shop.Stores` says how the two agree. A handler first
reads the clock (`wp_look`), which the model lets show any time. It takes its action at the step at
which its transaction commits (`wp_transact`). If each try fails, the action has the result
`unavailable`.

The route `PUT /orders/{key}`, and the server as a whole, are in
`Wandler/Examples/ShopOrderProof.lean`.
-/
module

public import Wandler.App.Mux
public import Wandler.Examples.DocsProof
public import Wandler.Examples.ShopTransactions
public import Wandler.Proof.Clock
public import Wandler.Proof.Health
public import Wandler.Proof.Input
public import Wandler.Proof.Json.Value
public import Wandler.Proof.Number
public import Wandler.Proof.Observe
public import Wandler.Proof.Retry
public import Wandler.Proof.Secret
public import Wandler.Service.JobsKv
public import Wandler.Service.JobsRetry
public import Wandler.GeneratedProof.github_com.iasakura.wandler.examples.shop

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.iasakura.wandler.examples.shop

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt kvExt] [HasExt dialExt]
variable [HasExt secretExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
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

variable (settings : Shop.Settings) (provider : Shop.Provider) (initial : Shop.State) (names : JobNames)

/-- The application that the server follows. -/
abbrev app : Wandler.App := Shop.app settings provider initial

/-- The state of the shop is in the database. -/
abbrev inDatabase : IProp GF :=
  jobsInDatabase initial (Shop.Step settings) (routedProcedure (Shop.routes provider))
    (Shop.jobProcedure provider) names (Shop.Stores settings)

/-- The calls of the model are the connections that the servers open. -/
abbrev callsMade : IProp GF :=
  callsInv (WithJobs Shop.State Shop.OrderJob (CallResult Shop.Result)) names.calls

/-- `procedure` is left to do for `actor`, a request or a job. -/
abbrev left (actor : Actor) (procedure : Shop.ShopProcedure) : IProp GF :=
  actorLeft initial (Shop.Step settings) (routedProcedure (Shop.routes provider))
    (Shop.jobProcedure provider) names actor procedure

/-- For a request this is what the proofs of `Wandler/App/Mux.lean` call `remaining`. -/
theorem left_request (requestId : ReqId) (procedure : Shop.ShopProcedure) :
    (app settings provider initial).remaining names.calls.app requestId procedure =
      left (GF := GF) settings provider initial names (.request requestId) procedure := rfl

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
      method go!"serveList", method go!"serveHealth"]
    (Shop.routes provider)

/-- `p` has the address and the key of `provider`. The model does not say whether there is TLS: the record of
the connections has what is inside. -/
def Provider.Is (p : Provider) (provider : Shop.Provider) : Prop :=
  p.Address' = provider.address ∧ p.Key' = provider.key

/-- `s` is a server for the model whose state is in the database. -/
def isServer (s : Loc) : IProp GF :=
  iprop(∃ (server : Server),
    "#Hs" ∷ s ↦□ server ∗
    "%Hprovider" ∷ ⌜server.provider'.Is provider⌝ ∗
    "%Hlifetime" ∷ ⌜uint.nat server.lifetime' = settings.lifetime ∧ settings.lifetime < 2 ^ 63⌝ ∗
    "#HnewToken" ∷ examples.docs.isTokenSource server.newToken' ∗
    "#Hstop" ∷ isStop server.stop' ∗
    "#Hhealth" ∷ wandler.isHealth server.health' ∗
    "#Hmux" ∷ wandler.isMux server.mux' ((serverRoutes (GF := GF) provider s).map
      (Route.map (·.1))) ∗
    "#Happ" ∷ (app settings provider initial).isApp names.calls.app ∗
    "#Hcalls" ∷ callsMade names ∗
    "#Hdb" ∷ inDatabase settings provider initial names)

instance isServer_persistent (s : Loc) :
    Persistent (isServer (GF := GF) settings provider initial names s) := by
  unfold isServer named; infer_instance

/-- What a proof about a transaction needs. -/
theorem isServer_db (s : Loc) :
    ⊢ isServer (GF := GF) settings provider initial names s -∗
      (app settings provider initial).isApp names.calls.app ∗ callsMade names ∗
        inDatabase settings provider initial names := by
  iintro #Hserver
  unfold isServer
  iNamed Hserver
  iframe #

theorem isServer_newToken (s : Loc) :
    ⊢ isServer (GF := GF) settings provider initial names s -∗
      ∃ server : Server, s ↦□ server ∗ examples.docs.isTokenSource server.newToken' ∗
        ⌜uint.nat server.lifetime' = settings.lifetime ∧ settings.lifetime < 2 ^ 63⌝ := by
  iintro #Hserver
  unfold isServer
  iNamed Hserver
  iexists server
  iframe #
  ipureintro; exact Hlifetime

theorem isServer_provider (s : Loc) :
    ⊢ isServer (GF := GF) settings provider initial names s -∗
      ∃ server : Server, s ↦□ server ∗ ⌜server.provider'.Is provider⌝ := by
  iintro #Hserver
  unfold isServer
  iNamed Hserver
  iexists server
  iframe #
  ipureintro; exact Hprovider

theorem isServer_health (s : Loc) :
    ⊢ isServer (GF := GF) settings provider initial names s -∗
      ∃ server : Server, s ↦□ server ∗ wandler.isHealth server.health' := by
  iintro #Hserver
  unfold isServer
  iNamed Hserver
  iexists server
  iframe #

/-! ## Responses -/

theorem response_valid (result : Shop.Result)
    (isToken : ∀ token : Shop.Token, result = .issued token → token.all Byte.isToken) :
    result.response.Valid := by
  cases result with
  | issued token => exact examples.docs.loggedIn_valid token (isToken token rfl)
  | order _ | page _ =>
    exact ⟨⟨(by decide : 200 ≤ 200), (by decide : 200 ≤ 599), fun h => nomatch h⟩,
      fun _ h => nomatch h⟩
  | settled outcome => cases outcome <;> decide
  | charge _ =>
    exact ⟨⟨(by decide : 200 ≤ 202), (by decide : 202 ≤ 599), fun h => nomatch h⟩,
      fun _ h => nomatch h⟩
  | time _ => exact (by decide : Shop.Result.unavailable.response.Valid)
  | _ => decide

/-- The time that a response shows is a field that a response may have. -/
theorem timeField_valid (now : Shop.Seconds) : (Shop.timeField now).Addable ∧
    Bytes.toLower (Shop.timeField now).name = (Shop.timeField now).name := by
  refine ⟨⟨⟨List.cons_ne_nil _ _, rfl, ?_, trim_digits fun _ => Bytes.ofNat_digit⟩, rfl⟩, rfl⟩
  refine List.all_eq_true.2 fun byte mem => ?_
  have digit := Bytes.ofNat_digit mem
  simp only [Byte.isDigit, Bool.and_eq_true, decide_eq_true_eq] at digit
  simp only [Byte.isFieldValue, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem responseAt_valid (result : Shop.Result) (now : Shop.Seconds)
    (isToken : ∀ token : Shop.Token, result = .issued token → token.all Byte.isToken) :
    (result.responseAt now).Valid := by
  have valid := response_valid result isToken
  refine ⟨valid.1, fun field mem => ?_⟩
  rcases List.mem_cons.1 mem with rfl | mem
  · exact timeField_valid now
  · exact valid.2 field mem

/-- What the response has when the clock has been read, and nothing else has been written. -/
def timed (now : Shop.Seconds) : Response :=
  { status := 200, fields := [Shop.timeField now], body := [] }

theorem wp_forbid (w : Loc) (fields : List Wandler.Field) :
    {{ (ownWriter w { status := 200, fields := fields, body := [] } : IProp GF) }}
      (App (Val (@! forbid)) (Val #w))
    {{ RET #(); ownWriter w ⟨403, fields, ascii "Forbidden\n"⟩ }} := by
  wp_start as Hw
  wp_auto
  wp_apply wp_ResponseWriter_WriteHeader w _ 403 (by omega) $$ [$Hw] as Hw
  wp_apply wp_ResponseWriter_Write $$ [$Hw] as Hw
  rw [show (⟨403, fields, ascii "Forbidden\n"⟩ : Response) =
    { status := 403, fields := fields, body := [] ++ go!"Forbidden\n" } from rfl]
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

theorem wp_unavailable (w : Loc) (now : Shop.Seconds) :
    {{ (ownWriter w (timed now) : IProp GF) }} (App (Val (@! unavailable)) (Val #w))
    {{ RET #(); ownWriter w (Shop.Result.unavailable.responseAt now) }} := by
  wp_start as Hw
  wp_auto
  wp_apply wp_ResponseWriter_WriteHeader w _ 503 (by omega) $$ [$Hw] as Hw
  wp_apply wp_ResponseWriter_Write $$ [$Hw] as Hw
  rw [show Shop.Result.unavailable.responseAt now =
    ⟨503, [Shop.timeField now], [] ++ go!"Service Unavailable\n"⟩ from rfl]
  iapply HΦ $$ Hw

/-- `look` reads the clock, which is the first action of a request. -/
theorem wp_look (w : Loc) (requestId : ReqId) (next : Shop.Seconds → Shop.ShopProcedure) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.shop ∗
        inDatabase settings provider initial names ∗ callsMade names ∗
        (app settings provider initial).isApp names.calls.app ∗ ownWriter w .initial ∗
        left settings provider initial names (.request requestId) (Shop.atTime next) }}
      (App (Val (@! look)) (Val #w))
    {{ (now : w64), RET #now; ⌜uint.nat now < 2 ^ 63⌝ ∗ ownWriter w (timed (uint.nat now)) ∗
        left settings provider initial names (.request requestId) (next (uint.nat now)) }} := by
  wp_start as ⟨#Hdb, #Hcalls, #Happ, Hw, Hleft⟩
  wp_auto
  wp_apply clock.wp_Unix as %now %Hnow
  unfold Shop.atTime Shop.act
  imod App.refuseAs names (Shop.Stores settings) (.request requestId) _ _ (.time (uint.nat now))
    (fun _ => .clock) $$ Hdb Hcalls Happ Hleft with Hleft
  wp_apply wp_FormatUint
  have Hname : Bytes.toLower go!"Shop-Time" = ascii "shop-time" := by decide
  wp_apply wp_ResponseWriter_AddHeader w .initial ⟨go!"Shop-Time", Bytes.ofNat (uint.nat now)⟩
    ((Wandler.Field.addable_lower _).1 (by rw [Hname]; exact (timeField_valid _).1))
    $$ [$Hw] as Hw
  rw [Hname]
  iapply HΦ $$ %now
  iframe
  ipureintro; exact Hnow

/-! ## Transactions -/

/-- `transact` takes the action `action` at the step at which a transaction that `f` has built
commits, for a request or a job. If no try commits, the action has the result `unavailable`.
`transact` does not return when the database cannot say whether a try has committed: the transaction
is then in doubt, and the action is taken if the database commits it later. Each run of `f` begins
with `before` and a new transaction, and if it returns true, the transaction is the action, with
some result, and `f` has found out `after result`. -/
theorem wp_transact (s : Loc) (actor : Actor) (action : Shop.Action)
    (next : Shop.Result → Shop.ShopProcedure) (f : GoFunc) (before : IProp GF)
    (after : Shop.Result → IProp GF) (again : ∀ result : Shop.Result, after result ⊢ before) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.shop ∗
        isServer settings provider initial names s ∗
        left settings provider initial names actor (Shop.act action next) ∗ before ∗
        □ (∀ t : w64, {{ before ∗ kvTxn t {} }} (App (Val #f) (Val #t))
          {{ (ok : Bool) (txn : KvTxn), RET #ok; kvTxn t txn ∗
            if ok then ∃ result : Shop.Result,
              ⌜CommitsOwn (Shop.Step settings) (Shop.Stores settings) txn action result⌝ ∗ after result
            else before }}) }}
      (App (Val (s @!! go.GoType.PointerType Server.ty @!! go!"transact")) (Val #f))
    {{ (committed : Bool), RET #committed;
        if committed then ∃ result : Shop.Result,
          left settings provider initial names actor (next result) ∗ after result
        else left settings provider initial names actor (next .unavailable) }} := by
  wp_start as ⟨#Hserver, Hleft, Hbefore, #Hf⟩
  unfold isServer
  iNamed Hserver
  ihave #Hfields := Hs
  iStructNamed Hfields
  unfold Shop.act
  wp_auto
  ipersist f
  wp_apply kv.retry.wp_DoAs names (Shop.Stores settings) actor action _ _ _
    iprop(before ∗ ∃ isRetry : Bool, isRetry_ptr ↦ isRetry)
    (fun result => iprop(after result ∗ ∃ isRetry : Bool, isRetry_ptr ↦ isRetry))
    (fun result => by
      iintro ⟨Hafter, $⟩
      iapply again result $$ Hafter)
    $$ [$Hdb $Hcalls $Happ $Hleft $Hbefore isRetry] as %outcome Hout
  · iframe
    iintro !> %t %Ψ !> ⟨⟨Hbefore, %isRetry, isRetry⟩, Ht⟩ HΨ
    rw [← recv_eq_func_mk BAnon (BNamed "t")]
    wp_call
    wp_auto
    cases isRetry <;> wp_auto
    rotate_left
    wp_apply observe.wp_Event
    all_goals
      wp_apply Hf $$ [$Hbefore $Ht] as %ok %txn ⟨Ht, Hout⟩
      iapply HΨ
      iframe Ht
      cases ok
      · simp only [Bool.false_eq_true, ↓reduceIte]
        iframe
      · simp only [↓reduceIte]
        icases Hout with ⟨%result, %commits, Hafter⟩
        iexists result
        iframe
        ipureintro; exact commits
  have notFailed : decide (kvCommitted = W64 0) = false ∧ decide (kvFailed = W64 0) = true ∧
      decide (retryRefused = W64 0) = false ∧ decide (kvUnknown = W64 0) = false := by decide
  icases Hout with (⟨%Hc, Hout⟩ | ⟨%Hf, Hleft, -⟩ | %Hu)
  · subst Hc
    rw [notFailed.1]
    wp_auto
    iapply HΦ $$ %true
    simp only [↓reduceIte]
    icases Hout with ⟨%result, Hleft, Hafter, -⟩
    iexists result
    iframe
  · imod App.refuseAs names (Shop.Stores settings) actor _ _ .unavailable
      (fun _ => .unavailable) $$ Hdb Hcalls Happ Hleft with Hleft
    rcases Hf with rfl | rfl
    · rw [notFailed.2.1]
      wp_auto
      wp_apply observe.wp_Event
      iapply HΦ $$ %false
      simp only [Bool.false_eq_true, ↓reduceIte]
      iexact Hleft
    · rw [notFailed.2.2.1]
      wp_auto
      iapply HΦ $$ %false
      simp only [Bool.false_eq_true, ↓reduceIte]
      iexact Hleft
  · subst Hu
    rw [notFailed.2.2.2]
    wp_auto
    unfold isStop
    wp_apply Hstop as %Hfalse
    exact Hfalse.elim

/-- `call` answers the request `requestId` on `w`, which shows the time `now`, with the result of the
action `action`. -/
abbrev Answers (s w : Loc) (now : Shop.Seconds) (action : Shop.Action) (call : Expr) : Prop :=
  ∀ requestId : ReqId,
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.shop ∗
        isServer settings provider initial names s ∗ ownWriter w (timed now) ∗
        left settings provider initial names (.request requestId) (Shop.answer now action) }}
      call
    {{ (response : Response), RET #(); ownWriter w response ∗ ⌜response.Valid⌝ ∗
        left settings provider initial names (.request requestId) (.respond response) }}

omit [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt kvExt] [HasExt dialExt]
  [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] go_gctx hG sem package_sem in
/-- `ParseUint` reads the number that is there. -/
theorem parsed_number {digits : GoString} {number : w64} {ok : Bool}
    (parsed : if ok then digits ≠ [] ∧ digits.all Byte.isDigit = true ∧
        uint.nat number = decimalOf digits ∧ uint.nat number ≤ uint.nat (W64 18446744073709551615)
      else digits = [] ∨ digits.all Byte.isDigit = false ∨
        uint.nat (W64 18446744073709551615) < decimalOf digits)
    {ends : Nat} (isNumber : digits = Bytes.ofNat ends) (fits : ends < 2 ^ 64) :
    uint.nat number = ends := by
  subst isNumber
  rw [decimalOf_ofNat, ofNat_all_digits] at parsed
  cases ok with
  | true => exact parsed.2.2.1
  | false =>
    have limit : uint.nat (W64 18446744073709551615) = 2 ^ 64 - 1 := by decide
    rcases parsed with none | notDigits | over
    · exact absurd none (Bytes.ofNat_ne_nil ends)
    · cases notDigits
    · rw [limit] at over; omega

/-- `userOf` finds the user who has the session `token`, if there is one. It ends a session that is
over. -/
theorem wp_userOf (t : w64) (token : GoString) (now : w64) :
    {{ inDatabase (GF := GF) settings provider initial names ∗ callsMade names ∗
        (app settings provider initial).isApp names.calls.app ∗ kvTxn t {} }}
      (App (App (App (Val (@! userOf)) (Val #t)) (Val #token)) (Val #now))
    {{ (user : Option GoString) (txn : KvTxn),
        RET (PairV #(user.getD (go!"")) #user.isSome);
        kvTxn t txn ∗ ⌜Shop.FindsUser settings txn token (uint.nat now) user⌝ }} := by
  wp_start as ⟨#Hdb, #Hcalls, #Happ, Ht⟩
  wp_auto
  wp_apply secret.wp_Digest
  rw [show (go!"sessions" : GoString) = ascii "sessions" from rfl]
  wp_apply kv.wp_GetAs names (Shop.Stores settings) $$ [$Hdb $Hcalls $Happ $Ht] as %row Ht
  have noUser : (PairV #(go!"") #false : val) =
      PairV #((none : Option GoString).getD (go!"")) #(none : Option GoString).isSome := rfl
  wp_apply wp_Cut as %digits %user %isOpen %cut
  cases isOpen with
  | false =>
    wp_auto
    rw [noUser]
    iapply HΦ $$ %none %_
    iframe Ht
    ipureintro; exact Shop.findsUser_closed cut _
  | true =>
    wp_auto
    wp_apply wp_ParseUint as %ends %ok %parsed
    wp_if_destruct
    · wp_apply kv.wp_Put $$ [$Ht] as Ht
      rw [noUser]
      iapply HΦ $$ %none %_
      iframe Ht
      ipureintro
      exact Shop.findsUser_over cut fun ends' isNumber fits =>
        parsed_number parsed isNumber fits ▸ Int.ofNat_le.1 Hif
    · rw [show (PairV #user #true : val) =
        PairV #((some user).getD (go!"")) #(some user).isSome from rfl]
      iapply HΦ $$ %(some user) %_
      iframe Ht
      ipureintro
      exact Shop.findsUser_open cut (ends := uint.nat ends)
        (fun ends' isNumber fits => (parsed_number parsed isNumber fits).symm)
        (Nat.lt_of_not_le fun over => Hif (Int.ofNat_le.2 over))

/-- `tenantOf` reads the tenant of the user who has the session `token`, if there is one. -/
theorem wp_tenantOf (t : w64) (token : GoString) (now : w64) :
    {{ inDatabase (GF := GF) settings provider initial names ∗ callsMade names ∗
        (app settings provider initial).isApp names.calls.app ∗ kvTxn t {} }}
      (App (App (App (Val (@! tenantOf)) (Val #t)) (Val #token)) (Val #now))
    {{ (tenant : Option GoString) (txn : KvTxn),
        RET (PairV #(tenant.getD (go!"")) #tenant.isSome);
        kvTxn t txn ∗ ⌜Shop.FindsTenant settings txn token (uint.nat now) tenant⌝ }} := by
  wp_start as ⟨#Hdb, #Hcalls, #Happ, Ht⟩
  wp_auto
  wp_apply wp_userOf settings provider initial names $$ [$Hdb $Hcalls $Happ $Ht]
    as %user %txn ⟨Ht, %Hfinds⟩
  cases user with
  | none =>
    simp only [Option.isSome_none, Option.getD_none]
    wp_auto
    rw [show (PairV #(go!"") #false : val) =
      PairV #((none : Option GoString).getD (go!"")) #(none : Option GoString).isSome from rfl]
    iapply HΦ $$ %none %_
    iframe Ht
    ipureintro; exact Hfinds.noTenant
  | some user =>
    simp only [Option.isSome_some, Option.getD_some]
    wp_auto
    rw [show (go!"tenants" : GoString) = ascii "tenants" from rfl]
    wp_apply kv.wp_GetAs names (Shop.Stores settings) $$ [$Hdb $Hcalls $Happ $Ht] as %tenant Ht
    iapply HΦ $$ %tenant.join %_
    iframe Ht
    ipureintro; exact Hfinds.tenant tenant

/-! ## The handlers -/

theorem wp_login (s w : Loc) (user password : GoString) (now : w64) (Hnow : uint.nat now < 2 ^ 63) :
    Answers (GF := GF) settings provider initial names s w (uint.nat now)
      (.login user password (uint.nat now))
      (App (App (App (App (Val (s @!! go.GoType.PointerType Server.ty @!! go!"login")) (Val #w))
        (Val #user)) (Val #password)) (Val #now)) := by
  intro requestId
  wp_start as ⟨#Hserver, Hw, Hleft⟩
  icases isServer_db settings provider initial names s $$ Hserver with ⟨#Happ, #Hcalls, #Hdb⟩
  icases isServer_newToken settings provider initial names s $$ Hserver
    with ⟨%server, #Hs, #HnewToken, %Hlifetime⟩
  ihave #Hfields := Hs
  iStructNamed Hfields
  unfold Shop.answer
  wp_auto
  unfold examples.docs.isTokenSource
  wp_apply HnewToken as %token %Htoken
  wp_apply secret.wp_Digest
  ipersist user
  ipersist password
  ipersist now
  ipersist token
  ipersist digest
  ipersist s
  ihave Hfound : (∃ isRight : Bool, isRight_ptr ↦ isRight : IProp GF) $$ [isRight]
  · iexists _
    iframe
  wp_apply wp_transact settings provider initial names s (.request requestId)
    (.login user password (uint.nat now)) _ _
    iprop(∃ isRight : Bool, isRight_ptr ↦ isRight)
    (fun result => iprop(∃ isRight : Bool, isRight_ptr ↦ isRight ∗
      ⌜result = if isRight then .issued token else .refused⌝))
    (fun result => by iintro ⟨%isRight, isRight, -⟩; iexists isRight; iframe)
    $$ [$Hpkg $Hserver $Hleft $Hfound] as %committed Hout
  · iintro !> %t %Ψ !> ⟨⟨%before, isRight⟩, Ht⟩ HΨ
    rw [← recv_eq_func_mk BAnon (BNamed "t")]
    wp_call
    wp_auto
    rw [show (go!"passwords" : GoString) = ascii "passwords" from rfl,
      show (go!"sessions" : GoString) = ascii "sessions" from rfl]
    wp_apply kv.wp_GetAs names (Shop.Stores settings) $$ [$Hdb $Hcalls $Happ $Ht] as %stored Ht
    cases Hstored : stored.join with
    | none =>
      simp only [Option.isSome_none, Option.getD_none]
      wp_apply secret.wp_Fits
      -- whatever the answer is, nobody has the name
      cases Secret.fits _ password
      all_goals
        wp_auto
        iapply HΨ $$ %true %_
        iframe Ht
        simp only [↓reduceIte]
        iexists _
        isplitr
        · ipureintro
          exact Shop.commits_loginRefused (fun _ here => nomatch Hstored.symm.trans here) _
        iexists _
        iframe isRight
        ipureintro; rfl
    | some text =>
      simp only [Option.isSome_some, Option.getD_some]
      wp_apply secret.wp_Fits
      cases Hfits : Secret.fits text password with
      | false =>
        wp_auto
        iapply HΨ $$ %true %_
        iframe Ht
        simp only [↓reduceIte]
        iexists _
        isplitr
        · ipureintro
          exact Shop.commits_loginRefused
            (fun _ here => by cases Hstored.symm.trans here; exact Hfits) _
        iexists _
        iframe isRight
        ipureintro; rfl
      | true =>
        wp_auto
        wp_apply kv.wp_GetAs names (Shop.Stores settings) $$ [$Hdb $Hcalls $Happ $Ht] as %used Ht
        cases Hused : used.join.isSome with
        | true =>
          wp_auto
          iapply HΨ $$ %false %_
          iframe Ht
          simp only [Bool.false_eq_true, ↓reduceIte]
          iexists _
          iframe isRight
        | false =>
          wp_auto
          wp_apply wp_FormatUint
          have ends : uint.nat (now + server.lifetime') = uint.nat now + settings.lifetime := by
            rw [← Hlifetime.1]
            have := Hlifetime.2
            have := Hlifetime.1
            word
          rw [ends, show Bytes.ofNat (uint.nat now + settings.lifetime) ++ go!" " ++ user =
            Bytes.ofNat (uint.nat now + settings.lifetime) ++ Byte.space :: user by
              rw [List.append_assoc]; rfl]
          wp_apply kv.wp_Put $$ [$Ht] as Ht
          iapply HΨ $$ %true %_
          iframe Ht
          simp only [↓reduceIte]
          iexists _
          isplitr
          · ipureintro
            exact Shop.commits_login Hstored Hfits (by simpa using Hused)
              (Nat.lt_of_lt_of_le (Nat.add_lt_add Hnow Hlifetime.2) (by decide))
          iexists _
          iframe isRight
          ipureintro; rfl
  cases committed with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    wp_auto
    wp_apply wp_unavailable $$ [$Hw] as Hw
    iapply HΦ $$ %(Shop.Result.unavailable.responseAt (uint.nat now))
    iframe
    ipureintro; exact responseAt_valid _ _ fun _ h => nomatch h
  | true =>
    simp only [↓reduceIte]
    icases Hout with ⟨%result, Hleft, %isRight, isRight, %Hresult⟩
    subst Hresult
    cases isRight with
    | false =>
      wp_auto
      unfold timed
      wp_apply wp_forbid w [Shop.timeField (uint.nat now)] $$ [$Hw] as Hw
      iapply HΦ $$ %(Shop.Result.refused.responseAt (uint.nat now))
      iframe
      ipureintro; exact responseAt_valid _ _ fun _ h => nomatch h
    | true =>
      wp_auto
      have Hvalid := responseAt_valid (.issued token) (uint.nat now)
        (fun _ h => by cases h; exact Htoken)
      have Hname : Bytes.toLower go!"Set-Cookie" = ascii "set-cookie" := by decide
      wp_apply wp_ResponseWriter_AddHeader w (timed (uint.nat now)) ⟨go!"Set-Cookie",
        go!"token=" ++ token ++ go!"; Path=/; HttpOnly; SameSite=Strict"⟩
        ((Wandler.Field.addable_lower _).1 (by
          rw [Hname]; exact (Hvalid.2 _ (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl))).1))
        $$ [$Hw] as Hw
      rw [Hname]
      wp_apply wp_ResponseWriter_Write $$ [$Hw] as Hw
      iapply HΦ $$ %((Shop.Result.issued token).responseAt (uint.nat now))
      iframe
      ipureintro; exact Hvalid

theorem wp_logout (s w : Loc) (token : GoString) (now : w64) :
    Answers (GF := GF) settings provider initial names s w (uint.nat now)
      (.logout token (uint.nat now))
      (App (App (App (Val (s @!! go.GoType.PointerType Server.ty @!! go!"logout")) (Val #w))
        (Val #token)) (Val #now)) := by
  intro requestId
  wp_start as ⟨#Hserver, Hw, Hleft⟩
  icases isServer_db settings provider initial names s $$ Hserver with ⟨#Happ, #Hcalls, #Hdb⟩
  unfold Shop.answer
  wp_auto
  ipersist token
  ipersist now
  ihave Hfound : (∃ found : Bool, found_ptr ↦ found : IProp GF) $$ [found]
  · iexists _
    iframe
  wp_apply wp_transact settings provider initial names s (.request requestId)
    (.logout token (uint.nat now)) _ _
    iprop(∃ found : Bool, found_ptr ↦ found)
    (fun result => iprop(∃ found : Bool, found_ptr ↦ found ∗
      ⌜result = if found then .loggedOut else .refused⌝))
    (fun result => by iintro ⟨%found, found, -⟩; iexists found; iframe)
    $$ [$Hpkg $Hserver $Hleft $Hfound] as %committed Hout
  · iintro !> %t %Ψ !> ⟨⟨%before, found⟩, Ht⟩ HΨ
    rw [← recv_eq_func_mk BAnon (BNamed "t")]
    wp_call
    wp_auto
    wp_apply wp_userOf settings provider initial names $$ [$Hdb $Hcalls $Happ $Ht]
      as %user %txn ⟨Ht, %Hfinds⟩
    cases user with
    | none =>
      simp only [Option.isSome_none]
      wp_auto
      iapply HΨ $$ %true %_
      iframe Ht
      simp only [↓reduceIte]
      iexists _
      isplitr
      · ipureintro; exact Hfinds _ rfl
      iexists _
      iframe found
      ipureintro; rfl
    | some user =>
      simp only [Option.isSome_some]
      wp_auto
      wp_apply secret.wp_Digest
      rw [show (go!"sessions" : GoString) = ascii "sessions" from rfl]
      wp_apply kv.wp_Put $$ [$Ht] as Ht
      iapply HΨ $$ %true %_
      iframe Ht
      simp only [↓reduceIte]
      iexists _
      isplitr
      · ipureintro; exact Hfinds.commits_logout
      iexists _
      iframe found
      ipureintro; rfl
  cases committed with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    wp_auto
    wp_apply wp_unavailable $$ [$Hw] as Hw
    iapply HΦ $$ %(Shop.Result.unavailable.responseAt (uint.nat now))
    iframe
    ipureintro; exact responseAt_valid _ _ fun _ h => nomatch h
  | true =>
    simp only [↓reduceIte]
    icases Hout with ⟨%result, Hleft, %found, found, %Hresult⟩
    subst Hresult
    cases found with
    | false =>
      wp_auto
      unfold timed
      wp_apply wp_forbid w [Shop.timeField (uint.nat now)] $$ [$Hw] as Hw
      iapply HΦ $$ %(Shop.Result.refused.responseAt (uint.nat now))
      iframe
      ipureintro; exact responseAt_valid _ _ fun _ h => nomatch h
    | true =>
      wp_auto
      wp_apply wp_ResponseWriter_Write $$ [$Hw] as Hw
      iapply HΦ $$ %(Shop.Result.loggedOut.responseAt (uint.nat now))
      iframe
      ipureintro; exact responseAt_valid _ _ fun _ h => nomatch h

theorem wp_read (s w : Loc) (token key : GoString) (now : w64) :
    Answers (GF := GF) settings provider initial names s w (uint.nat now)
      (.read token key (uint.nat now))
      (App (App (App (App (Val (s @!! go.GoType.PointerType Server.ty @!! go!"read")) (Val #w))
        (Val #token)) (Val #key)) (Val #now)) := by
  intro requestId
  wp_start as ⟨#Hserver, Hw, Hleft⟩
  icases isServer_db settings provider initial names s $$ Hserver with ⟨#Happ, #Hcalls, #Hdb⟩
  unfold Shop.answer
  wp_auto
  ipersist token
  ipersist key
  ipersist now
  ihave Hfound : (∃ (found isPlaced : Bool) (amount state : GoString), found_ptr ↦ found ∗
      isPlaced_ptr ↦ isPlaced ∗ amount_ptr ↦ amount ∗ state_ptr ↦ state : IProp GF)
    $$ [found isPlaced amount state]
  · iexists _, _, _, _
    iframe
  wp_apply wp_transact settings provider initial names s (.request requestId)
    (.read token key (uint.nat now)) _
    _ iprop(∃ (found isPlaced : Bool) (amount state : GoString), found_ptr ↦ found ∗
      isPlaced_ptr ↦ isPlaced ∗ amount_ptr ↦ amount ∗ state_ptr ↦ state)
    (fun result => iprop(∃ (found : Bool) (amount text : Option GoString) (read state : GoString),
      found_ptr ↦ found ∗ isPlaced_ptr ↦ amount.isSome ∗ amount_ptr ↦ read ∗ state_ptr ↦ state ∗
      ⌜result = if found then Shop.readResult amount text else .refused⌝ ∗
      ⌜found = true → read = amount.getD [] ∧ state = text.getD []⌝))
    (fun result => by
      iintro ⟨%found, %amount, %text, %read, %state, found, isPlaced, amount, state, -⟩
      iexists _, _, _, _
      iframe)
    $$ [$Hpkg $Hserver $Hleft $Hfound] as %committed Hout
  · iintro !> %t %Ψ !> ⟨⟨%found, %isPlaced, %amount, %state, found, isPlaced, amount, state⟩, Ht⟩ HΨ
    rw [← recv_eq_func_mk BAnon (BNamed "t")]
    wp_call
    wp_auto
    rw [show (go!"amounts/" : GoString) = ascii "amounts/" from rfl,
      show (go!"states/" : GoString) = ascii "states/" from rfl]
    wp_apply wp_tenantOf settings provider initial names $$ [$Hdb $Hcalls $Happ $Ht]
      as %tenant %txn ⟨Ht, %Hfinds⟩
    cases tenant with
    | none =>
      simp only [Option.isSome_none, Option.getD_none]
      wp_auto
      iapply HΨ $$ %true %_
      iframe Ht
      simp only [↓reduceIte]
      iexists _
      isplitr
      · ipureintro; exact Hfinds _ ⟨rfl, rfl⟩
      iexists false, (if isPlaced then some [] else none), none, _, _
      rw [show (if isPlaced then some [] else none : Option GoString).isSome = isPlaced by
        cases isPlaced <;> rfl]
      iframe
      ipureintro; exact ⟨rfl, fun h => nomatch h⟩
    | some tenant =>
      simp only [Option.isSome_some, Option.getD_some]
      wp_auto
      wp_apply kv.wp_GetAs names (Shop.Stores settings) $$ [$Hdb $Hcalls $Happ $Ht] as %stored Ht
      wp_apply kv.wp_GetAs names (Shop.Stores settings) $$ [$Hdb $Hcalls $Happ $Ht] as %text Ht
      iapply HΨ $$ %true %_
      iframe Ht
      simp only [↓reduceIte]
      iexists _
      isplitr
      · ipureintro; exact Hfinds.commits_read key stored text
      iexists true, stored.join, text.join, _, _
      iframe
      ipureintro; exact ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩
  cases committed with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    wp_auto
    wp_apply wp_unavailable $$ [$Hw] as Hw
    iapply HΦ $$ %(Shop.Result.unavailable.responseAt (uint.nat now))
    iframe
    ipureintro; exact responseAt_valid _ _ fun _ h => nomatch h
  | true =>
    simp only [↓reduceIte]
    icases Hout with ⟨%result, Hleft, %found, %amount, %text, %read, %state, found, isPlaced, amount,
      state, %Hresult, %Hread⟩
    subst Hresult
    cases found with
    | false =>
      wp_auto
      unfold timed
      wp_apply wp_forbid w [Shop.timeField (uint.nat now)] $$ [$Hw] as Hw
      iapply HΦ $$ %(Shop.Result.refused.responseAt (uint.nat now))
      iframe
      ipureintro; exact responseAt_valid _ _ fun _ h => nomatch h
    | true =>
    obtain ⟨rfl, rfl⟩ := Hread rfl
    simp only [↓reduceIte]
    cases amount with
    | none =>
      simp only [Option.isSome_none, Option.getD_none]
      wp_auto
      wp_apply wp_ResponseWriter_WriteHeader w _ 404 (by omega) $$ [$Hw] as Hw
      wp_apply wp_ResponseWriter_Write $$ [$Hw] as Hw
      iapply HΦ $$ %(Shop.Result.missing.responseAt (uint.nat now))
      iframe
      ipureintro; exact responseAt_valid _ _ fun _ h => nomatch h
    | some placedAmount =>
      simp only [Option.isSome_some, Option.getD_some]
      wp_auto
      have isOrder (state : Shop.OrderState) (isText : text.getD [] = state.text) :
          Shop.readResult (some placedAmount) text = .order ⟨placedAmount, state⟩ := by
        simp only [Shop.readResult, isText, Shop.orderStateOf_text]
      wp_if_destruct
      · rw [Hif, isOrder .placed Hif]
        wp_apply wp_ResponseWriter_Write $$ [$Hw] as Hw
        iapply HΦ $$ %((Shop.Result.order ⟨placedAmount, .placed⟩).responseAt (uint.nat now))
        iframe
        ipureintro; exact responseAt_valid _ _ fun _ h => nomatch h
      wp_if_destruct
      · rw [Hif, isOrder (.settled .paid) Hif]
        wp_apply wp_ResponseWriter_Write $$ [$Hw] as Hw
        iapply HΦ $$ %((Shop.Result.order ⟨placedAmount, (.settled .paid)⟩).responseAt (uint.nat now))
        iframe
        ipureintro; exact responseAt_valid _ _ fun _ h => nomatch h
      wp_if_destruct
      · rw [Hif, isOrder (.settled .declined) Hif]
        wp_apply wp_ResponseWriter_Write $$ [$Hw] as Hw
        iapply HΦ $$
          %((Shop.Result.order ⟨placedAmount, (.settled .declined)⟩).responseAt (uint.nat now))
        iframe
        ipureintro; exact responseAt_valid _ _ fun _ h => nomatch h
      · rename_i notPlaced notPaid
        have isNone : Shop.readResult (some placedAmount) text = .unavailable := by
          simp only [Shop.readResult, Shop.orderStateOf_of_ne notPlaced notPaid Hif]
        rw [isNone]
        wp_apply wp_unavailable $$ [$Hw] as Hw
        iapply HΦ $$ %(Shop.Result.unavailable.responseAt (uint.nat now))
        iframe
        ipureintro; exact responseAt_valid _ _ fun _ h => nomatch h

end proof

end github_com.iasakura.wandler.examples.shop

end Perennial
