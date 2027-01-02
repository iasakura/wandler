/-
The functions of package account follow the model of `Wandler/Account/Model.lean`, in any application that has accounts
(`StoredApp.HasAccounts`).

For the application's own transactions: `wp_UserOf` and `wp_UserIn` say who has sent a request, and `wp_Token` which
token came with it.
-/
module

public import Wandler.Account.App
public import Wandler.Proof.Clock
public import Wandler.Proof.Init
public import Wandler.Proof.Input
public import Wandler.Proof.Program
public import Wandler.Proof.Retry
public import Wandler.Proof.Secret
public import Wandler.GeneratedProof.github_com.iasakura.wandler.account

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.iasakura.wandler.account

/-! ## States and results are countable

An application that has accounts has them in its own state and results. -/

instance : Pos.Countable Account.Session :=
  .ofInjective (fun
    | .of user ends generation => Pos.Countable.encode (some (user, ends, generation))
    | .ended => Pos.Countable.encode (none : Option (Account.UserName × Nat × Nat))) fun s t h => by
      cases s <;> cases t <;> have h := Pos.encode_inj h <;> simp_all

instance : Pos.Countable Account.State :=
  .ofInjective (fun state => Pos.Countable.encode (state.texts, state.generations, state.sessions)) fun s t h => by
    have h := Pos.encode_inj h
    cases s; cases t; cases h; rfl

/-- A result as numbers and bytes. -/
def _root_.Wandler.Account.Result.code : Account.Result → Nat × Bytes × Nat
  | .registered => (0, [], 0)
  | .taken => (1, [], 0)
  | .issued token _ now => (2, token, now)
  | .loggedOut => (3, [], 0)
  | .refused => (4, [], 0)
  | .unavailable => (5, [], 0)

instance : Pos.Countable Account.Result :=
  .ofInjective (fun result => Pos.Countable.encode result.code) fun s t h => by
    have h := Pos.encode_inj h
    cases s <;> cases t <;> simp_all [Account.Result.code]

section initialization
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt kvExt] [HasExt secretExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.account.Assumptions]

package_initialization pkg_id.github_com.iasakura.wandler.account

end initialization

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt kvExt] [HasExt secretExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.account.Assumptions]

/-! ## Rows -/

theorem wp_numberOf (text : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! numberOf)) (Val #text))
    {{ (n : w64), RET #n; ⌜uint.nat n = Account.numberOf text⌝ }} := by
  wp_start
  wp_auto
  wp_apply wp_ParseUint as %n %ok %parsed
  have limit : uint.nat (W64 18446744073709551615) = 2 ^ 64 - 1 := by decide
  rw [limit] at parsed
  have number : Account.numberOf text = if ok then uint.nat n else 0 := by
    unfold Account.numberOf
    cases ok with
    | true =>
      obtain ⟨notEmpty, digits, same, -⟩ := parsed
      rw [show Bytes.toNat? text = some (decimalOf text) from ite_eq_left ⟨notEmpty, digits⟩, ← same]
      simp [Option.filter, show uint.nat n < 2 ^ 64 by word]
    | false =>
      unfold Bytes.toNat?
      split
      · next isNumber =>
        rcases parsed with empty | other | large
        · exact absurd empty isNumber.1
        · rw [isNumber.2] at other; cases other
        · rw [show text.foldl _ 0 = decimalOf text from rfl]
          simp [Option.filter, show ¬ decimalOf text < 2 ^ 64 by omega]
      · rfl
  cases ok with
  | false => wp_auto; iapply HΦ; ipureintro; rw [number]; rfl
  | true => wp_auto; iapply HΦ; ipureintro; rw [number]; rfl

theorem wp_readSession (row : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! readSession)) (Val #row))
    {{ (user : GoString) (ends generation : w64) (isOpen : Bool),
        RET (PairV (PairV (PairV #user #ends) #generation) #isOpen);
        ⌜Account.sessionOf row =
          if isOpen then .of user (uint.nat ends) (uint.nat generation) else .ended⌝ }} := by
  wp_start
  wp_auto
  wp_apply wp_Cut as %first %rest %hasFirst %cut
  cases hasFirst with
  | false =>
    wp_auto
    iapply HΦ
    ipureintro
    unfold Account.sessionOf
    rw [show Byte.space = W8 32 from rfl, cut]; rfl
  | true =>
  wp_auto
  wp_apply wp_Cut as %second %name %hasSecond %cut'
  cases hasSecond with
  | false =>
    wp_auto
    iapply HΦ
    ipureintro
    unfold Account.sessionOf
    rw [show Byte.space = W8 32 from rfl, cut]
    simp only [↓reduceIte]
    rw [cut']; rfl
  | true =>
  wp_auto
  wp_apply wp_numberOf as %ends %isEnds
  wp_apply wp_numberOf as %generation %isGeneration
  iapply HΦ
  ipureintro
  unfold Account.sessionOf
  rw [show Byte.space = W8 32 from rfl, cut]
  simp only [↓reduceIte]
  rw [cut']
  simp only [↓reduceIte]
  rw [isEnds, isGeneration]

theorem wp_sessionRow (ends generation : w64) (user : GoString) :
    {{ (True : IProp GF) }} (App (App (App (Val (@! sessionRow)) (Val #ends)) (Val #generation)) (Val #user))
    {{ RET #(Account.sessionRow (uint.nat ends) (uint.nat generation) user); True }} := by
  wp_start
  wp_auto
  wp_apply wp_FormatUint
  wp_apply wp_FormatUint
  rw [show Bytes.ofNat (uint.nat ends) ++ go!" " ++ Bytes.ofNat (uint.nat generation) ++ go!" " ++ user =
    Account.sessionRow (uint.nat ends) (uint.nat generation) user from rfl]
  iapply HΦ
  itrivial

/-! ## Who has sent a request -/

theorem wp_Token (p : Loc) (r : Wandler.Request) :
    {{ (ownRequest p r : IProp GF) }} (App (Val (@! Token)) (Val #p))
    {{ RET #(Account.tokenOf r); ownRequest p r }} := by
  wp_start as Hr
  wp_auto
  wp_apply wp_Request_Header $$ [$Hr] as ⟨Hr, -⟩
  wp_apply wp_Cut as %scheme %token %found %cut
  have read : Account.tokenOf r =
      if found = true ∧ scheme = ascii "Bearer" then token else r.cookie (ascii "token") := by
    unfold Account.tokenOf
    rw [show Wandler.cutByte Byte.space ((r.header (ascii "authorization")).headD []) = _ from cut]
    cases found <;> simp
  rw [read]
  cases found with
  | false =>
    wp_auto
    wp_apply wp_Request_Cookie $$ [$Hr] as Hr
    rw [ite_eq_right (by simp), show (ascii "token" : Bytes) = go!"token" from rfl]
    iapply HΦ $$ Hr
  | true =>
    wp_auto
    by_cases isBearer : scheme = ascii "Bearer"
    · rw [ite_eq_left ⟨rfl, isBearer⟩]
      wp_if isBearer
      iapply HΦ $$ Hr
    · rw [ite_eq_right fun both => isBearer both.2]
      wp_if isBearer
      wp_apply wp_Request_Cookie $$ [$Hr] as Hr
      rw [show (ascii "token" : Bytes) = go!"token" from rfl]
      iapply HΦ $$ Hr

variable (S : StoredApp) [Pos.Countable S.app.State] [Pos.Countable S.app.Result] (names : AppNames)

/-- `generationOf` reads the row of the user. -/
theorem wp_generationOf (t : w64) (user : GoString) (txn : KvTxn) :
    {{ S.inDatabase (GF := GF) names ∗ kvTxn t txn }}
      (App (App (Val (@! generationOf)) (Val #t)) (Val #user))
    {{ (seen : Option (Option GoString)) (n : w64), RET #n;
        kvTxn t (txn.read (ascii "generations", user) seen) ∗
        ⌜uint.nat n = Account.numberOf (seen.join.getD [])⌝ }} := by
  wp_start as ⟨#Hdb, Ht⟩
  wp_auto
  wp_apply S.wp_Get names t _ user txn $$ [$Hdb $Ht] as %seen Ht
  wp_apply wp_numberOf as %n %isNumber
  rw [show (go!"generations" : GoString) = ascii "generations" from rfl]
  iapply HΦ $$ %seen
  iframe Ht
  ipureintro; exact isNumber

/-- `UserOf` finds out who has the session of the token. What follows from it, also if there is none, is said by
`Account.FindsUser`. -/
theorem wp_UserOf (t : w64) (token : GoString) (now : w64) (txn : KvTxn) :
    {{ S.inDatabase (GF := GF) names ∗ kvTxn t txn }}
      (App (App (App (Val (@! UserOf)) (Val #t)) (Val #token)) (Val #now))
    {{ (user : Option GoString) (after : KvTxn), RET (PairV #(user.getD (go!"")) #user.isSome);
        kvTxn t after ∗ ⌜Account.FindsUser txn after token (uint.nat now) user⌝ }} := by
  wp_start as ⟨#Hdb, Ht⟩
  wp_auto
  wp_apply secret.wp_Digest
  wp_apply S.wp_Get names t _ _ txn $$ [$Hdb $Ht] as %row Ht
  have noUser : (PairV #(go!"") #false : val) =
      PairV #((none : Option GoString).getD (go!"")) #(none : Option GoString).isSome := rfl
  wp_apply wp_readSession as %user %ends %generation %isOpen %isSession
  cases isOpen with
  | false =>
    wp_auto
    rw [noUser]
    iapply HΦ $$ %none %_
    iframe Ht
    ipureintro; exact Account.findsUser_closed isSession _
  | true =>
  simp only [↓reduceIte] at isSession
  wp_auto
  wp_if_destruct
  · wp_apply kv.wp_Put $$ [$Ht] as Ht
    rw [noUser]
    iapply HΦ $$ %none %_
    iframe Ht
    ipureintro; exact Account.findsUser_over isSession (Int.ofNat_le.1 Hif)
  have early : uint.nat now < uint.nat ends := Nat.lt_of_not_le fun over => Hif (Int.ofNat_le.2 over)
  wp_apply wp_generationOf S names t user _ $$ [$Hdb $Ht] as %seen %n ⟨Ht, %isNumber⟩
  have finds := Account.findsUser_open (before := txn) (token := token) (seen := seen) isSession early
  rw [← isNumber] at finds
  by_cases same : n = generation
  · subst same
    wp_auto
    rw [show (PairV #user #true : val) =
      PairV #((some user).getD (go!"")) #(some user).isSome from rfl]
    iapply HΦ $$ %(some user) %_
    iframe Ht
    ipureintro; rwa [ite_eq_left rfl] at finds
  · wp_if same
    rw [noUser]
    iapply HΦ $$ %none %_
    iframe Ht
    ipureintro; rwa [ite_eq_right (fun h => same (by word))] at finds

/-- `UserIn` finds out who had the session of the token when the view began. -/
theorem wp_UserIn (v : kv.View) (sees : Option KvStore) (token : GoString) (now : w64) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.account ∗ kv.ownView v sees }}
      (App (App (App (Val (@! UserIn)) (Val #v)) (Val #token)) (Val #now))
    {{ (user : Option GoString), RET (PairV #(user.getD (go!"")) #user.isSome); kv.ownView v sees ∗
        ⌜∀ store state, sees = some store → Account.Stores store state →
          state.userAt token (uint.nat now) = user⌝ }} := by
  wp_start as Hv
  wp_auto
  wp_apply secret.wp_Digest
  wp_apply kv.wp_View_Get $$ [$Hv] as %row ⟨Hv, %isRow⟩
  have noUser : (PairV #(go!"") #false : val) =
      PairV #((none : Option GoString).getD (go!"")) #(none : Option GoString).isSome := rfl
  have reads {store : KvStore} {state : Account.State} (same : sees = some store)
      (stores : Account.Stores store state) :
      state.sessions !! Secret.digest token = row.map Account.sessionOf := by
    rw [stores.session]; exact congrArg _ (isRow store same).symm
  wp_apply wp_readSession as %user %ends %generation %isOpen %isSession
  cases isOpen with
  | false =>
    wp_auto
    rw [noUser]
    iapply HΦ $$ %none
    iframe Hv
    ipureintro
    intro store state same stores
    unfold Account.State.userAt
    rw [reads same stores]
    cases row with
    | none => rfl
    | some text => rw [Option.map_some, show Account.sessionOf text = .ended from isSession]
  | true =>
  simp only [↓reduceIte] at isSession
  have isHere : row.map Account.sessionOf = some (.of user (uint.nat ends) (uint.nat generation)) := by
    cases row with
    | none => cases isSession
    | some text => exact congrArg some isSession
  wp_auto
  wp_if_destruct
  · rw [noUser]
    iapply HΦ $$ %none
    iframe Hv
    ipureintro
    intro store state same stores
    unfold Account.State.userAt
    rw [reads same stores, isHere]
    exact ite_eq_right fun good => Nat.not_lt.2 (Int.ofNat_le.1 Hif) good.1
  have early : uint.nat now < uint.nat ends := Nat.lt_of_not_le fun over => Hif (Int.ofNat_le.2 over)
  wp_apply kv.wp_View_Get $$ [$Hv] as %seen ⟨Hv, %isSeen⟩
  wp_apply wp_numberOf as %n %isNumber
  have good {store : KvStore} {state : Account.State} (same : sees = some store) (stores : Account.Stores store state) :
      state.userAt token (uint.nat now) = if n = generation then some user else none := by
    unfold Account.State.userAt
    rw [reads same stores, isHere]
    dsimp only
    rw [stores.generation, show store !! (ascii "generations", user) = seen from (isSeen store same).symm, ← isNumber]
    by_cases equal : n = generation
    · subst equal; rw [ite_eq_left ⟨early, rfl⟩, ite_eq_left rfl]
    · rw [ite_eq_right fun good => equal (by have := good.2; word), ite_eq_right equal]
  by_cases equal : n = generation
  · wp_if equal
    rw [show (PairV #user #true : val) =
      PairV #((some user).getD (go!"")) #(some user).isSome from rfl]
    iapply HΦ $$ %(some user)
    iframe Hv
    ipureintro
    intro _ _ same stores; rw [good same stores, ite_eq_left equal]
  · wp_if equal
    rw [noUser]
    iapply HΦ $$ %none
    iframe Hv
    ipureintro
    intro _ _ same stores; rw [good same stores, ite_eq_right equal]

/-! ## The handlers -/

theorem wp_respond (w : Loc) (status : Nat) (body : GoString) (isStatus : 200 ≤ status ∧ status ≤ 599) :
    {{ (ownWriter w .initial : IProp GF) }}
      (App (App (App (Val (@! respond)) (Val #w)) (Val #(W64 (status : Int)))) (Val #body))
    {{ RET #(); ownWriter w { status := status, body := body } }} := by
  wp_start as Hw
  wp_auto
  wp_apply wp_ResponseWriter_WriteHeader w _ status isStatus $$ [$Hw] as Hw
  wp_apply wp_ResponseWriter_Write $$ [$Hw] as Hw
  rw [show ({ status := status, body := body } : Response) =
    { status := status, body := [] ++ body } from rfl]
  iapply HΦ $$ Hw

variable {S} {isSecure : Bool} {lifetime : Nat} (has : S.HasAccounts isSecure lifetime)

/-- `refuse` and `unavailable` write what the model says of these results. -/
theorem wp_refuse (w : Loc) :
    {{ (ownWriter w .initial : IProp GF) }} (App (Val (@! refuse)) (Val #w))
    {{ RET #(); ownWriter w (Account.Result.refused.response isSecure lifetime) }} := by
  wp_start as Hw
  wp_auto
  wp_apply wp_respond w 403 _ (by omega) $$ [$Hw] as Hw
  rw [show Account.Result.refused.response isSecure lifetime = { status := 403, body := go!"Forbidden\n" } from rfl]
  iapply HΦ $$ Hw

theorem wp_unavailable (w : Loc) :
    {{ (ownWriter w .initial : IProp GF) }} (App (Val (@! unavailable)) (Val #w))
    {{ RET #(); ownWriter w (Account.Result.unavailable.response isSecure lifetime) }} := by
  wp_start as Hw
  wp_auto
  wp_apply wp_respond w 503 _ (by omega) $$ [$Hw] as Hw
  rw [show Account.Result.unavailable.response isSecure lifetime =
    { status := 503, body := go!"Service Unavailable\n" } from rfl]
  iapply HΦ $$ Hw

/-- The handlers at `a` are for sessions that last `lifetime` seconds. -/
def isAccounts (isSecure : Bool) (lifetime : Nat) (a : Loc) : IProp GF :=
  iprop(∃ accounts : Accounts,
    "#Hpkg" ∷ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.account ∗
    "#Ha" ∷ a ↦□ accounts ∗ "#Hstop" ∷ isStop accounts.stop' ∗
    "%Hlifetime" ∷ ⌜uint.nat accounts.lifetime' = lifetime ∧ lifetime < 2 ^ 63⌝ ∗
    "%Hattributes" ∷ ⌜accounts.attributes' = ascii "; Path=/; HttpOnly; SameSite=Strict" ++
      if isSecure then ascii "; Secure" else []⌝)

instance isAccounts_persistent (a : Loc) : Persistent (isAccounts (GF := GF) isSecure lifetime a) := by
  unfold isAccounts named; infer_instance

theorem isAccounts_init (a : Loc) :
    isAccounts (GF := GF) isSecure lifetime a ⊢
      isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.account := by
  unfold isAccounts
  iintro ⟨%_, #Hpkg, -⟩
  iexact Hpkg

/-- The response for the result of an action on accounts has been written. -/
theorem answer (w : Loc) (requestId : ReqId) (did : Account.Action) (got : Account.Result) (written : Response)
    (same : written = got.response isSecure lifetime) (Φ : val → IProp GF) :
    ⊢ (∀ response : Response, ownWriter w response ∗ ⌜response.Valid⌝ ∗
        S.app.remaining names requestId (.respond response) -∗ Φ #()) -∗
      ownWriter w written -∗
      S.acted names requestId (has.app.action did) (has.app.result got) -∗ Φ #() := by
  iintro HΦ Hw Hleft
  iapply StoredApp.answer S names w requestId (has.app.action did) (has.app.result got) _ Φ
    (same.trans (has.response did got).symm) $$ HΦ Hw Hleft

theorem wp_register (a w : Loc) (user password : GoString) (requestId : ReqId) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.account ∗ S.inDatabase names ∗
        isAccounts isSecure lifetime a ∗ ownWriter w .initial ∗
        S.left names requestId (has.app.action (.register user password)) }}
      (App (App (App (Val (a @!! go.GoType.PointerType Accounts.ty @!! go!"register")) (Val #w)) (Val #user))
        (Val #password))
    {{ (response : Response), RET #(); ownWriter w response ∗ ⌜response.Valid⌝ ∗
        S.app.remaining names requestId (.respond response) }} := by
  wp_start as ⟨#Hdb, #Haccounts, Hw, Hleft⟩
  unfold isAccounts
  iNamed Haccounts
  iStructNamed Ha
  wp_auto
  wp_apply secret.wp_Hash as %text %fits
  ipersist user
  ipersist text
  ihave Hfound : (∃ isTaken : Bool, isTaken_ptr ↦ isTaken : IProp GF) $$ [isTaken]
  · iexists _
    iframe
  wp_apply S.wp_DoOrStop names requestId (has.app.action (.register user password)) _ _ _
    iprop(∃ isTaken : Bool, isTaken_ptr ↦ isTaken)
    (fun result => iprop(∃ isTaken : Bool, isTaken_ptr ↦ isTaken ∗
      ⌜result = has.app.result (if isTaken then .taken else .registered)⌝))
    (fun result => by iintro ⟨%isTaken, isTaken, -⟩; iexists isTaken; iframe)
    $$ [$Hdb $Hstop $Hleft $Hfound] as %committed Hout
  · iintro !> %t %Ψ !> ⟨⟨%before, isTaken⟩, Ht⟩ HΨ
    rw [← recv_eq_func_mk BAnon (BNamed "t")]
    wp_call
    wp_auto
    wp_apply S.wp_Get names t _ user _ $$ [$Hdb $Ht] as %seen Ht
    cases isThere : seen.join.isSome with
    | true =>
      wp_auto
      iapply HΨ $$ %true %_
      iframe Ht
      simp only [↓reduceIte]
      iexists _
      isplitr
      · ipureintro; exact has.commits (Account.commits_taken isThere)
      iexists true
      iframe isTaken
      ipureintro; rfl
    | false =>
      wp_auto
      wp_apply kv.wp_Put $$ [$Ht] as Ht
      iapply HΨ $$ %true %_
      iframe Ht
      simp only [↓reduceIte]
      iexists _
      isplitr
      · ipureintro; exact has.commits (Account.commits_registered (by simpa using isThere) fits)
      iexists false
      iframe isTaken
      ipureintro; rfl
  cases committed with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    icases Hout with ⟨Hleft, -⟩
    wp_auto
    wp_apply wp_unavailable (isSecure := isSecure) (lifetime := lifetime) w $$ [$Hw] as Hw
    rw [← has.unavailable]
    iapply answer names has w requestId (.register user password) .unavailable _ ?_ Φ $$ HΦ Hw Hleft
    rfl
  | true =>
    simp only [↓reduceIte]
    icases Hout with ⟨%result, Hleft, %isTaken, isTaken, %isResult⟩
    subst isResult
    cases isTaken with
    | true =>
      rw [ite_eq_left rfl]
      wp_auto
      wp_apply wp_respond w 409 _ (by omega) $$ [$Hw] as Hw
      iapply answer names has w requestId (.register user password) .taken _ ?_ Φ $$ HΦ Hw Hleft
      rfl
    | false =>
      rw [ite_eq_right (by decide)]
      wp_auto
      wp_apply wp_respond w 201 _ (by omega) $$ [$Hw] as Hw
      iapply answer names has w requestId (.register user password) .registered _ ?_ Φ $$ HΦ Hw Hleft
      rfl

theorem wp_logout (a w : Loc) (token : GoString) (isAll : Bool) (requestId : ReqId) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.account ∗ S.inDatabase names ∗
        isAccounts isSecure lifetime a ∗ ownWriter w .initial ∗
        S.left names requestId (has.app.action (if isAll then .logoutAll token else .logout token)) }}
      (App (App (App (Val (a @!! go.GoType.PointerType Accounts.ty @!! go!"logout")) (Val #w)) (Val #token))
        (Val #isAll))
    {{ (response : Response), RET #(); ownWriter w response ∗ ⌜response.Valid⌝ ∗
        S.app.remaining names requestId (.respond response) }} := by
  wp_start as ⟨#Hdb, #Haccounts, Hw, Hleft⟩
  unfold isAccounts
  iNamed Haccounts
  iStructNamed Ha
  wp_auto
  wp_apply clock.wp_Unix as %now %inTime
  ipersist token
  ipersist now
  ipersist isAll
  ihave Hfound : (∃ found : Bool, found_ptr ↦ found : IProp GF) $$ [found]
  · iexists _
    iframe
  wp_apply S.wp_DoOrStop names requestId _ _ _ _
    iprop(∃ found : Bool, found_ptr ↦ found)
    (fun result => iprop(∃ found : Bool, found_ptr ↦ found ∗
      ⌜result = has.app.result (if found then .loggedOut else .refused)⌝))
    (fun result => by iintro ⟨%found, found, -⟩; iexists found; iframe)
    $$ [$Hdb $Hstop $Hleft $Hfound] as %committed Hout
  · iintro !> %t %Ψ !> ⟨⟨%before, found⟩, Ht⟩ HΨ
    rw [← recv_eq_func_mk BAnon (BNamed "t")]
    wp_call
    wp_auto
    wp_apply wp_UserOf S names t token now {} $$ [$Hdb $Ht] as %found %txn ⟨Ht, %finds⟩
    cases found with
    | none =>
      simp only [Option.isSome_none, Option.getD_none]
      wp_auto
      iapply HΨ $$ %true %_
      iframe Ht
      simp only [↓reduceIte]
      iexists _
      isplitr
      · ipureintro
        exact has.commits (finds.commits_refused (by cases isAll <;> simp))
      iexists false
      iframe found
      ipureintro; rfl
    | some user =>
      simp only [Option.isSome_some, Option.getD_some]
      wp_auto
      cases isAll with
      | false =>
        wp_auto
        wp_apply secret.wp_Digest
        wp_apply kv.wp_Put $$ [$Ht] as Ht
        iapply HΨ $$ %true %_
        iframe Ht
        simp only [↓reduceIte]
        iexists _
        isplitr
        · ipureintro; exact has.commits finds.commits_logout
        iexists true
        iframe found
        ipureintro; rfl
      | true =>
        wp_auto
        wp_apply wp_generationOf S names t user _ $$ [$Hdb $Ht] as %seen %n ⟨Ht, %isNumber⟩
        wp_if_destruct
        · iapply HΨ $$ %false %_
          iframe Ht
          simp only [Bool.false_eq_true, ↓reduceIte]
          iexists true
          iframe found
        have fits : Account.numberOf (seen.join.getD []) + 1 < 2 ^ 64 := by
          rw [← isNumber]
          word
        wp_apply wp_FormatUint
        rw [show uint.nat (n + W64 1) = Account.numberOf (seen.join.getD []) + 1 by rw [← isNumber] at fits ⊢; word]
        wp_apply kv.wp_Put $$ [$Ht] as Ht
        iapply HΨ $$ %true %_
        iframe Ht
        simp only [↓reduceIte]
        iexists _
        isplitr
        · ipureintro; exact has.commits (finds.commits_logoutAll fits)
        iexists true
        iframe found
        ipureintro; rfl
  cases committed with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    icases Hout with ⟨Hleft, -⟩
    wp_auto
    wp_apply wp_unavailable (isSecure := isSecure) (lifetime := lifetime) w $$ [$Hw] as Hw
    rw [← has.unavailable]
    iapply answer names has w requestId (if isAll then .logoutAll token else .logout token) .unavailable _ ?_ Φ
      $$ HΦ Hw Hleft
    rfl
  | true =>
    simp only [↓reduceIte]
    icases Hout with ⟨%result, Hleft, %found, found, %isResult⟩
    subst isResult
    cases found with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      wp_auto
      wp_apply wp_refuse (isSecure := isSecure) (lifetime := lifetime) w $$ [$Hw] as Hw
      iapply answer names has w requestId (if isAll then .logoutAll token else .logout token) .refused _ ?_ Φ
        $$ HΦ Hw Hleft
      rfl
    | true =>
      simp only [↓reduceIte]
      wp_auto
      wp_apply wp_ResponseWriter_Write $$ [$Hw] as Hw
      iapply answer names has w requestId (if isAll then .logoutAll token else .logout token) .loggedOut _ ?_ Φ
        $$ HΦ Hw Hleft
      rfl

theorem wp_login (a w : Loc) (user password : GoString) (requestId : ReqId) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.account ∗ S.inDatabase names ∗
        isAccounts isSecure lifetime a ∗ ownWriter w .initial ∗
        S.left names requestId (has.app.action (.login user password)) }}
      (App (App (App (Val (a @!! go.GoType.PointerType Accounts.ty @!! go!"login")) (Val #w)) (Val #user))
        (Val #password))
    {{ (response : Response), RET #(); ownWriter w response ∗ ⌜response.Valid⌝ ∗
        S.app.remaining names requestId (.respond response) }} := by
  wp_start as ⟨#Hdb, #Haccounts, Hw, Hleft⟩
  unfold isAccounts
  iNamed Haccounts
  iStructNamed Ha
  wp_auto
  wp_apply S.wp_BeginView_only names $$ [$Hdb] as %v %sees Hv
  wp_apply kv.wp_View_Get $$ [$Hv] as %early ⟨Hv, -⟩
  generalize early.getD (go!"") = text
  wp_apply kv.wp_View_End $$ [$Hv]
  cases sees.isSome with
  | false =>
    wp_auto
    iapply wp_fupd
    wp_apply wp_unavailable (isSecure := isSecure) (lifetime := lifetime) w $$ [$Hw] as Hw
    imod S.take names requestId _ S.unavailable (fun state => S.refuses state _) $$ Hdb Hleft with Hleft
    imodintro
    rw [← has.unavailable]
    iapply answer names has w requestId (.login user password) .unavailable _ ?_ Φ $$ HΦ Hw Hleft
    rfl
  | true =>
  wp_auto
  wp_apply secret.wp_Fits
  wp_apply secret.wp_NewToken as %token %isToken
  wp_apply secret.wp_Digest
  wp_apply clock.wp_Unix as %now %inTime
  have ends : uint.nat (now + accounts.lifetime') = uint.nat now + lifetime := by
    have := Hlifetime.1
    have := Hlifetime.2
    word
  have endsFits : uint.nat now + lifetime < 2 ^ 64 := by have := Hlifetime.2; omega
  ipersist user
  ipersist text
  ipersist isRight
  ipersist digest
  ipersist ends
  ihave Hfound : (∃ isIssued : Bool, isIssued_ptr ↦ isIssued : IProp GF) $$ [isIssued]
  · iexists _
    iframe
  wp_apply S.wp_DoOrStop names requestId _ _ _ _
    iprop(∃ isIssued : Bool, isIssued_ptr ↦ isIssued)
    (fun result => iprop(∃ isIssued : Bool, isIssued_ptr ↦ isIssued ∗
      ⌜result = has.app.result (if isIssued then .issued token isToken (uint.nat now) else .refused)⌝))
    (fun result => by iintro ⟨%isIssued, isIssued, -⟩; iexists isIssued; iframe)
    $$ [$Hdb $Hstop $Hleft $Hfound] as %committed Hout
  · iintro !> %t %Ψ !> ⟨⟨%before, isIssued⟩, Ht⟩ HΨ
    rw [← recv_eq_func_mk BAnon (BNamed "t")]
    wp_call
    wp_auto
    wp_apply S.wp_Get names t _ user _ $$ [$Hdb $Ht] as %seen Ht
    by_cases same : seen.join.getD (go!"") = text
    case neg =>
      wp_if same
      iapply HΨ $$ %false %_
      iframe Ht
      simp only [Bool.false_eq_true, ↓reduceIte]
      iexists _
      iframe isIssued
    wp_if same
    cases seenText : seen.join with
    | none =>
      -- whatever the password is, nobody has the name
      simp only [Option.isSome_none]
      cases Secret.fits text password
      all_goals
        wp_auto
        iapply HΨ $$ %true %_
        iframe Ht
        simp only [↓reduceIte]
        iexists _
        isplitr
        · ipureintro
          exact has.commits (Account.commits_wrongPassword fun _ here => nomatch seenText.symm.trans here)
        iexists false
        iframe isIssued
        ipureintro; rfl
    | some stored =>
    obtain rfl : stored = text := by rw [seenText] at same; exact same
    simp only [Option.isSome_some]
    cases fits : Secret.fits stored password with
    | false =>
      wp_auto
      iapply HΨ $$ %true %_
      iframe Ht
      simp only [↓reduceIte]
      iexists _
      isplitr
      · ipureintro
        exact has.commits (Account.commits_wrongPassword fun _ here => by
          cases seenText.symm.trans here; exact fits)
      iexists false
      iframe isIssued
      ipureintro; rfl
    | true =>
    wp_auto
    wp_apply S.wp_Get names t _ _ _ $$ [$Hdb $Ht] as %used Ht
    cases isUsed : used.join.isSome with
    | true =>
      wp_auto
      iapply HΨ $$ %false %_
      iframe Ht
      simp only [Bool.false_eq_true, ↓reduceIte]
      iexists _
      iframe isIssued
    | false =>
    wp_auto
    wp_apply wp_generationOf S names t user _ $$ [$Hdb $Ht] as %generation %n ⟨Ht, %isNumber⟩
    wp_apply wp_sessionRow
    wp_apply kv.wp_Put $$ [$Ht] as Ht
    iapply HΨ $$ %true %_
    iframe Ht
    simp only [↓reduceIte]
    iexists _
    isplitr
    · ipureintro
      exact has.commits (Account.commits_issued (isToken := isToken) seenText fits (by simpa using isUsed) endsFits _
        (by rw [ends, isNumber]))
    iexists true
    iframe isIssued
    ipureintro; rfl
  cases committed with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    icases Hout with ⟨Hleft, -⟩
    wp_auto
    wp_apply wp_unavailable (isSecure := isSecure) (lifetime := lifetime) w $$ [$Hw] as Hw
    rw [← has.unavailable]
    iapply answer names has w requestId (.login user password) .unavailable _ ?_ Φ $$ HΦ Hw Hleft
    rfl
  | true =>
    simp only [↓reduceIte]
    icases Hout with ⟨%result, Hleft, %isIssued, isIssued, %isResult⟩
    subst isResult
    cases isIssued with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      wp_auto
      wp_apply wp_refuse (isSecure := isSecure) (lifetime := lifetime) w $$ [$Hw] as Hw
      iapply answer names has w requestId (.login user password) .refused _ ?_ Φ $$ HΦ Hw Hleft
      rfl
    | true =>
      simp only [↓reduceIte]
      wp_auto
      have cookie : (⟨go!"Set-Cookie", go!"token=" ++ token ++ accounts.attributes'⟩ : Wandler.Field).Addable :=
        (Wandler.Field.addable_lower _).1 (by
          rw [show (⟨Bytes.toLower go!"Set-Cookie", go!"token=" ++ token ++ accounts.attributes'⟩ : Wandler.Field) =
            Account.sessionCookie isSecure token by rw [Hattributes]; rfl]
          exact Account.sessionCookie_valid isSecure isToken)
      wp_apply wp_ResponseWriter_AddHeader w _ ⟨go!"Set-Cookie", go!"token=" ++ token ++ accounts.attributes'⟩ cookie
        $$ [$Hw] as Hw
      wp_apply wp_FormatUint
      rw [ends]
      wp_apply wp_ResponseWriter_AddHeader w _ ⟨go!"Session-Ends", Bytes.ofNat (uint.nat now + lifetime)⟩
        ((Wandler.Field.addable_lower _).1 (Account.endsField_valid _)) $$ [$Hw] as Hw
      wp_apply wp_ResponseWriter_Write $$ [$Hw] as Hw
      iapply answer names has w requestId (.login user password) (.issued token isToken (uint.nat now)) _ ?_ Φ
        $$ HΦ Hw Hleft
      rw [Hattributes]
      rfl

/-! ## The routes -/

/-- `New` makes the handlers. -/
theorem wp_New (lifetime : w64) (isSecure : Bool) (stop : GoFunc) (fits : uint.nat lifetime < 2 ^ 63) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.account ∗ isStop stop }}
      (App (App (App (Val (@! New)) (Val #lifetime)) (Val #isSecure)) (Val #stop))
    {{ (a : Loc), RET #a; isAccounts isSecure (uint.nat lifetime) a }} := by
  wp_start as #Hstop
  have same : uint.nat lifetime = uint.nat lifetime ∧ uint.nat lifetime < 2 ^ 63 := ⟨rfl, fits⟩
  iapply wp_fupd
  cases isSecure with
  | true =>
    wp_auto
    irename «$r0» => Ha
    ipersist Ha
    imodintro
    iapply HΦ
    unfold isAccounts
    iexists _
    iframe #
    ipureintro; exact ⟨same, rfl⟩
  | false =>
    wp_auto
    irename «$r0» => Ha
    ipersist Ha
    imodintro
    iapply HΦ
    unfold isAccounts
    iexists _
    iframe #
    ipureintro; exact ⟨same, rfl⟩

theorem ServeRegister_does (a : Loc) :
    S.inDatabase (GF := GF) names ∗ isAccounts isSecure lifetime a ⊢
      S.app.does names (methods (go.GoType.PointerType Accounts.ty) go!"ServeRegister" #a) has.registers := by
  iintro ⟨#Hdb, #Haccounts⟩
  ihave #Hpkg := isAccounts_init a $$ Haccounts
  wp_route
  wp_apply wandler.wp_Lookup $$ [$Hvalues] as ⟨Hvalues, -⟩
  rw [show (Param.values values go!"user").headD [] = segmentOf values (ascii "user") from rfl]
  unfold ownRequest
  icases Hr with ⟨%fields, %addr, Hr, -⟩
  wp_apply input.wp_IsName
  unfold StoredApp.HasAccounts.registers
  by_cases isName : IsName (segmentOf values (ascii "user"))
  · simp only [isName, decide_true, Bool.not_true, _root_.true_and]
    wp_auto
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %inMemory
    wp_if_destruct
    · have short : ¬ Account.minPassword ≤ request.body.length := by
        unfold Account.minPassword
        word
      rw [ite_eq_right short]
      wp_apply wp_respond w 400 _ (by omega) $$ [$Hw] as Hw
      iapply HΦ $$ %Account.badAccount
      iframe Hleft
      rw [show Account.badAccount = { status := 400, body := go!"Bad name or password\n" } from rfl]
      iframe Hw
      ipureintro; exact Account.badAccount_valid
    · have long : Account.minPassword ≤ request.body.length := by
        unfold Account.minPassword
        word
      rw [ite_eq_left long]
      wp_apply wp_register names has a w _ _ requestId
        $$ [$Hpkg $Hdb $Haccounts $Hw $Hleft] as %response Hanswer
      iapply HΦ $$ Hanswer
  · simp only [isName, decide_false, Bool.not_false, _root_.false_and, ↓reduceIte]
    wp_auto
    wp_apply wp_respond w 400 _ (by omega) $$ [$Hw] as Hw
    iapply HΦ $$ %Account.badAccount
    iframe Hleft
    rw [show Account.badAccount = { status := 400, body := go!"Bad name or password\n" } from rfl]
    iframe Hw
    ipureintro; exact Account.badAccount_valid

theorem ServeLogin_does (a : Loc) :
    S.inDatabase (GF := GF) names ∗ isAccounts isSecure lifetime a ⊢
      S.app.does names (methods (go.GoType.PointerType Accounts.ty) go!"ServeLogin" #a) has.logsIn := by
  iintro ⟨#Hdb, #Haccounts⟩
  ihave #Hpkg := isAccounts_init a $$ Haccounts
  wp_route
  wp_apply wandler.wp_Lookup $$ [$Hvalues] as ⟨Hvalues, -⟩
  rw [show (Param.values values go!"user").headD [] = segmentOf values (ascii "user") from rfl]
  unfold ownRequest
  icases Hr with ⟨%fields, %addr, Hr, -⟩
  wp_auto
  unfold StoredApp.HasAccounts.logsIn
  wp_apply wp_login names has a w _ _ requestId
    $$ [$Hpkg $Hdb $Haccounts $Hw $Hleft] as %response Hanswer
  iapply HΦ $$ Hanswer

theorem ServeLogout_does (a : Loc) :
    S.inDatabase (GF := GF) names ∗ isAccounts isSecure lifetime a ⊢
      S.app.does names (methods (go.GoType.PointerType Accounts.ty) go!"ServeLogout" #a) has.logsOut := by
  iintro ⟨#Hdb, #Haccounts⟩
  ihave #Hpkg := isAccounts_init a $$ Haccounts
  wp_route
  wp_apply wp_Token $$ [$Hr] as -
  rw [show has.logsOut request values = S.act (has.app.action
    (if false then .logoutAll (Account.tokenOf request) else .logout (Account.tokenOf request))) from rfl]
  wp_apply wp_logout names has a w _ false requestId
    $$ [$Hpkg $Hdb $Haccounts $Hw $Hleft] as %response Hanswer
  iapply HΦ $$ Hanswer

theorem ServeLogoutAll_does (a : Loc) :
    S.inDatabase (GF := GF) names ∗ isAccounts isSecure lifetime a ⊢
      S.app.does names (methods (go.GoType.PointerType Accounts.ty) go!"ServeLogoutAll" #a) has.logsOutAll := by
  iintro ⟨#Hdb, #Haccounts⟩
  ihave #Hpkg := isAccounts_init a $$ Haccounts
  wp_route
  wp_apply wp_Token $$ [$Hr] as -
  rw [show has.logsOutAll request values = S.act (has.app.action
    (if true then .logoutAll (Account.tokenOf request) else .logout (Account.tokenOf request))) from rfl]
  wp_apply wp_logout names has a w _ true requestId
    $$ [$Hpkg $Hdb $Haccounts $Hw $Hleft] as %response Hanswer
  iapply HΦ $$ Hanswer

end proof

end github_com.iasakura.wandler.account

end Perennial
