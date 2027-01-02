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

variable {S} {isSecure : Bool} {lifetime : Nat}

theorem writer_same (w : Loc) {written response : Response} (same : written = response) (Φ : val → IProp GF) :
    ⊢ (ownWriter w response -∗ Φ #()) -∗ ownWriter w written -∗ Φ #() := by
  subst same
  iintro HΦ Hw
  iapply HΦ $$ Hw

/-- `answer` writes what the model says of a result that is no new session. -/
theorem wp_answer (w : Loc) (got : Account.Result) (notIssued : ∀ token isToken now, got ≠ .issued token isToken now) :
    {{ (ownWriter w .initial : IProp GF) }} (App (App (Val (@! answer)) (Val #w)) (Val #(W64 (got.status : Int))))
    {{ RET #(); ownWriter w (got.response isSecure lifetime) }} := by
  wp_start as Hw
  cases got with
  | issued => exact absurd rfl (notIssued _ _ _)
  | _ =>
    unfold Account.Result.status
    wp_auto
    wp_apply wp_respond w _ _ (by decide) $$ [$Hw] as Hw
    iapply writer_same w ?_ Φ $$ HΦ Hw
    rfl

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

/-! ## The transactions -/

variable (keeps : S.KeepsAccounts lifetime)

theorem wp_Register (a : Loc) (user password : GoString) (requestId : ReqId) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.account ∗ S.inDatabase names ∗
        isAccounts isSecure lifetime a ∗ S.left names requestId (keeps.app.action (.register user password)) }}
      (App (App (Val (a @!! go.GoType.PointerType Accounts.ty @!! go!"Register")) (Val #user)) (Val #password))
    {{ (got : Account.Result), RET #(W64 (got.status : Int));
        ⌜got = .registered ∨ got = .taken ∨ got = .unavailable⌝ ∗
        S.acted names requestId (keeps.app.action (.register user password)) (keeps.app.result got) }} := by
  wp_start as ⟨#Hdb, #Haccounts, Hleft⟩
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
  wp_apply S.wp_DoOrStop names requestId (keeps.app.action (.register user password)) _ _ _
    iprop(∃ isTaken : Bool, isTaken_ptr ↦ isTaken)
    (fun result => iprop(∃ isTaken : Bool, isTaken_ptr ↦ isTaken ∗
      ⌜result = keeps.app.result (if isTaken then .taken else .registered)⌝))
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
      · ipureintro; exact keeps.commits (Account.commits_taken isThere)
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
      · ipureintro; exact keeps.commits (Account.commits_registered (by simpa using isThere) fits)
      iexists false
      iframe isTaken
      ipureintro; rfl
  cases committed with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    icases Hout with ⟨Hleft, -⟩
    wp_auto
    rw [show W64 503 = W64 (Account.Result.unavailable.status : Int) from rfl]
    iapply HΦ $$ %Account.Result.unavailable
    rw [keeps.unavailable]
    iframe Hleft
    ipureintro; exact .inr (.inr rfl)
  | true =>
    simp only [↓reduceIte]
    icases Hout with ⟨%result, Hleft, %isTaken, isTaken, %isResult⟩
    subst isResult
    cases isTaken with
    | true =>
      simp only [↓reduceIte]
      wp_auto
      rw [show W64 409 = W64 (Account.Result.taken.status : Int) from rfl]
      iapply HΦ $$ %Account.Result.taken
      iframe Hleft
      ipureintro; exact .inr (.inl rfl)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      wp_auto
      rw [show W64 201 = W64 (Account.Result.registered.status : Int) from rfl]
      iapply HΦ $$ %Account.Result.registered
      iframe Hleft
      ipureintro; exact .inl rfl

theorem wp_logout (a : Loc) (token : GoString) (isAll : Bool) (requestId : ReqId) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.account ∗ S.inDatabase names ∗
        isAccounts isSecure lifetime a ∗ S.left names requestId (keeps.app.action (if isAll then .logoutAll token else .logout token)) }}
      (App (App (Val (a @!! go.GoType.PointerType Accounts.ty @!! go!"logout")) (Val #token)) (Val #isAll))
    {{ (got : Account.Result), RET #(W64 (got.status : Int));
        ⌜got = .loggedOut ∨ got = .refused ∨ got = .unavailable⌝ ∗
        S.acted names requestId (keeps.app.action (if isAll then .logoutAll token else .logout token)) (keeps.app.result got) }} := by
  wp_start as ⟨#Hdb, #Haccounts, Hleft⟩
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
      ⌜result = keeps.app.result (if found then .loggedOut else .refused)⌝))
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
        exact keeps.commits (finds.commits_refused (by cases isAll <;> simp))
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
        · ipureintro; exact keeps.commits finds.commits_logout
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
        · ipureintro; exact keeps.commits (finds.commits_logoutAll fits)
        iexists true
        iframe found
        ipureintro; rfl
  cases committed with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    icases Hout with ⟨Hleft, -⟩
    wp_auto
    rw [show W64 503 = W64 (Account.Result.unavailable.status : Int) from rfl]
    iapply HΦ $$ %Account.Result.unavailable
    rw [keeps.unavailable]
    iframe Hleft
    ipureintro; exact .inr (.inr rfl)
  | true =>
    simp only [↓reduceIte]
    icases Hout with ⟨%result, Hleft, %found, found, %isResult⟩
    subst isResult
    cases found with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      wp_auto
      rw [show W64 403 = W64 (Account.Result.refused.status : Int) from rfl]
      iapply HΦ $$ %Account.Result.refused
      iframe Hleft
      ipureintro; exact .inr (.inl rfl)
    | true =>
      simp only [↓reduceIte]
      wp_auto
      rw [show W64 200 = W64 (Account.Result.loggedOut.status : Int) from rfl]
      iapply HΦ $$ %Account.Result.loggedOut
      iframe Hleft
      ipureintro; exact .inl rfl

theorem wp_Logout (a : Loc) (token : GoString) (requestId : ReqId) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.account ∗ S.inDatabase names ∗
        isAccounts isSecure lifetime a ∗ S.left names requestId (keeps.app.action (.logout token)) }}
      (App (Val (a @!! go.GoType.PointerType Accounts.ty @!! go!"Logout")) (Val #token))
    {{ (got : Account.Result), RET #(W64 (got.status : Int));
        ⌜got = .loggedOut ∨ got = .refused ∨ got = .unavailable⌝ ∗
        S.acted names requestId (keeps.app.action (.logout token)) (keeps.app.result got) }} := by
  rw [show Account.Action.logout token = if false then .logoutAll token else .logout token from rfl]
  wp_start as ⟨#Hdb, #Haccounts, Hleft⟩
  wp_auto
  wp_apply wp_logout names keeps a token false requestId $$ [$Hdb $Haccounts $Hleft] as %got Hgot
  simp only [Bool.false_eq_true, ↓reduceIte]
  iapply HΦ $$ Hgot

theorem wp_LogoutAll (a : Loc) (token : GoString) (requestId : ReqId) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.account ∗ S.inDatabase names ∗
        isAccounts isSecure lifetime a ∗ S.left names requestId (keeps.app.action (.logoutAll token)) }}
      (App (Val (a @!! go.GoType.PointerType Accounts.ty @!! go!"LogoutAll")) (Val #token))
    {{ (got : Account.Result), RET #(W64 (got.status : Int));
        ⌜got = .loggedOut ∨ got = .refused ∨ got = .unavailable⌝ ∗
        S.acted names requestId (keeps.app.action (.logoutAll token)) (keeps.app.result got) }} := by
  rw [show Account.Action.logoutAll token = if true then .logoutAll token else .logout token from rfl]
  wp_start as ⟨#Hdb, #Haccounts, Hleft⟩
  wp_auto
  wp_apply wp_logout names keeps a token true requestId $$ [$Hdb $Haccounts $Hleft] as %got Hgot
  simp only [↓reduceIte]
  iapply HΦ $$ Hgot

theorem wp_Login (a : Loc) (user password : GoString) (requestId : ReqId) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.account ∗ S.inDatabase names ∗
        isAccounts isSecure lifetime a ∗ S.left names requestId (keeps.app.action (.login user password)) }}
      (App (App (Val (a @!! go.GoType.PointerType Accounts.ty @!! go!"Login")) (Val #user)) (Val #password))
    {{ (token : GoString) (ends : w64) (got : Account.Result),
        RET (PairV (PairV #token #ends) #(W64 (got.status : Int)));
        ⌜(∃ (isToken : Secret.IsToken token) (now : Nat), got = .issued token isToken now ∧ uint.nat ends = now + lifetime) ∨
          got = .refused ∨ got = .unavailable⌝ ∗
        S.acted names requestId (keeps.app.action (.login user password)) (keeps.app.result got) }} := by
  wp_start as ⟨#Hdb, #Haccounts, Hleft⟩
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
    iapply fupd_wp
    imod S.take names requestId _ S.unavailable (fun state => S.refuses state _) $$ Hdb Hleft with Hleft
    imodintro
    wp_auto
    rw [show W64 503 = W64 (Account.Result.unavailable.status : Int) from rfl]
    iapply HΦ $$ %(go!"") %(W64 0) %Account.Result.unavailable
    rw [keeps.unavailable]
    iframe Hleft
    ipureintro; exact .inr (.inr rfl)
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
      ⌜result = keeps.app.result (if isIssued then .issued token isToken (uint.nat now) else .refused)⌝))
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
          exact keeps.commits (Account.commits_wrongPassword fun _ here => nomatch seenText.symm.trans here)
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
        exact keeps.commits (Account.commits_wrongPassword fun _ here => by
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
      exact keeps.commits (Account.commits_issued (isToken := isToken) seenText fits (by simpa using isUsed) endsFits _
        (by rw [ends, isNumber]))
    iexists true
    iframe isIssued
    ipureintro; rfl
  cases committed with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    icases Hout with ⟨Hleft, -⟩
    wp_auto
    rw [show W64 503 = W64 (Account.Result.unavailable.status : Int) from rfl]
    iapply HΦ $$ %(go!"") %(W64 0) %Account.Result.unavailable
    rw [keeps.unavailable]
    iframe Hleft
    ipureintro; exact .inr (.inr rfl)
  | true =>
    simp only [↓reduceIte]
    icases Hout with ⟨%result, Hleft, %isIssued, isIssued, %isResult⟩
    subst isResult
    cases isIssued with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      wp_auto
      rw [show W64 403 = W64 (Account.Result.refused.status : Int) from rfl]
      iapply HΦ $$ %(go!"") %(W64 0) %Account.Result.refused
      iframe Hleft
      ipureintro; exact .inr (.inl rfl)
    | true =>
      simp only [↓reduceIte]
      wp_auto
      rw [show W64 200 = W64 ((Account.Result.issued token isToken (uint.nat now)).status : Int) from rfl]
      iapply HΦ $$ %token %(now + accounts.lifetime') %(Account.Result.issued token isToken (uint.nat now))
      iframe Hleft
      ipureintro; exact .inl ⟨isToken, _, rfl, ends⟩

/-- `SetCookie` gives the client the token of its session. -/
theorem wp_SetCookie (a w : Loc) (response : Response) (token : GoString) (isToken : Secret.IsToken token) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.account ∗ isAccounts isSecure lifetime a ∗
        ownWriter w response }}
      (App (App (Val (a @!! go.GoType.PointerType Accounts.ty @!! go!"SetCookie")) (Val #w)) (Val #token))
    {{ RET #(); ownWriter w { response with fields := response.fields ++ [Account.sessionCookie isSecure token] } }} := by
  wp_start as ⟨#Haccounts, Hw⟩
  unfold isAccounts
  iNamed Haccounts
  iStructNamed Ha
  wp_auto
  have isCookie : (⟨Bytes.toLower go!"Set-Cookie", go!"token=" ++ token ++ accounts.attributes'⟩ : Wandler.Field) =
      Account.sessionCookie isSecure token := by
    rw [Hattributes, show Bytes.toLower go!"Set-Cookie" = ascii "set-cookie" by decide +kernel]; rfl
  have cookie : (⟨go!"Set-Cookie", go!"token=" ++ token ++ accounts.attributes'⟩ : Wandler.Field).Addable :=
    (Wandler.Field.addable_lower _).1 (isCookie ▸ Account.sessionCookie_valid isSecure isToken)
  wp_apply wp_ResponseWriter_AddHeader w _ ⟨go!"Set-Cookie", go!"token=" ++ token ++ accounts.attributes'⟩ cookie
    $$ [$Hw] as Hw
  rw [isCookie]
  iapply HΦ $$ Hw

/-! ## The handlers -/

variable (has : S.HasAccounts isSecure lifetime)

/-- The response for the result of an action on accounts has been written. -/
theorem answered (w : Loc) (requestId : ReqId) (did : Account.Action) (got : Account.Result) (written : Response)
    (same : written = got.response isSecure lifetime) (Φ : val → IProp GF) :
    ⊢ (∀ response : Response, ownWriter w response ∗ ⌜response.Valid⌝ ∗
        S.app.remaining names requestId (.respond response) -∗ Φ #()) -∗
      ownWriter w written -∗
      S.acted names requestId (has.app.action did) (has.app.result got) -∗ Φ #() := by
  iintro HΦ Hw Hleft
  iapply StoredApp.answer S names w requestId (has.app.action did) (has.app.result got) _ Φ
    (same.trans (has.response did got).symm) $$ HΦ Hw Hleft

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

theorem wp_IsAccount (user password : GoString) :
    {{ (True : IProp GF) }} (App (App (Val (@! IsAccount)) (Val #user)) (Val #password))
    {{ RET #(decide (Account.IsAccount user password)); True }} := by
  wp_start
  wp_auto
  wp_apply input.wp_IsName
  by_cases isName : IsName user
  · wp_if isName
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %inMemory
    rw [show decide (Account.IsAccount user password) = decide (uint.Z (W64 8) ≤ uint.Z (W64 (password.length : Int))) from
      decide_eq_decide.2 ⟨fun h => by have := h.2; unfold Account.minPassword at this; word,
        fun h => ⟨isName, by unfold Account.minPassword; word⟩⟩]
    iapply HΦ; itrivial
  · wp_if isName
    rw [decide_false_of fun h : Account.IsAccount user password => isName h.1]
    iapply HΦ; itrivial

theorem notIssued {got : Account.Result} (is : (got = .registered ∨ got = .taken ∨ got = .unavailable) ∨
    (got = .loggedOut ∨ got = .refused ∨ got = .unavailable)) (token : Account.Token) (isToken : Secret.IsToken token)
    (now : Account.Seconds) : got ≠ .issued token isToken now := by
  rcases is with (rfl | rfl | rfl) | (rfl | rfl | rfl) <;> nofun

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
  wp_auto
  wp_apply wp_IsAccount
  unfold StoredApp.HasAccounts.registers
  by_cases isAccount : Account.IsAccount (segmentOf values (ascii "user")) request.body
  · dsimp only
    rw [ite_eq_left isAccount]
    wp_if isAccount
    wp_apply wp_Register names has.toKeepsAccounts a _ _ requestId $$ [$Hpkg $Hdb $Haccounts $Hleft] as %got ⟨%is, Hleft⟩
    wp_apply wp_answer (isSecure := isSecure) (lifetime := lifetime) w got (notIssued (.inl is)) $$ [$Hw] as Hw
    iapply answered names has w requestId _ got _ rfl _ $$ [HΦ] Hw Hleft
    iintro %response Hanswer
    iapply HΦ $$ Hanswer
  · dsimp only
    rw [ite_eq_right isAccount]
    wp_if isAccount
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
  wp_apply wp_Login names has.toKeepsAccounts a _ _ requestId $$ [$Hpkg $Hdb $Haccounts $Hleft]
    as %token %ends %got ⟨%is, Hleft⟩
  have other (notLoggedIn : got.status ≠ 200) (small : got.status < 2 ^ 64) : ¬ W64 (got.status : Int) = W64 200 :=
    fun same => notLoggedIn (by have := congrArg uint.nat same; word)
  rcases is with ⟨isToken, now, rfl, isEnd⟩ | is
  · rw [show W64 ((Account.Result.issued token isToken now).status : Int) = W64 200 from rfl]
    wp_auto
    wp_apply wp_SetCookie (isSecure := isSecure) (lifetime := lifetime) a w _ token isToken $$ [$Hpkg $Haccounts $Hw] as Hw
    wp_apply wp_FormatUint
    rw [isEnd]
    wp_apply wp_ResponseWriter_AddHeader w _ ⟨go!"Session-Ends", Bytes.ofNat (now + lifetime)⟩
      ((Wandler.Field.addable_lower _).1 (Account.endsField_valid _)) $$ [$Hw] as Hw
    wp_apply wp_ResponseWriter_Write $$ [$Hw] as Hw
    iapply answered names has w requestId _ (.issued token isToken now) _ ?_ Φ $$ [HΦ] Hw Hleft
    · rfl
    · iintro %response Hanswer
      iapply HΦ $$ Hanswer
  · have notOk : ¬ W64 (got.status : Int) = W64 200 := by rcases is with rfl | rfl <;> exact other (by decide) (by decide)
    wp_if notOk
    wp_apply wp_answer (isSecure := isSecure) (lifetime := lifetime) w got (notIssued (.inr (.inr is))) $$ [$Hw] as Hw
    iapply answered names has w requestId _ got _ rfl _ $$ [HΦ] Hw Hleft
    iintro %response Hanswer
    iapply HΦ $$ Hanswer

theorem ServeLogout_does (a : Loc) :
    S.inDatabase (GF := GF) names ∗ isAccounts isSecure lifetime a ⊢
      S.app.does names (methods (go.GoType.PointerType Accounts.ty) go!"ServeLogout" #a) has.logsOut := by
  iintro ⟨#Hdb, #Haccounts⟩
  ihave #Hpkg := isAccounts_init a $$ Haccounts
  wp_route
  wp_apply wp_Token $$ [$Hr] as -
  unfold StoredApp.HasAccounts.logsOut
  wp_apply wp_Logout names has.toKeepsAccounts a _ requestId $$ [$Hpkg $Hdb $Haccounts $Hleft] as %got ⟨%is, Hleft⟩
  wp_apply wp_answer (isSecure := isSecure) (lifetime := lifetime) w got (notIssued (.inr is)) $$ [$Hw] as Hw
  iapply answered names has w requestId _ got _ rfl _ $$ [HΦ] Hw Hleft
  iintro %response Hanswer
  iapply HΦ $$ Hanswer

theorem ServeLogoutAll_does (a : Loc) :
    S.inDatabase (GF := GF) names ∗ isAccounts isSecure lifetime a ⊢
      S.app.does names (methods (go.GoType.PointerType Accounts.ty) go!"ServeLogoutAll" #a) has.logsOutAll := by
  iintro ⟨#Hdb, #Haccounts⟩
  ihave #Hpkg := isAccounts_init a $$ Haccounts
  wp_route
  wp_apply wp_Token $$ [$Hr] as -
  unfold StoredApp.HasAccounts.logsOutAll
  wp_apply wp_LogoutAll names has.toKeepsAccounts a _ requestId $$ [$Hpkg $Hdb $Haccounts $Hleft] as %got ⟨%is, Hleft⟩
  wp_apply wp_answer (isSecure := isSecure) (lifetime := lifetime) w got (notIssued (.inr is)) $$ [$Hw] as Hw
  iapply answered names has w requestId _ got _ rfl _ $$ [HΦ] Hw Hleft
  iintro %response Hanswer
  iapply HΦ $$ Hanswer

end proof

end github_com.iasakura.wandler.account

end Perennial
