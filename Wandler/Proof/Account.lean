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
  | .changed => (6, [], 0)
  | .limited => (7, [], 0)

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

/-! ## The count of wrong passwords

Nothing is proved of it but that these functions return. When the server answers `limited` is not in the model. -/

theorem wp_readFailures (row : GoString) :
    {{ (True : IProp GF) }} (App (Val (@! readFailures)) (Val #row))
    {{ (count start : w64), RET (PairV #count #start); True }} := by
  wp_start
  wp_auto
  wp_apply wp_Cut as %first %second %isCut -
  wp_apply wp_numberOf as %count -
  wp_apply wp_numberOf as %start -
  iapply HΦ
  itrivial

theorem wp_isNear (start now : w64) :
    {{ (True : IProp GF) }} (App (App (Val (@! isNear)) (Val #start)) (Val #now))
    {{ (near : Bool), RET #near; True }} := by
  wp_start
  wp_auto
  wp_if_destruct
  · iapply HΦ; itrivial
  · iapply HΦ; itrivial

theorem wp_isLimited (row : GoString) (now : w64) :
    {{ (True : IProp GF) }} (App (App (Val (@! isLimited)) (Val #row)) (Val #now))
    {{ (limited : Bool), RET #limited; True }} := by
  wp_start
  wp_auto
  wp_apply wp_readFailures as %count %start -
  wp_if_destruct
  · wp_apply wp_isNear as %near -
    iapply HΦ; itrivial
  · iapply HΦ; itrivial

theorem wp_withFailure (row : GoString) (now : w64) :
    {{ (True : IProp GF) }} (App (App (Val (@! withFailure)) (Val #row)) (Val #now))
    {{ (after : GoString), RET #after; True }} := by
  wp_start
  wp_auto
  wp_apply wp_readFailures as %count %start -
  wp_apply wp_isNear as %near -
  cases near with
  | false =>
    wp_auto
    wp_apply wp_FormatUint
    iapply HΦ; itrivial
  | true =>
    wp_auto
    wp_apply wp_FormatUint
    wp_apply wp_FormatUint
    iapply HΦ; itrivial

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

/-! ## Whether a password is right -/

/-- What `admit` returns for a verdict. -/
def _root_.Wandler.Account.Verdict.code : Account.Verdict → w64 × Bool
  | .right => (W64 0, true)
  | .wrong => (W64 403, true)
  | .limited => (W64 429, true)
  | .changed => (W64 0, false)

/-- `textOf` returns some text. That it is the one of the user is found out by `admit`. -/
theorem wp_textOf (user : GoString) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.account ∗ S.inDatabase names }}
      (App (Val (@! textOf)) (Val #user))
    {{ (text : GoString) (failed : w64), RET (PairV #text #failed);
        ⌜failed = W64 0 ∨ failed = W64 503 ∨ failed = W64 429⌝ }} := by
  wp_start as #Hdb
  wp_auto
  wp_apply clock.wp_Unix as %now -
  wp_apply S.wp_BeginView_only names $$ [$Hdb] as %v %sees Hv
  wp_apply kv.wp_View_Get $$ [$Hv] as %text ⟨Hv, -⟩
  wp_apply kv.wp_View_Get $$ [$Hv] as %failures ⟨Hv, -⟩
  wp_apply kv.wp_View_End $$ [$Hv]
  cases sees.isSome with
  | false =>
    wp_auto
    iapply HΦ
    ipureintro; exact .inr (.inl rfl)
  | true =>
    wp_auto
    wp_apply wp_isLimited as %limited -
    cases limited with
    | true =>
      wp_auto
      iapply HΦ
      ipureintro; exact .inr (.inr rfl)
    | false =>
      wp_auto
      iapply HΦ
      ipureintro; exact .inl rfl

/-- `admit` finds out what becomes of a password. What follows from it is said by `Account.Judges`. -/
theorem wp_admit (t : w64) (user text : GoString) (isRight : Bool) (now : w64) :
    {{ S.inDatabase (GF := GF) names ∗ kvTxn t {} }}
      (App (App (App (App (App (Val (@! admit)) (Val #t)) (Val #user)) (Val #text)) (Val #isRight)) (Val #now))
    {{ (verdict : Account.Verdict) (txn : KvTxn), RET (PairV #verdict.code.1 #verdict.code.2);
        kvTxn t txn ∗ ⌜Account.Judges txn user text isRight verdict⌝ }} := by
  wp_start as ⟨#Hdb, Ht⟩
  wp_auto
  wp_apply S.wp_Get names t _ user _ $$ [$Hdb $Ht] as %seen Ht
  by_cases same : seen.join.getD (go!"") = text
  case neg =>
    wp_if same
    rw [show (PairV #(W64 0) #false : val) =
      PairV #Account.Verdict.changed.code.1 #Account.Verdict.changed.code.2 from rfl]
    iapply HΦ $$ %Account.Verdict.changed %_
    iframe Ht
    ipureintro; trivial
  wp_if same
  cases seenText : seen.join with
  | none =>
    simp only [Option.isSome_none]
    wp_auto
    rw [show (PairV #(W64 403) #true : val) =
      PairV #Account.Verdict.wrong.code.1 #Account.Verdict.wrong.code.2 from rfl]
    iapply HΦ $$ %Account.Verdict.wrong %_
    iframe Ht
    ipureintro; exact Account.judges_nobody seenText
  | some stored =>
  obtain rfl : stored = text := by rw [seenText] at same; exact same
  simp only [Option.isSome_some]
  wp_auto
  wp_apply S.wp_Get names t _ user _ $$ [$Hdb $Ht] as %failures Ht
  wp_apply wp_isLimited as %limited -
  cases limited with
  | true =>
    wp_auto
    rw [show (PairV #(W64 429) #true : val) =
      PairV #Account.Verdict.limited.code.1 #Account.Verdict.limited.code.2 from rfl]
    iapply HΦ $$ %Account.Verdict.limited %_
    iframe Ht
    ipureintro; exact Account.judges_limited (text := stored) (isRight := isRight) rfl
  | false =>
  wp_auto
  cases isRight with
  | false =>
    wp_auto
    wp_apply wp_withFailure as %row -
    wp_apply kv.wp_Put $$ [$Ht] as Ht
    rw [show (PairV #(W64 403) #true : val) =
      PairV #Account.Verdict.wrong.code.1 #Account.Verdict.wrong.code.2 from rfl]
    iapply HΦ $$ %Account.Verdict.wrong %_
    iframe Ht
    ipureintro; exact Account.judges_wrong seenText rfl row
  | true =>
    wp_auto
    rw [show (PairV #(W64 0) #true : val) =
      PairV #Account.Verdict.right.code.1 #Account.Verdict.right.code.2 from rfl]
    iapply HΦ $$ %Account.Verdict.right %_
    iframe Ht
    ipureintro; exact ⟨rfl, seen, failures, seenText, rfl⟩

/-! ## The handlers -/

theorem wp_respond_after (w : Loc) (written : Response) (status : Nat) (body : GoString)
    (isStatus : 200 ≤ status ∧ status ≤ 599) :
    {{ (ownWriter w written : IProp GF) }}
      (App (App (App (Val (@! respond)) (Val #w)) (Val #(W64 (status : Int)))) (Val #body))
    {{ RET #(); ownWriter w { written with status := status, body := written.body ++ body } }} := by
  wp_start as Hw
  wp_auto
  wp_apply wp_ResponseWriter_WriteHeader w _ status isStatus $$ [$Hw] as Hw
  wp_apply wp_ResponseWriter_Write $$ [$Hw] as Hw
  iapply HΦ $$ Hw

theorem wp_respond (w : Loc) (status : Nat) (body : GoString) (isStatus : 200 ≤ status ∧ status ≤ 599) :
    {{ (ownWriter w .initial : IProp GF) }}
      (App (App (App (Val (@! respond)) (Val #w)) (Val #(W64 (status : Int)))) (Val #body))
    {{ RET #(); ownWriter w { status := status, body := body } }} := by
  iintro %Φ Hw HΦ
  wp_apply wp_respond_after w _ status body isStatus $$ [$Hw] as Hw
  rw [show ({ status := status, body := body } : Response) =
    { status := status, body := [] ++ body } from rfl]
  iapply HΦ $$ Hw

variable {S} {isSecure : Bool} {lifetime : Nat}

theorem writer_same (w : Loc) {written response : Response} (same : written = response) (Φ : val → IProp GF) :
    ⊢ (ownWriter w response -∗ Φ #()) -∗ ownWriter w written -∗ Φ #() := by
  subst same
  iintro HΦ Hw
  iapply HΦ $$ Hw

/-- `answer` writes what the model says of a result that is no new session, and no new password. -/
theorem wp_answer (w : Loc) (got : Account.Result)
    (other : got ≠ .changed ∧ ∀ token isToken now, got ≠ .issued token isToken now) :
    {{ (ownWriter w .initial : IProp GF) }} (App (App (Val (@! answer)) (Val #w)) (Val #(W64 (got.status : Int))))
    {{ RET #(); ownWriter w (got.response isSecure lifetime) }} := by
  wp_start as Hw
  cases got with
  | issued => exact absurd rfl (other.2 _ _ _)
  | changed => exact absurd rfl other.1
  | limited =>
    unfold Account.Result.status
    wp_auto
    wp_apply wp_ResponseWriter_AddHeader w _ ⟨go!"Retry-After", go!"60"⟩ (by decide) $$ [$Hw] as Hw
    wp_apply wp_respond_after w _ 429 _ (by decide) $$ [$Hw] as Hw
    iapply writer_same w ?_ Φ $$ HΦ Hw
    have lower : Bytes.toLower go!"Retry-After" = ascii "retry-after" := by decide +kernel
    unfold Account.Result.response
    dsimp only
    rw [lower]
    rfl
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

/-- An action on accounts that the model allows without asking the database. -/
theorem take (requestId : ReqId) (did : Account.Action) (got : Account.Result)
    (commits : Account.Commits lifetime {} did got) :
    ⊢ S.inDatabase (GF := GF) names -∗ S.left names requestId (keeps.app.action did) ={⊤}=∗
      S.acted names requestId (keeps.app.action did) (keeps.app.result got) := by
  unfold StoredApp.inDatabase
  iintro ⟨#Happ, #Hdb⟩ Hleft
  unfold App.inDatabase
  imod inv_acc (E := ⊤) (N := kvN) (fun _ _ => CoPset.mem_full) $$ Hdb with ⟨>Hstored, Hclose⟩
  unfold App.stored
  icases Hstored with ⟨%db, %state, Hs, Hstate, %stores, Hdoubt⟩
  obtain ⟨after, step, storesAfter⟩ := keeps.commits commits db.store state stores (KvTxn.current_empty _)
  imod S.app.commit names appN_sub_kv requestId _ _ state after _ step $$ Happ Hstate Hleft with ⟨Hstate, Hleft⟩
  imod Hclose $$ [Hs Hstate Hdoubt] with -
  · inext
    iexists db, after
    iframe Hs Hstate Hdoubt
    ipureintro; rwa [KvTxn.apply_empty] at storesAfter
  imodintro
  iexact Hleft

/-- The request is over, as `textOf` says: the database has failed, or too many passwords were wrong. -/
theorem failed (requestId : ReqId) (did : Account.Action) {user : Account.UserName} {password : Account.Password}
    (shows : did.Shows user password) {status : w64} (isFailed : status = W64 503 ∨ status = W64 429) :
    ⊢ S.inDatabase (GF := GF) names -∗ S.left names requestId (keeps.app.action did) ={⊤}=∗
      ∃ got : Account.Result, ⌜status = W64 (got.status : Int) ∧ (got = .limited ∨ got = .unavailable)⌝ ∗
        S.acted names requestId (keeps.app.action did) (keeps.app.result got) := by
  iintro #Hdb Hleft
  rcases isFailed with rfl | rfl
  · imod S.take names requestId _ S.unavailable (fun state => S.refuses state _) $$ Hdb Hleft with Hleft
    imodintro
    iexists Account.Result.unavailable
    rw [keeps.unavailable]
    iframe Hleft
    ipureintro; exact ⟨rfl, .inr rfl⟩
  · imod take names keeps requestId did .limited (Account.judges_limited (text := []) (isRight := true) rfl shows)
      $$ Hdb Hleft with Hleft
    imodintro
    iexists Account.Result.limited
    iframe Hleft
    ipureintro; exact ⟨rfl, .inl rfl⟩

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
          got = .refused ∨ got = .limited ∨ got = .unavailable⌝ ∗
        S.acted names requestId (keeps.app.action (.login user password)) (keeps.app.result got) }} := by
  wp_start as ⟨#Hdb, #Haccounts, Hleft⟩
  unfold isAccounts
  iNamed Haccounts
  iStructNamed Ha
  have shows : (Account.Action.login user password).Shows user password := .inl rfl
  wp_auto
  wp_apply wp_textOf S names user $$ [$Hdb] as %text %early %isEarly
  rcases isEarly with rfl | isFailed
  case inr =>
    have notZero : ¬ early = W64 0 := by rcases isFailed with rfl | rfl <;> decide
    iapply fupd_wp
    imod failed names keeps requestId _ shows isFailed $$ Hdb Hleft with ⟨%got, ⟨%isGot, %is⟩, Hleft⟩
    imodintro
    wp_if notZero
    rw [isGot]
    iapply HΦ $$ %(go!"") %(W64 0) %got
    iframe Hleft
    ipureintro; exact .inr (.inr is)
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
  ipersist now
  ipersist ends
  ihave Hfound : (∃ status : w64, status_ptr ↦ status : IProp GF) $$ [status]
  · iexists _
    iframe
  wp_apply S.wp_DoOrStop names requestId _ _ _ _
    iprop(∃ status : w64, status_ptr ↦ status)
    (fun result => iprop(∃ got : Account.Result, status_ptr ↦ W64 (got.status : Int) ∗
      ⌜result = keeps.app.result got ∧ (got = .issued token isToken (uint.nat now) ∨ got = .refused ∨ got = .limited)⌝))
    (fun result => by iintro ⟨%got, status, -⟩; iexists _; iframe)
    $$ [$Hdb $Hstop $Hleft $Hfound] as %committed Hout
  · iintro !> %t %Ψ !> ⟨⟨%before, status⟩, Ht⟩ HΨ
    rw [← recv_eq_func_mk BAnon (BNamed "t")]
    wp_call
    wp_auto
    wp_apply wp_admit S names t user text (Secret.fits text password) now $$ [$Hdb $Ht] as %verdict %txn ⟨Ht, %judges⟩
    cases verdict with
    | changed =>
      unfold Account.Verdict.code
      wp_auto
      iapply HΨ $$ %false %_
      iframe Ht
      simp only [Bool.false_eq_true, ↓reduceIte]
      iexists _
      iframe status
    | wrong =>
      unfold Account.Verdict.code
      wp_auto
      iapply HΨ $$ %true %_
      iframe Ht
      simp only [↓reduceIte]
      iexists _
      isplitr
      · ipureintro; exact keeps.commits (judges shows rfl)
      iexists Account.Result.refused
      rw [show W64 403 = W64 (Account.Result.refused.status : Int) from rfl]
      iframe status
      ipureintro; exact ⟨rfl, .inr (.inl rfl)⟩
    | limited =>
      unfold Account.Verdict.code
      wp_auto
      iapply HΨ $$ %true %_
      iframe Ht
      simp only [↓reduceIte]
      iexists _
      isplitr
      · ipureintro; exact keeps.commits (judges shows)
      iexists Account.Result.limited
      rw [show W64 429 = W64 (Account.Result.limited.status : Int) from rfl]
      iframe status
      ipureintro; exact ⟨rfl, .inr (.inr rfl)⟩
    | right =>
    unfold Account.Verdict.code
    obtain ⟨fits, seen, failures, seenText, rfl⟩ := judges
    wp_auto
    wp_apply S.wp_Get names t _ _ _ $$ [$Hdb $Ht] as %used Ht
    cases isUsed : used.join.isSome with
    | true =>
      wp_auto
      iapply HΨ $$ %false %_
      iframe Ht
      simp only [Bool.false_eq_true, ↓reduceIte]
      iexists _
      iframe status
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
    iexists Account.Result.issued token isToken (uint.nat now)
    rw [show W64 200 = W64 ((Account.Result.issued token isToken (uint.nat now)).status : Int) from rfl]
    iframe status
    ipureintro; exact ⟨rfl, .inl rfl⟩
  cases committed with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    icases Hout with ⟨Hleft, -⟩
    wp_auto
    rw [show W64 503 = W64 (Account.Result.unavailable.status : Int) from rfl]
    iapply HΦ $$ %(go!"") %(W64 0) %Account.Result.unavailable
    rw [keeps.unavailable]
    iframe Hleft
    ipureintro; exact .inr (.inr (.inr rfl))
  | true =>
    simp only [↓reduceIte]
    icases Hout with ⟨%result, Hleft, %got, status, ⟨%isResult, %isGot⟩⟩
    subst isResult
    rcases isGot with rfl | rfl | rfl
    · rw [show W64 ((Account.Result.issued token isToken (uint.nat now)).status : Int) = W64 200 from rfl]
      wp_auto
      rw [show W64 200 = W64 ((Account.Result.issued token isToken (uint.nat now)).status : Int) from rfl]
      iapply HΦ $$ %token %(now + accounts.lifetime') %(Account.Result.issued token isToken (uint.nat now))
      iframe Hleft
      ipureintro; exact .inl ⟨isToken, _, rfl, ends⟩
    · rw [show W64 (Account.Result.refused.status : Int) = W64 403 from rfl]
      wp_auto
      rw [show W64 403 = W64 (Account.Result.refused.status : Int) from rfl]
      iapply HΦ $$ %(go!"") %(W64 0) %Account.Result.refused
      iframe Hleft
      ipureintro; exact .inr (.inl rfl)
    · rw [show W64 (Account.Result.limited.status : Int) = W64 429 from rfl]
      wp_auto
      rw [show W64 429 = W64 (Account.Result.limited.status : Int) from rfl]
      iapply HΦ $$ %(go!"") %(W64 0) %Account.Result.limited
      iframe Hleft
      ipureintro; exact .inr (.inr (.inl rfl))

theorem wp_ChangePassword (a : Loc) (user current next : GoString) (requestId : ReqId) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.account ∗ S.inDatabase names ∗
        isAccounts isSecure lifetime a ∗
        S.left names requestId (keeps.app.action (.changePassword user current next)) }}
      (App (App (App (Val (a @!! go.GoType.PointerType Accounts.ty @!! go!"ChangePassword")) (Val #user)) (Val #current))
        (Val #next))
    {{ (got : Account.Result), RET #(W64 (got.status : Int));
        ⌜got = .changed ∨ got = .refused ∨ got = .limited ∨ got = .unavailable⌝ ∗
        S.acted names requestId (keeps.app.action (.changePassword user current next)) (keeps.app.result got) }} := by
  wp_start as ⟨#Hdb, #Haccounts, Hleft⟩
  unfold isAccounts
  iNamed Haccounts
  iStructNamed Ha
  have shows : (Account.Action.changePassword user current next).Shows user current := .inr ⟨next, rfl⟩
  wp_auto
  wp_apply wp_textOf S names user $$ [$Hdb] as %text %early %isEarly
  rcases isEarly with rfl | isFailed
  case inr =>
    have notZero : ¬ early = W64 0 := by rcases isFailed with rfl | rfl <;> decide
    iapply fupd_wp
    imod failed names keeps requestId _ shows isFailed $$ Hdb Hleft with ⟨%got, ⟨%isGot, %is⟩, Hleft⟩
    imodintro
    wp_if notZero
    rw [isGot]
    iapply HΦ $$ %got
    iframe Hleft
    ipureintro; exact .inr (.inr is)
  wp_auto
  wp_apply secret.wp_Fits
  wp_apply secret.wp_Hash as %nextText %fitsNext
  wp_apply clock.wp_Unix as %now %inTime
  ipersist user
  ipersist text
  ipersist isRight
  ipersist nextText
  ipersist now
  ihave Hfound : (∃ status : w64, status_ptr ↦ status : IProp GF) $$ [status]
  · iexists _
    iframe
  wp_apply S.wp_DoOrStop names requestId _ _ _ _
    iprop(∃ status : w64, status_ptr ↦ status)
    (fun result => iprop(∃ got : Account.Result, status_ptr ↦ W64 (got.status : Int) ∗
      ⌜result = keeps.app.result got ∧ (got = .changed ∨ got = .refused ∨ got = .limited)⌝))
    (fun result => by iintro ⟨%got, status, -⟩; iexists _; iframe)
    $$ [$Hdb $Hstop $Hleft $Hfound] as %committed Hout
  · iintro !> %t %Ψ !> ⟨⟨%before, status⟩, Ht⟩ HΨ
    rw [← recv_eq_func_mk BAnon (BNamed "t")]
    wp_call
    wp_auto
    wp_apply wp_admit S names t user text (Secret.fits text current) now $$ [$Hdb $Ht] as %verdict %txn ⟨Ht, %judges⟩
    cases verdict with
    | changed =>
      unfold Account.Verdict.code
      wp_auto
      iapply HΨ $$ %false %_
      iframe Ht
      simp only [Bool.false_eq_true, ↓reduceIte]
      iexists _
      iframe status
    | wrong =>
      unfold Account.Verdict.code
      wp_auto
      iapply HΨ $$ %true %_
      iframe Ht
      simp only [↓reduceIte]
      iexists _
      isplitr
      · ipureintro; exact keeps.commits (judges shows rfl)
      iexists Account.Result.refused
      rw [show W64 403 = W64 (Account.Result.refused.status : Int) from rfl]
      iframe status
      ipureintro; exact ⟨rfl, .inr (.inl rfl)⟩
    | limited =>
      unfold Account.Verdict.code
      wp_auto
      iapply HΨ $$ %true %_
      iframe Ht
      simp only [↓reduceIte]
      iexists _
      isplitr
      · ipureintro; exact keeps.commits (judges shows)
      iexists Account.Result.limited
      rw [show W64 429 = W64 (Account.Result.limited.status : Int) from rfl]
      iframe status
      ipureintro; exact ⟨rfl, .inr (.inr rfl)⟩
    | right =>
    unfold Account.Verdict.code
    obtain ⟨fits, seen, failures, seenText, rfl⟩ := judges
    wp_auto
    wp_apply wp_generationOf S names t user _ $$ [$Hdb $Ht] as %generation %n ⟨Ht, %isNumber⟩
    wp_if_destruct
    · iapply HΨ $$ %false %_
      iframe Ht
      simp only [Bool.false_eq_true, ↓reduceIte]
      iexists _
      iframe status
    have small : Account.numberOf (generation.join.getD []) + 1 < 2 ^ 64 := by
      rw [← isNumber]
      word
    wp_apply kv.wp_Put $$ [$Ht] as Ht
    wp_apply wp_FormatUint
    rw [show uint.nat (n + W64 1) = Account.numberOf (generation.join.getD []) + 1 by
      rw [← isNumber] at small ⊢; word]
    wp_apply kv.wp_Put $$ [$Ht] as Ht
    iapply HΨ $$ %true %_
    iframe Ht
    simp only [↓reduceIte]
    iexists _
    isplitr
    · ipureintro; exact keeps.commits (Account.commits_changed seenText fits fitsNext small)
    iexists Account.Result.changed
    rw [show W64 200 = W64 (Account.Result.changed.status : Int) from rfl]
    iframe status
    ipureintro; exact ⟨rfl, .inl rfl⟩
  cases committed with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    icases Hout with ⟨Hleft, -⟩
    wp_auto
    rw [show W64 503 = W64 (Account.Result.unavailable.status : Int) from rfl]
    iapply HΦ $$ %Account.Result.unavailable
    rw [keeps.unavailable]
    iframe Hleft
    ipureintro; exact .inr (.inr (.inr rfl))
  | true =>
    simp only [↓reduceIte]
    icases Hout with ⟨%result, Hleft, %got, status, ⟨%isResult, %isGot⟩⟩
    subst isResult
    wp_auto
    iapply HΦ $$ %got
    iframe Hleft
    ipureintro; exact isGot.imp id fun is => is.imp id .inl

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
    (got = .loggedOut ∨ got = .refused ∨ got = .unavailable) ∨ got = .refused ∨ got = .limited ∨ got = .unavailable) :
    got ≠ .changed ∧ ∀ token isToken now, got ≠ .issued token isToken now := by
  rcases is with (rfl | rfl | rfl) | (rfl | rfl | rfl) | (rfl | rfl | rfl) <;> exact ⟨nofun, nofun⟩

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
  · have notOk : ¬ W64 (got.status : Int) = W64 200 := by
      rcases is with rfl | rfl | rfl <;> exact other (by decide) (by decide)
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
  wp_apply wp_answer (isSecure := isSecure) (lifetime := lifetime) w got (notIssued (.inr (.inl is))) $$ [$Hw] as Hw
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
  wp_apply wp_answer (isSecure := isSecure) (lifetime := lifetime) w got (notIssued (.inr (.inl is))) $$ [$Hw] as Hw
  iapply answered names has w requestId _ got _ rfl _ $$ [HΦ] Hw Hleft
  iintro %response Hanswer
  iapply HΦ $$ Hanswer

theorem ServeChangePassword_does (a : Loc) :
    S.inDatabase (GF := GF) names ∗ isAccounts isSecure lifetime a ⊢
      S.app.does names (methods (go.GoType.PointerType Accounts.ty) go!"ServeChangePassword" #a) has.changesPassword := by
  iintro ⟨#Hdb, #Haccounts⟩
  ihave #Hpkg := isAccounts_init a $$ Haccounts
  wp_route
  wp_apply wandler.wp_Lookup $$ [$Hvalues] as ⟨Hvalues, -⟩
  rw [show (Param.values values go!"user").headD [] = segmentOf values (ascii "user") from rfl]
  wp_apply wandler.wp_Request_Form $$ [$Hr] as %s %isForm ⟨Hr, Hform⟩
  unfold StoredApp.HasAccounts.changesPassword Account.formValue
  -- the answer without a new password
  have bad : Account.badNewPassword = { status := 400, body := go!"Bad new password\n" } := rfl
  cases isForm with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    icases Hform with %noForm
    rw [noForm, ite_eq_right (by decide)]
    wp_auto
    wp_apply wp_respond w 400 _ (by omega) $$ [$Hw] as Hw
    iapply HΦ $$ %Account.badNewPassword
    iframe Hleft
    rw [bad]
    iframe Hw
    ipureintro; exact Account.badNewPassword_valid
  | true =>
  simp only [↓reduceIte]
  icases Hform with ⟨%form, %isForm, Hform⟩
  rw [isForm, Option.getD_some]
  wp_auto
  wp_apply wandler.wp_Lookup $$ [$Hform] as ⟨Hform, -⟩
  rw [show (Param.values form go!"current").headD [] = segmentOf form (ascii "current") from rfl]
  wp_apply wandler.wp_Lookup $$ [$Hform] as ⟨Hform, -⟩
  rw [show (Param.values form go!"new").headD [] = segmentOf form (ascii "new") from rfl]
  generalize segmentOf form (ascii "current") = current
  generalize segmentOf form (ascii "new") = next
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %inMemory
  by_cases isLong : Account.minPassword ≤ next.length
  case neg =>
    rw [ite_eq_right isLong]
    wp_if (show uint.Z (W64 (next.length : Int)) < uint.Z (W64 8) by unfold Account.minPassword at isLong; word)
    wp_apply wp_respond w 400 _ (by omega) $$ [$Hw] as Hw
    iapply HΦ $$ %Account.badNewPassword
    iframe Hleft
    rw [bad]
    iframe Hw
    ipureintro; exact Account.badNewPassword_valid
  rw [ite_eq_left isLong]
  wp_if (show ¬ uint.Z (W64 (next.length : Int)) < uint.Z (W64 8) by unfold Account.minPassword at isLong; word)
  wp_apply wp_ChangePassword names has.toKeepsAccounts a _ _ _ requestId $$ [$Hpkg $Hdb $Haccounts $Hleft]
    as %got ⟨%is, Hleft⟩
  rcases is with rfl | is
  · rw [show W64 (Account.Result.changed.status : Int) = W64 200 from rfl]
    wp_auto
    wp_apply wp_respond w 200 _ (by omega) $$ [$Hw] as Hw
    iapply answered names has w requestId _ .changed _ ?_ Φ $$ [HΦ] Hw Hleft
    · rfl
    · iintro %response Hanswer
      iapply HΦ $$ Hanswer
  · have notOk : ¬ W64 (got.status : Int) = W64 200 := by rcases is with rfl | rfl | rfl <;> decide
    wp_if notOk
    wp_apply wp_answer (isSecure := isSecure) (lifetime := lifetime) w got (notIssued (.inr (.inr is))) $$ [$Hw] as Hw
    iapply answered names has w requestId _ got _ rfl _ $$ [HΦ] Hw Hleft
    iintro %response Hanswer
    iapply HΦ $$ Hanswer

end proof

end github_com.iasakura.wandler.account

end Perennial
