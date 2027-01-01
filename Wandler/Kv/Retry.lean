/-
A transaction that fails, and is tried again.

`App.wp_commitTxn` (`Wandler/Kv/App.lean`) takes the action of the model even if `Commit` fails: then
the action has the result `refused`, and the request has nothing left to try. Here are the rules for a
handler that tries again. A `Commit` that fails takes no action of the model: what is left of the
request stays, and the next transaction can take the action.

`commitsTo t committed failed` says what `Commit(t)` does. The rules give it for the two kinds of
applications:

* `App.commitsTo_txn`, and the same as `App.wp_tryCommitTxn`, for an application whose whole state is
  in the database (`App.inDatabase`);
* `App.commitsTo_ownTxn`, and the same as `App.wp_tryCommitOwnTxn`, for an application that also calls
  other servers (`ownInDatabase`).

If all tries fail, `App.refuse` or `App.refuseOwn` takes the action with the result `refused`.
-/
module

public import Wandler.Kv.App
public import Wandler.Service.Database

@[expose] public section

noncomputable section

namespace Wandler

open Perennial Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt kvExt]
variable [go_gctx : GoGlobalContext] [go.IntoValInj GoString] [go.IntoValInj w64]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]

/-- `Commit` of the transaction `t` returns `Committed` and then `committed` holds, or `Failed` and
then `failed` holds, or `Unknown`. -/
def commitsTo (t : w64) (committed failed : IProp GF) : IProp GF :=
  iprop(∀ Φ : val → IProp GF,
    ((committed -∗ Φ #kvCommitted) ∧ (failed -∗ Φ #kvFailed) ∧ Φ #kvUnknown) -∗
    WP (ExternalOp kvExt.name "Commit" (Val #t)) {{ Φ }})

omit [HasExt tcpExt] [HasExt kvExt] [go.IntoValInj GoString] [go.IntoValInj w64] in
/-- What holds after `Commit` may be weakened. -/
theorem commitsTo_mono {t : w64} {committed committed' failed failed' : IProp GF}
    (hCommitted : committed ⊢ committed') (hFailed : failed ⊢ failed') :
    ⊢ commitsTo t committed failed -∗ commitsTo t committed' failed' := by
  unfold commitsTo
  iintro Hcommit %Φ HΦ
  iapply Hcommit
  isplit
  · iintro Hcommitted
    icases HΦ with ⟨HΦ, -⟩
    iapply HΦ
    iapply hCommitted $$ Hcommitted
  isplit
  · iintro Hfailed
    icases HΦ with ⟨-, HΦ, -⟩
    iapply HΦ
    iapply hFailed $$ Hfailed
  · icases HΦ with ⟨-, -, HΦ⟩
    iexact HΦ

section app
variable (A : App) [Pos.Countable A.State] [Pos.Countable A.Result] (names : AppNames)

/-- A transaction as one action of the model. If `Commit` fails, the model has taken no action: the
request `requestId` has the same left as before. -/
theorem App.wp_tryCommitTxn (Stores : KvStore → A.State → Prop) (requestId : ReqId)
    (action : A.Action) (next : A.Result → Procedure A.Action A.Result)
    (t : w64) (txn : KvTxn) (result : A.Result)
    (commits : A.Commits Stores txn action result) (Φ : val → IProp GF) :
    ⊢ A.inDatabase names Stores -∗ A.isApp names -∗ kvTxn t txn -∗
      A.remaining names requestId (.perform action next) -∗
      ((A.remaining names requestId (next result) -∗ Φ #kvCommitted) ∧
       (A.remaining names requestId (.perform action next) -∗ Φ #kvFailed) ∧
       Φ #kvUnknown) -∗
      WP (ExternalOp kvExt.name "Commit" (Val #t)) {{ Φ }} := by
  iintro #Hdb #Happ Ht Hleft HΦ
  iapply wp_kvCommit t txn $$ Ht
  rw [Std.LawfulSet.diff_empty]
  inext
  unfold App.inDatabase
  imod inv_acc (E := ⊤) (N := kvN) (fun _ _ => CoPset.mem_full) $$ Hdb with ⟨>Hstored, Hclose⟩
  unfold App.stored
  icases Hstored with ⟨%db, %state, Hs, Hstate, %stores, Hdoubt⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  iexists db
  iframe Hs
  iintro %db' %answer ⟨-, Hs, %effect⟩
  rcases effect with ⟨rfl, rfl⟩ | ⟨settled, settles, effect⟩
  · imod Hmask
    imod Hclose $$ [Hs Hstate Hdoubt] with -
    · inext
      iexists db', state
      iframe Hs Hstate Hdoubt
      ipureintro; exact stores
    iintro !> -
    icases HΦ with ⟨-, HΦ, -⟩
    iapply HΦ $$ Hleft
  rcases effect with ⟨rfl, current, rfl⟩ | ⟨rfl, -, rfl⟩
  · imod Hmask
    imod A.settle names Stores appN_sub_kv settles state stores $$ Happ Hstate Hdoubt
      with ⟨%state', Hstate, %stores', Hdoubt⟩
    obtain ⟨stateAfter, step, storesAfter⟩ := commits settled.store state' stores' current
    imod A.commit names appN_sub_kv requestId action next state' stateAfter result step
      $$ Happ Hstate Hleft with ⟨Hstate, Hleft⟩
    imod Hclose $$ [Hs Hstate Hdoubt] with -
    · inext
      iexists { settled with store := txn.apply settled.store }, stateAfter
      iframe Hs Hstate Hdoubt
      ipureintro; exact storesAfter
    iintro !> -
    icases HΦ with ⟨HΦ, -⟩
    iapply HΦ $$ Hleft
  · imod Hmask
    imod A.settle names Stores appN_sub_kv settles state stores $$ Happ Hstate Hdoubt
      with ⟨%state', Hstate, %stores', Hdoubt⟩
    icases HΦ with ⟨-, -, HΦ⟩
    imod Hclose $$ [Hs Hstate Hdoubt Hleft] with -
    · inext
      iexists { settled with inDoubt := settled.inDoubt ++ [txn] }, state'
      iframe Hs Hstate
      isplitr
      · ipureintro; exact stores'
      iapply BigSepL.bigSepL_snoc.2
      iframe Hdoubt
      iapply (A.inDoubt_iff names Stores txn).mpr
      iexists requestId, action, next, result
      iframe Hleft
      ipureintro; exact commits
    iintro !> -
    iexact HΦ

/-- `App.wp_tryCommitTxn`, where `kept` is what the handler has besides. -/
theorem App.commitsTo_txn (Stores : KvStore → A.State → Prop) (requestId : ReqId)
    (action : A.Action) (next : A.Result → Procedure A.Action A.Result)
    (t : w64) (txn : KvTxn) (result : A.Result)
    (commits : A.Commits Stores txn action result) (kept : IProp GF) :
    ⊢ A.inDatabase names Stores -∗ A.isApp names -∗ kvTxn t txn -∗
      A.remaining names requestId (.perform action next) -∗ kept -∗
      commitsTo t iprop(A.remaining names requestId (next result) ∗ kept)
        iprop(A.remaining names requestId (.perform action next) ∗ kept) := by
  iintro #Hdb #Happ Ht Hleft Hkept
  unfold commitsTo
  iintro %Φ HΦ
  iapply A.wp_tryCommitTxn names Stores requestId action next t txn result commits Φ
    $$ Hdb Happ Ht Hleft
  isplit
  · iintro Hleft
    icases HΦ with ⟨HΦ, -⟩
    iapply HΦ
    iframe
  isplit
  · iintro Hleft
    icases HΦ with ⟨-, HΦ, -⟩
    iapply HΦ
    iframe
  · icases HΦ with ⟨-, -, HΦ⟩
    iexact HΦ

end app

section own
variable [HasExt dialExt]
variable {State Action Result : Type} [Pos.Countable State] [Pos.Countable Result]
variable {initial : State} {step : State → Action → Result → State → Prop}
  {procedure : Request → Procedure (CallAction Action) (CallResult Result)}
  {environment : WithCalls State → WithCalls State → Prop}
variable (names : CallNames)

/-- A transaction as one action of the application itself. If `Commit` fails, the model has taken no
action: the request `requestId` has the same left as before. -/
theorem App.wp_tryCommitOwnTxn (Stores : KvStore → State → Prop) (requestId : ReqId)
    (action : Action)
    (next : CallResult Result → Procedure (CallAction Action) (CallResult Result))
    (t : w64) (txn : KvTxn) (result : Result)
    (commits : CommitsOwn step Stores txn action result) (Φ : val → IProp GF) :
    ⊢ ownInDatabase initial step procedure names Stores environment -∗ callsInv State names -∗
      (App.withCalls initial step procedure environment).isApp names.app -∗ kvTxn t txn -∗
      (App.withCalls initial step procedure environment).remaining names.app requestId
        (.perform (.own action) next) -∗
      (((App.withCalls initial step procedure environment).remaining names.app requestId
            (next (.own result)) -∗ Φ #kvCommitted) ∧
       ((App.withCalls initial step procedure environment).remaining names.app requestId
            (.perform (.own action) next) -∗ Φ #kvFailed) ∧
       Φ #kvUnknown) -∗
      WP (ExternalOp kvExt.name "Commit" (Val #t)) {{ Φ }} := by
  iintro #Hdb #Hcalls #Happ Ht Hleft HΦ
  iapply wp_kvCommit t txn $$ Ht
  rw [Std.LawfulSet.diff_empty]
  inext
  unfold ownInDatabase
  imod inv_acc (E := ⊤) (N := kvN) (fun _ _ => CoPset.mem_full) $$ Hdb with ⟨>Hstored, Hclose⟩
  unfold ownStored
  icases Hstored with ⟨%db, %value, Hs, Hown, %stores, Hdoubt⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  iexists db
  iframe Hs
  iintro %db' %answer ⟨-, Hs, %effect⟩
  rcases effect with ⟨rfl, rfl⟩ | ⟨settled, settles, effect⟩
  · imod Hmask
    imod Hclose $$ [Hs Hown Hdoubt] with -
    · inext
      iexists db', value
      iframe Hs Hown Hdoubt
      ipureintro; exact stores
    iintro !> -
    icases HΦ with ⟨-, HΦ, -⟩
    iapply HΦ $$ Hleft
  rcases effect with ⟨rfl, current, rfl⟩ | ⟨rfl, -, rfl⟩
  · imod Hmask
    imod App.settleOwn names Stores callN_sub_kv appN_sub_kv_call settles value stores
      $$ Hcalls Happ Hown Hdoubt with ⟨%value', Hown, %stores', Hdoubt⟩
    obtain ⟨valueAfter, allowed, storesAfter⟩ := commits settled.store value' stores' current
    imod App.commitOwnIn names callN_sub_kv appN_sub_kv_call requestId action next value'
      valueAfter result allowed $$ Hcalls Happ Hown Hleft with ⟨Hown, Hleft⟩
    imod Hclose $$ [Hs Hown Hdoubt] with -
    · inext
      iexists { settled with store := txn.apply settled.store }, valueAfter
      iframe Hs Hown Hdoubt
      ipureintro; exact storesAfter
    iintro !> -
    icases HΦ with ⟨HΦ, -⟩
    iapply HΦ $$ Hleft
  · imod Hmask
    imod App.settleOwn names Stores callN_sub_kv appN_sub_kv_call settles value stores
      $$ Hcalls Happ Hown Hdoubt with ⟨%value', Hown, %stores', Hdoubt⟩
    icases HΦ with ⟨-, -, HΦ⟩
    imod Hclose $$ [Hs Hown Hdoubt Hleft] with -
    · inext
      iexists { settled with inDoubt := settled.inDoubt ++ [txn] }, value'
      iframe Hs Hown
      isplitr
      · ipureintro; exact stores'
      iapply BigSepL.bigSepL_snoc.2
      iframe Hdoubt
      iapply (ownInDoubt_iff initial step procedure names Stores environment txn).mpr
      iexists requestId, action, next, result
      iframe Hleft
      ipureintro; exact commits
    iintro !> -
    iexact HΦ

/-- `App.wp_tryCommitOwnTxn`, where `kept` is what the handler has besides. -/
theorem App.commitsTo_ownTxn (Stores : KvStore → State → Prop) (requestId : ReqId)
    (action : Action)
    (next : CallResult Result → Procedure (CallAction Action) (CallResult Result))
    (t : w64) (txn : KvTxn) (result : Result)
    (commits : CommitsOwn step Stores txn action result) (kept : IProp GF) :
    ⊢ ownInDatabase initial step procedure names Stores environment -∗ callsInv State names -∗
      (App.withCalls initial step procedure environment).isApp names.app -∗ kvTxn t txn -∗
      (App.withCalls initial step procedure environment).remaining names.app requestId
        (.perform (.own action) next) -∗ kept -∗
      commitsTo t
        iprop((App.withCalls initial step procedure environment).remaining names.app requestId
          (next (.own result)) ∗ kept)
        iprop((App.withCalls initial step procedure environment).remaining names.app requestId
          (.perform (.own action) next) ∗ kept) := by
  iintro #Hdb #Hcalls #Happ Ht Hleft Hkept
  unfold commitsTo
  iintro %Φ HΦ
  iapply App.wp_tryCommitOwnTxn names Stores requestId action next t txn result commits Φ
    $$ Hdb Hcalls Happ Ht Hleft
  isplit
  · iintro Hleft
    icases HΦ with ⟨HΦ, -⟩
    iapply HΦ
    iframe
  isplit
  · iintro Hleft
    icases HΦ with ⟨-, HΦ, -⟩
    iapply HΦ
    iframe
  · icases HΦ with ⟨-, -, HΦ⟩
    iexact HΦ

end own

end

end Wandler
