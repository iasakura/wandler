/-
A transaction that fails and is tried again, in an application with jobs that keeps its own state in
the database (`Wandler/Service/JobsDatabase.lean`).

These are the rules of `Wandler/Kv/Retry.lean` and `Wandler/Proof/Retry.lean` for a model with jobs:
whoever does the transaction is a request or a job (`Actor`), and a `Commit` that fails takes no
action of the model. So a Go function that calls `Do` of package kv/retry is proved once, for whoever
calls it:

* `App.commitsTo_txnAs`, and the same as `App.wp_tryCommitTxnAs`, for one `Commit`;
* `wp_DoAs`, for `Do`.

If all tries fail, `App.refuseAs` takes the action with the result `refused`.
-/
module

public import Wandler.Proof.Retry
public import Wandler.Service.JobsDatabase

@[expose] public section

noncomputable section

namespace Wandler

open Perennial Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

section jobs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt kvExt] [HasExt dialExt]
variable [go_gctx : GoGlobalContext] [go.IntoValInj GoString] [go.IntoValInj w64]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable {State Action Job Result : Type} [Pos.Countable State] [Pos.Countable Result]
  [Pos.Countable Job]
variable {initial : State} {step : State → Action → Result → State → Prop}
  {procedure : Request → Procedure (CallAction Action) (CallResult Result)}
  {work : Job → Procedure (CallAction Action) (CallResult Result)}
variable (names : JobNames)

/-- A transaction as one action of the application itself. If `Commit` fails, the model has taken no
action: `actor`, a request or a job, has the same left as before. -/
theorem App.wp_tryCommitTxnAs (Stores : KvStore → State → Prop) (actor : Actor)
    (action : Action)
    (next : CallResult Result → Procedure (CallAction Action) (CallResult Result))
    (t : w64) (txn : KvTxn) (result : Result)
    (commits : CommitsOwn step Stores txn action result) (Φ : val → IProp GF) :
    ⊢ jobsInDatabase initial step procedure work names Stores -∗
      callsInv (WithJobs State Job (CallResult Result)) names.calls -∗
      (App.withJobs initial step procedure work).isApp names.calls.app -∗ kvTxn t txn -∗
      actorLeft initial step procedure work names actor (.perform (.own action) next) -∗
      ((actorLeft initial step procedure work names actor (next (.own result)) -∗
          Φ #kvCommitted) ∧
       (actorLeft initial step procedure work names actor (.perform (.own action) next) -∗
          Φ #kvFailed) ∧
       Φ #kvUnknown) -∗
      WP (ExternalOp kvExt.name "Commit" (Val #t)) {{ Φ }} := by
  iintro #Hdb #Hcalls #Happ Ht Hleft HΦ
  iapply wp_kvCommit t txn $$ Ht
  rw [Std.LawfulSet.diff_empty]
  inext
  unfold jobsInDatabase jobsInv
  imod inv_acc (E := ⊤) (N := jobsN) (fun _ _ => CoPset.mem_full) $$ Hdb with ⟨>Hbody, Hclose⟩
  unfold jobsBody keptInDatabase
  icases Hbody with ⟨%value, %jobs, %known, Hown, HM, %same, %db, Hs, %stores, Hdoubt⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  iexists db
  iframe Hs
  iintro %db' %answer ⟨-, Hs, %effect⟩
  rcases effect with ⟨rfl, rfl⟩ | ⟨settled, settles, effect⟩
  · imod Hmask
    imod Hclose $$ [Hs Hown HM Hdoubt] with -
    · inext
      iexists value, jobs, known
      iframe Hown HM
      isplitr
      · ipureintro; exact same
      iexists db'
      iframe Hs Hdoubt
      ipureintro; exact stores
    iintro !> -
    icases HΦ with ⟨-, HΦ, -⟩
    iapply HΦ $$ Hleft
  rcases effect with ⟨rfl, current, rfl⟩ | ⟨rfl, -, rfl⟩
  · imod Hmask
    imod App.settleAs names Stores callN_sub_jobs appN_sub_jobs_call settles value stores jobs
      known same $$ Hcalls Happ Hown HM Hdoubt
      with ⟨%valueSettled, %jobsSettled, %knownSettled, %settledOk, Hown, HM, Hdoubt⟩
    obtain ⟨valueAfter, allowed, storesAfter⟩ :=
      commits settled.store valueSettled settledOk.1 current
    imod App.actOwn names callN_sub_jobs appN_sub_jobs_call actor action next valueSettled
      valueAfter result allowed jobsSettled knownSettled settledOk.2
      $$ Hcalls Happ Hown HM Hleft with ⟨%jobsAfter, %knownAfter, %sameAfter, Hown, HM, Hleft⟩
    imod Hclose $$ [Hs Hown HM Hdoubt] with -
    · inext
      iexists valueAfter, jobsAfter, knownAfter
      iframe Hown HM
      isplitr
      · ipureintro; exact sameAfter
      iexists { settled with store := txn.apply settled.store }
      iframe Hs Hdoubt
      ipureintro; exact storesAfter
    iintro !> -
    icases HΦ with ⟨HΦ, -⟩
    iapply HΦ $$ Hleft
  · imod Hmask
    imod App.settleAs names Stores callN_sub_jobs appN_sub_jobs_call settles value stores jobs
      known same $$ Hcalls Happ Hown HM Hdoubt
      with ⟨%valueSettled, %jobsSettled, %knownSettled, %settledOk, Hown, HM, Hdoubt⟩
    icases HΦ with ⟨-, -, HΦ⟩
    imod Hclose $$ [Hs Hown HM Hdoubt Hleft] with -
    · inext
      iexists valueSettled, jobsSettled, knownSettled
      iframe Hown HM
      isplitr
      · ipureintro; exact settledOk.2
      iexists { settled with inDoubt := settled.inDoubt ++ [txn] }
      iframe Hs
      isplitr
      · ipureintro; exact settledOk.1
      iapply BigSepL.bigSepL_snoc.2
      iframe Hdoubt
      iapply (actorInDoubt_iff initial step procedure work names Stores txn).mpr
      iexists actor, action, next, result
      iframe Hleft
      ipureintro; exact commits
    iintro !> -
    iexact HΦ

/-- `App.wp_tryCommitTxnAs`, where `kept` is what the actor has besides. -/
theorem App.commitsTo_txnAs (Stores : KvStore → State → Prop) (actor : Actor) (action : Action)
    (next : CallResult Result → Procedure (CallAction Action) (CallResult Result))
    (t : w64) (txn : KvTxn) (result : Result)
    (commits : CommitsOwn step Stores txn action result) (kept : IProp GF) :
    ⊢ jobsInDatabase initial step procedure work names Stores -∗
      callsInv (WithJobs State Job (CallResult Result)) names.calls -∗
      (App.withJobs initial step procedure work).isApp names.calls.app -∗ kvTxn t txn -∗
      actorLeft initial step procedure work names actor (.perform (.own action) next) -∗ kept -∗
      commitsTo t
        iprop(actorLeft initial step procedure work names actor (next (.own result)) ∗ kept)
        iprop(actorLeft initial step procedure work names actor (.perform (.own action) next) ∗
          kept) := by
  iintro #Hdb #Hcalls #Happ Ht Hleft Hkept
  unfold commitsTo
  iintro %Φ HΦ
  iapply App.wp_tryCommitTxnAs names Stores actor action next t txn result commits Φ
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

end jobs

end Wandler

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt kvExt] [HasExt dialExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.kv.retry.Assumptions]

namespace github_com.iasakura.wandler.kv.retry

/-- `Do`, for `actor`, a request or a job, that has the action `action` of the application itself
left. Each run of `f` begins with `before` and a new transaction. If it returns true, the transaction
is the action, with some result, and it has found out `after result`; if it returns false, it gives
`before` back.

`Do` takes the action at the step at which a transaction commits. If it returns `Failed` or
`Refused`, the model has taken no action, and the actor has the action left. -/
theorem wp_DoAs {State Action Job Result : Type} [Pos.Countable State] [Pos.Countable Result]
    [Pos.Countable Job] {initial : State} {step : State → Action → Result → State → Prop}
    {procedure : Wandler.Request → Procedure (CallAction Action) (CallResult Result)}
    {work : Job → Procedure (CallAction Action) (CallResult Result)}
    (names : JobNames) (Stores : KvStore → State → Prop) (actor : Actor) (action : Action)
    (next : CallResult Result → Procedure (CallAction Action) (CallResult Result))
    (tries : w64) (f : GoFunc) (before : IProp GF) (after : Result → IProp GF)
    (again : ∀ result : Result, after result ⊢ before) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.kv.retry ∗
        jobsInDatabase initial step procedure work names Stores ∗
        callsInv (WithJobs State Job (CallResult Result)) names.calls ∗
        (App.withJobs initial step procedure work).isApp names.calls.app ∗
        actorLeft initial step procedure work names actor (.perform (.own action) next) ∗ before ∗
        □ (∀ t : w64, {{ before ∗ kvTxn t {} }} (App (Val #f) (Val #t))
          {{ (ok : Bool) (txn : KvTxn), RET #ok; kvTxn t txn ∗
            if ok then ∃ result : Result, ⌜CommitsOwn step Stores txn action result⌝ ∗ after result
            else before }}) }}
      (App (App (Val (@! Do)) (Val #tries)) (Val #f))
    {{ (outcome : w64), RET #outcome;
        (⌜outcome = kvCommitted⌝ ∗
          ∃ result : Result,
            actorLeft initial step procedure work names actor (next (.own result)) ∗
              after result) ∨
        (⌜outcome = kvFailed ∨ outcome = retryRefused⌝ ∗
          actorLeft initial step procedure work names actor (.perform (.own action) next) ∗
            before) ∨
        ⌜outcome = kvUnknown⌝ }} := by
  iintro %Φ ⟨#Hpkg, #Hdb, #Hcalls, #Happ, Hleft, Hbefore, #Hf⟩ HΦ
  wp_apply wp_Do_commitsTo tries f
    iprop(actorLeft initial step procedure work names actor (.perform (.own action) next) ∗ before)
    iprop(∃ result : Result,
      actorLeft initial step procedure work names actor (next (.own result)) ∗ after result)
    iprop(actorLeft initial step procedure work names actor (.perform (.own action) next) ∗ before)
    $$ [$Hpkg $Hleft $Hbefore] as %outcome Hout
  · iintro !> %t %Ψ !> ⟨⟨Hleft, Hbefore⟩, Ht⟩ HΨ
    wp_apply Hf $$ [$Hbefore $Ht] as %ok %txn ⟨Ht, Hok⟩
    iapply HΨ
    cases ok with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      iframe
    | true =>
      simp only [↓reduceIte]
      icases Hok with ⟨%result, %commits, Hafter⟩
      ihave Hcommit := App.commitsTo_txnAs names Stores actor action next t txn result commits
        (after result) $$ Hdb Hcalls Happ Ht Hleft Hafter
      iapply commitsTo_mono ?_ ?_ $$ Hcommit
      · iintro ⟨Hleft, Hafter⟩
        iexists result
        iframe
      · iintro ⟨Hleft, Hafter⟩
        iframe Hleft
        iapply again result $$ Hafter
  iapply HΦ
  icases Hout with (⟨%Hc, Hcommitted⟩ | ⟨%Hf, Hbetween⟩ | %Hu | ⟨%Hr, Hbetween⟩)
  · ileft
    iframe Hcommitted
    ipureintro; exact Hc
  · iright; ileft
    iframe Hbetween
    ipureintro; exact .inl Hf
  · iright; iright
    ipureintro; exact Hu
  · iright; ileft
    iframe Hbetween
    ipureintro; exact .inr Hr

end github_com.iasakura.wandler.kv.retry

end proof

end Perennial
