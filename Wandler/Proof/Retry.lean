/-
`Do` of package kv/retry does a transaction again if it fails.

`wp_Do` is for an application whose whole state is in the database (`App.inDatabase`), and `wp_DoOwn`
for one that also calls other servers (`ownInDatabase`). They read in the same way. The request has the
action `action` left. The function `f` gets a transaction that has read and written nothing, and
`before`, what it needs besides. It returns true with a transaction that, if the database commits it, is
the action with some result (`App.Commits`), and with `after result`, what it has found out. Then `Do`
returns

* `Committed`, and the model has taken the action with such a result, or
* `Failed` or `Refused`, and the model has taken no action, or
* `Unknown`, and the proof has nothing left of the request, as after `Commit`.

`after result` must give `before` again, for the next run of `f`.
-/
module

public import Wandler.Proof.Kv
public import Wandler.Kv.Retry
public import Wandler.GeneratedProof.github_com.iasakura.wandler.kv.retry

@[expose] public section

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

/-- What `Do` returns if its function returned false. -/
def retryRefused : w64 := W64 3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt kvExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]

omit [HasExt tcpExt] [HasExt kvExt] in
/-- `Commit`, where the rules of `Wandler/Kv/Retry.lean` say what it does. -/
theorem github_com.iasakura.wandler.kv.wp_TryCommit
    [package_sem : github_com.iasakura.wandler.kv.Assumptions] (t : w64)
    (committed failed : IProp GF) :
    {{ commitsTo t committed failed }}
      (App (Val (@! github_com.iasakura.wandler.kv.Commit)) (Val #t))
    {{ (outcome : w64), RET #outcome;
        (⌜outcome = kvCommitted⌝ ∗ committed) ∨ (⌜outcome = kvFailed⌝ ∗ failed) ∨
        ⌜outcome = kvUnknown⌝ }} := by
  wp_start as Hcommit
  unfold commitsTo
  iapply Hcommit
  isplit
  · iintro Hcommitted
    iapply HΦ $$ %kvCommitted
    ileft
    iframe Hcommitted
    ipureintro; rfl
  isplit
  · iintro Hfailed
    iapply HΦ $$ %kvFailed
    iright; ileft
    iframe Hfailed
    ipureintro; rfl
  · iapply HΦ $$ %kvUnknown
    iright; iright
    ipureintro; rfl

variable [package_sem : github_com.iasakura.wandler.kv.retry.Assumptions]

namespace github_com.iasakura.wandler.kv.retry

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.github_com.iasakura.wandler.kv.retry :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.github_com.iasakura.wandler.kv.retry :=
  build_get_is_pkg_init_wf

omit [HasExt tcpExt] [HasExt kvExt] package_sem in
theorem wp_initialize' (get_is_pkg_init : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.github_com.iasakura.wandler.kv.retry get_is_pkg_init) :
    {{ ownInitializing get_is_pkg_init }}
      (App (Val initialize') (Val #()))
    {{ RET #(); ownInitializing get_is_pkg_init ∗
        isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.kv.retry }} := by
  wp_start as Hown
  iapply wp_package_init (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  wp_apply kv.wp_initialize' _ Hinit.2.1 $$ Hown as ⟨Hown, #Hkv⟩
  iframe Hown
  is_pkg_init_finish

omit [HasExt tcpExt] in
/-- `Do`, for any way to say what `Commit` does: `f` begins with `between`, and returns true if
`Commit` then gives `committed`, or `between` again. -/
theorem wp_Do_commitsTo (tries : w64) (f : GoFunc) (between committed refused : IProp GF) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.kv.retry ∗ between ∗
        □ (∀ t : w64, {{ between ∗ kvTxn t {} }} (App (Val #f) (Val #t))
          {{ (ok : Bool), RET #ok;
            if ok then commitsTo t committed between else (∃ txn : KvTxn, kvTxn t txn) ∗ refused }}) }}
      (App (App (Val (@! Do)) (Val #tries)) (Val #f))
    {{ (outcome : w64), RET #outcome;
        (⌜outcome = kvCommitted⌝ ∗ committed) ∨ (⌜outcome = kvFailed⌝ ∗ between) ∨
        ⌜outcome = kvUnknown⌝ ∨ (⌜outcome = retryRefused⌝ ∗ refused) }} := by
  wp_start as ⟨Hbetween, #Hf⟩
  wp_auto
  ihave HI : (∃ i : w64, "i" ∷ i_ptr ↦ i ∗ "Hbetween" ∷ between : IProp GF) $$ [i Hbetween]
  · iexists _
    iframe
  wp_for HI
  wp_apply kv.wp_Begin as %t Ht
  wp_apply Hf $$ [$Hbetween $Ht] as %ok Hok
  cases ok with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    icases Hok with ⟨⟨%txn, Ht⟩, Hrefused⟩
    wp_auto
    wp_apply kv.wp_Abort $$ [$Ht]
    rw [show Refused = #(W64 3) from rfl]
    wp_auto
    wp_for_post
    iapply HΦ $$ %(W64 3)
    iright; iright; iright
    iframe Hrefused
    ipureintro; rfl
  | true =>
    simp only [↓reduceIte]
    wp_auto
    wp_apply kv.wp_TryCommit $$ [$Hok] as %outcome Hout
    have isFailed : decide (kvCommitted = W64 0) = false ∧ decide (kvFailed = W64 0) = true ∧
        decide (kvUnknown = W64 0) = false := by decide
    icases Hout with (⟨%Hc, Hcommitted⟩ | ⟨%Hf, Hbetween⟩ | %Hu)
    · subst Hc
      rw [isFailed.1]
      wp_auto
      wp_for_post
      iapply HΦ $$ %kvCommitted
      ileft
      iframe Hcommitted
      ipureintro; rfl
    · subst Hf
      rw [isFailed.2.1]
      wp_auto
      by_cases isLast : uint.Z tries ≤ uint.Z i
      · rw [decide_eq_true isLast]
        wp_auto
        wp_for_post
        iapply HΦ $$ %kvFailed
        iright; ileft
        iframe Hbetween
        ipureintro; rfl
      · rw [decide_eq_false isLast]
        wp_auto
        wp_for_post
        iframe
        iexists _
        iframe
    · subst Hu
      rw [isFailed.2.2]
      wp_auto
      wp_for_post
      iapply HΦ $$ %kvUnknown
      iright; iright; ileft
      ipureintro; rfl

/-- `Do`, for a request that has the action `action` of the model `A` left. Each run of `f` begins
with `before` and a new transaction. If it returns true, the transaction is the action, with some
result, and it has found out `after result`; if it returns false, it gives `before` back.

`Do` takes the action at the step at which a transaction commits. If it returns `Failed` or
`Refused`, the model has taken no action, and the request has the action left. -/
theorem wp_Do (A : Wandler.App) [Pos.Countable A.State] [Pos.Countable A.Result]
    (names : AppNames) (Stores : KvStore → A.State → Prop) (requestId : ReqId)
    (action : A.Action) (next : A.Result → Procedure A.Action A.Result) (tries : w64) (f : GoFunc)
    (before : IProp GF) (after : A.Result → IProp GF)
    (again : ∀ result : A.Result, after result ⊢ before) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.kv.retry ∗
        A.inDatabase names Stores ∗ A.isApp names ∗
        A.remaining names requestId (.perform action next) ∗ before ∗
        □ (∀ t : w64, {{ before ∗ kvTxn t {} }} (App (Val #f) (Val #t))
          {{ (ok : Bool) (txn : KvTxn), RET #ok; kvTxn t txn ∗
            if ok then ∃ result : A.Result, ⌜A.Commits Stores txn action result⌝ ∗ after result
            else before }}) }}
      (App (App (Val (@! Do)) (Val #tries)) (Val #f))
    {{ (outcome : w64), RET #outcome;
        (⌜outcome = kvCommitted⌝ ∗
          ∃ result : A.Result, A.remaining names requestId (next result) ∗ after result) ∨
        (⌜outcome = kvFailed ∨ outcome = retryRefused⌝ ∗
          A.remaining names requestId (.perform action next) ∗ before) ∨
        ⌜outcome = kvUnknown⌝ }} := by
  iintro %Φ ⟨#Hpkg, #Hdb, #Happ, Hleft, Hbefore, #Hf⟩ HΦ
  wp_apply wp_Do_commitsTo tries f
    iprop(A.remaining names requestId (.perform action next) ∗ before)
    iprop(∃ result : A.Result, A.remaining names requestId (next result) ∗ after result)
    iprop(A.remaining names requestId (.perform action next) ∗ before)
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
      ihave Hcommit := A.commitsTo_txn names Stores requestId action next t txn result commits
        (after result) $$ Hdb Happ Ht Hleft Hafter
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

/-- `wp_Do`, for an application that also calls other servers: `action` is an action of the
application itself. -/
theorem wp_DoOwn [HasExt dialExt] {State Action Result : Type} [Pos.Countable State]
    [Pos.Countable Result] {initial : State} {step : State → Action → Result → State → Prop}
    {procedure : Wandler.Request → Procedure (CallAction Action) (CallResult Result)}
    {environment : WithCalls State → WithCalls State → Prop}
    (names : CallNames) (Stores : KvStore → State → Prop) (requestId : ReqId) (action : Action)
    (next : CallResult Result → Procedure (CallAction Action) (CallResult Result))
    (tries : w64) (f : GoFunc) (before : IProp GF) (after : Result → IProp GF)
    (again : ∀ result : Result, after result ⊢ before) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.kv.retry ∗
        ownInDatabase initial step procedure names Stores environment ∗ callsInv State names ∗
        (App.withCalls initial step procedure environment).isApp names.app ∗
        (App.withCalls initial step procedure environment).remaining names.app requestId
          (.perform (.own action) next) ∗ before ∗
        □ (∀ t : w64, {{ before ∗ kvTxn t {} }} (App (Val #f) (Val #t))
          {{ (ok : Bool) (txn : KvTxn), RET #ok; kvTxn t txn ∗
            if ok then ∃ result : Result, ⌜CommitsOwn step Stores txn action result⌝ ∗ after result
            else before }}) }}
      (App (App (Val (@! Do)) (Val #tries)) (Val #f))
    {{ (outcome : w64), RET #outcome;
        (⌜outcome = kvCommitted⌝ ∗
          ∃ result : Result,
            (App.withCalls initial step procedure environment).remaining names.app requestId
              (next (.own result)) ∗ after result) ∨
        (⌜outcome = kvFailed ∨ outcome = retryRefused⌝ ∗
          (App.withCalls initial step procedure environment).remaining names.app requestId
            (.perform (.own action) next) ∗ before) ∨
        ⌜outcome = kvUnknown⌝ }} := by
  iintro %Φ ⟨#Hpkg, #Hdb, #Hcalls, #Happ, Hleft, Hbefore, #Hf⟩ HΦ
  wp_apply wp_Do_commitsTo tries f
    iprop((App.withCalls initial step procedure environment).remaining names.app requestId
      (.perform (.own action) next) ∗ before)
    iprop(∃ result : Result,
      (App.withCalls initial step procedure environment).remaining names.app requestId
        (next (.own result)) ∗ after result)
    iprop((App.withCalls initial step procedure environment).remaining names.app requestId
      (.perform (.own action) next) ∗ before)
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
      ihave Hcommit := App.commitsTo_ownTxn names Stores requestId action next t txn result commits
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
