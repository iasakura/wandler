/-
The functions of package kv, for the proofs of applications with jobs that keep their own state in
the database (`Wandler/Service/JobsDatabase.lean`).

`GetAs` is `App.wp_getTxnAs` and `CommitAs` is `App.wp_commitTxnAs`, as specifications of the Go
functions `Get` and `Commit`. They are `GetOwn` and `CommitOwn` of `Wandler/Service/Kv.lean` for a
model with jobs: the transaction is one action of the application itself, of a request or of a job
(`Actor`). So a Go function that runs a transaction is proved once, for whoever calls it. `Begin`,
`Put`, `Delete` and `Abort` are as in `Wandler/Proof/Kv.lean`.
-/
module

public import Wandler.Proof.Kv
public import Wandler.Service.JobsDatabase

@[expose] public section

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt kvExt] [HasExt dialExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.kv.Assumptions]
variable {State Action Job Result : Type} [Pos.Countable State] [Pos.Countable Result]
  [Pos.Countable Job]
variable {initial : State} {step : State → Action → Result → State → Prop}
  {procedure : Wandler.Request → Procedure (CallAction Action) (CallResult Result)}
  {work : Job → Procedure (CallAction Action) (CallResult Result)}

namespace github_com.iasakura.wandler.kv

/-- `Get`, in a transaction of a request or of a job. It returns the value `seen.join` of the key,
if it has one, and the transaction notes `seen`. What follows from it is said when the transaction
commits. -/
theorem wp_GetAs (names : JobNames) (Stores : KvStore → State → Prop) (t : w64)
    (table key : GoString) (txn : KvTxn) :
    {{ jobsInDatabase (GF := GF) initial step procedure work names Stores ∗
        callsInv (WithJobs State Job (CallResult Result)) names.calls ∗
        (App.withJobs initial step procedure work).isApp names.calls.app ∗ kvTxn t txn }}
      (App (App (App (Val (@! Get)) (Val #t)) (Val #table)) (Val #key))
    {{ (seen : Option (Option GoString)),
        RET (PairV #(seen.join.getD (go!"")) #seen.join.isSome);
        kvTxn t (txn.read (table, key) seen) }} := by
  wp_start as ⟨#Hdb, #Hcalls, #Happ, Ht⟩
  iapply App.wp_getTxnAs names Stores t table key txn Φ $$ Hdb Hcalls Happ Ht
  iintro %seen Ht
  iapply HΦ $$ Ht

/-- `GetForUpdate` has the specification of `Get`. That others wait for the key is not said here. -/
theorem wp_GetForUpdateAs (names : JobNames) (Stores : KvStore → State → Prop) (t : w64)
    (table key : GoString) (txn : KvTxn) :
    {{ jobsInDatabase (GF := GF) initial step procedure work names Stores ∗
        callsInv (WithJobs State Job (CallResult Result)) names.calls ∗
        (App.withJobs initial step procedure work).isApp names.calls.app ∗ kvTxn t txn }}
      (App (App (App (Val (@! GetForUpdate)) (Val #t)) (Val #table)) (Val #key))
    {{ (seen : Option (Option GoString)),
        RET (PairV #(seen.join.getD (go!"")) #seen.join.isSome);
        kvTxn t (txn.read (table, key) seen) }} := by
  wp_start as ⟨#Hdb, #Hcalls, #Happ, Ht⟩
  iapply App.wp_getTxnAs names Stores t table key txn Φ $$ Hdb Hcalls Happ Ht
  iintro %seen Ht
  iapply HΦ $$ Ht

/-- `List`, in a transaction of a request or of a job, as `wp_GetAs`. It returns the rows `seen`, or
none if it failed. -/
theorem wp_ListAs (names : JobNames) (Stores : KvStore → State → Prop) (t : w64)
    (table after : GoString) (limit : w64) (txn : KvTxn) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.kv ∗
        jobsInDatabase (GF := GF) initial step procedure work names Stores ∗
        callsInv (WithJobs State Job (CallResult Result)) names.calls ∗
        (App.withJobs initial step procedure work).isApp names.calls.app ∗ kvTxn t txn }}
      (App (App (App (App (Val (@! List')) (Val #t)) (Val #table)) (Val #after)) (Val #limit))
    {{ (seen : Option (List KvRow)) (rows : GoSlice),
        RET #rows; ⌜(seen.getD []).length ≤ limit.toNat⌝ ∗
          rows ↦* (seen.getD []).map KvRow.toGo ∗
          kvTxn t (txn.list ⟨table, after, limit.toNat⟩ seen) }} := by
  iintro %Φ ⟨#Hpkg, #Hdb, #Hcalls, #Happ, Ht⟩ HΦ
  iapply wp_List_of t table after limit txn Φ $$ Hpkg [] Ht
  · iintro %Ψ Ht HΨ
    iapply App.wp_listTxnAs names Stores t table after limit txn Ψ $$ Hdb Hcalls Happ Ht HΨ
  · inext
    iintro %seen %rows %fits Hrows Ht
    iapply HΦ
    iframe
    ipureintro; exact fits

/-- `Commit` takes the action `action` of the application itself, for `actor`, a request or a job. If
the transaction commits, the action has the result `result`; if it fails, `refused`. If the outcome
is unknown, the transaction is in doubt, and the proof has nothing left of the actor. -/
theorem wp_CommitAs (names : JobNames) (Stores : KvStore → State → Prop) (actor : Actor)
    (action : Action)
    (next : CallResult Result → Procedure (CallAction Action) (CallResult Result))
    (t : w64) (txn : KvTxn) (result refused : Result)
    (commits : CommitsOwn step Stores txn action result)
    (refuses : ∀ value : State, step value action refused value) :
    {{ jobsInDatabase (GF := GF) initial step procedure work names Stores ∗
        callsInv (WithJobs State Job (CallResult Result)) names.calls ∗
        (App.withJobs initial step procedure work).isApp names.calls.app ∗ kvTxn t txn ∗
        actorLeft initial step procedure work names actor (.perform (.own action) next) }}
      (App (Val (@! Commit)) (Val #t))
    {{ (outcome : w64), RET #outcome;
        (⌜outcome = kvCommitted⌝ ∗
          actorLeft initial step procedure work names actor (next (.own result))) ∨
        (⌜outcome = kvFailed⌝ ∗
          actorLeft initial step procedure work names actor (next (.own refused))) ∨
        ⌜outcome = kvUnknown⌝ }} := by
  wp_start as ⟨#Hdb, #Hcalls, #Happ, Ht, Hleft⟩
  iapply App.wp_commitTxnAs names Stores actor action next t txn result refused commits refuses Φ
    $$ Hdb Hcalls Happ Ht Hleft
  isplit
  · iintro Hleft
    iapply HΦ $$ %kvCommitted
    ileft
    iframe Hleft
    ipureintro; rfl
  isplit
  · iintro Hleft
    iapply HΦ $$ %kvFailed
    iright; ileft
    iframe Hleft
    ipureintro; rfl
  · iapply HΦ $$ %kvUnknown
    iright; iright
    ipureintro; rfl

end github_com.iasakura.wandler.kv

end proof

end Perennial
