/-
The functions of package kv, for the proofs of applications that keep their state in the database
(`Wandler/Kv/App.lean`).

`Get` and `GetForUpdate` are `App.wp_getTxn`, and `Commit` is `App.wp_commitTxn`: the transaction
is one action of the model. A proof that needs the database in another way uses the specifications
of `Wandler/Kv/Specs.lean`.
-/
module

public import Perennial.Proof.ProofPrelude
public import Wandler.Kv.App
public import Wandler.GeneratedProof.github_com.iasakura.wandler.kv

@[expose] public section

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt kvExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.kv.Assumptions]

namespace github_com.iasakura.wandler.kv

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.github_com.iasakura.wandler.kv :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.github_com.iasakura.wandler.kv :=
  build_get_is_pkg_init_wf

omit [HasExt tcpExt] [HasExt kvExt] package_sem in
theorem wp_initialize' (get_is_pkg_init : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.github_com.iasakura.wandler.kv get_is_pkg_init) :
    {{ ownInitializing get_is_pkg_init }}
      (App (Val initialize') (Val #()))
    {{ RET #(); ownInitializing get_is_pkg_init ∗
        isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.kv }} := by
  wp_start as Hown
  iapply wp_package_init (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  iframe Hown
  is_pkg_init_finish

omit [HasExt tcpExt] in
theorem wp_Begin :
    {{ (True : IProp GF) }} (App (Val (@! Begin)) (Val #()))
    {{ (t : w64), RET #t; kvTxn t {} }} := by
  wp_start
  iapply wp_kvBegin
  iintro %t Ht
  iapply HΦ $$ Ht

/-- `Get`, in a transaction of the model `A`, whose state is in the database. It returns the
value `seen.join` of the key, if it has one, and the transaction notes `seen`. What follows from
it is said when the transaction commits. -/
theorem wp_Get (A : Wandler.App) [Pos.Countable A.State] [Pos.Countable A.Result]
    (names : AppNames) (Stores : KvStore → A.State → Prop) (t : w64) (table key : GoString)
    (txn : KvTxn) :
    {{ A.inDatabase (GF := GF) names Stores ∗ A.isApp names ∗ kvTxn t txn }}
      (App (App (App (Val (@! Get)) (Val #t)) (Val #table)) (Val #key))
    {{ (seen : Option (Option GoString)),
        RET (PairV #(seen.join.getD (go!"")) #seen.join.isSome);
        kvTxn t (txn.read (table, key) seen) }} := by
  wp_start as ⟨#Hdb, #Happ, Ht⟩
  iapply A.wp_getTxn names Stores t table key txn Φ $$ Hdb Happ Ht
  iintro %seen Ht
  iapply HΦ $$ Ht

/-- `GetForUpdate` has the specification of `Get`. That others wait for the key is not said here. -/
theorem wp_GetForUpdate (A : Wandler.App) [Pos.Countable A.State] [Pos.Countable A.Result]
    (names : AppNames) (Stores : KvStore → A.State → Prop) (t : w64) (table key : GoString)
    (txn : KvTxn) :
    {{ A.inDatabase (GF := GF) names Stores ∗ A.isApp names ∗ kvTxn t txn }}
      (App (App (App (Val (@! GetForUpdate)) (Val #t)) (Val #table)) (Val #key))
    {{ (seen : Option (Option GoString)),
        RET (PairV #(seen.join.getD (go!"")) #seen.join.isSome);
        kvTxn t (txn.read (table, key) seen) }} := by
  wp_start as ⟨#Hdb, #Happ, Ht⟩
  iapply A.wp_getTxn names Stores t table key txn Φ $$ Hdb Happ Ht
  iintro %seen Ht
  iapply HΦ $$ Ht

omit [HasExt tcpExt] in
theorem wp_Put (t : w64) (table key value : GoString) (txn : KvTxn) :
    {{ (kvTxn t txn : IProp GF) }}
      (App (App (App (App (Val (@! Put)) (Val #t)) (Val #table)) (Val #key)) (Val #value))
    {{ RET #(); kvTxn t (txn.write (table, key) (some value)) }} := by
  wp_start as Ht
  iapply wp_kvWrite "Put" _ t table key (some value) txn Φ ⟨rfl, rfl⟩ $$ Ht
  iintro Ht
  iapply HΦ $$ Ht

omit [HasExt tcpExt] in
theorem wp_Delete (t : w64) (table key : GoString) (txn : KvTxn) :
    {{ (kvTxn t txn : IProp GF) }}
      (App (App (App (Val (@! Delete)) (Val #t)) (Val #table)) (Val #key))
    {{ RET #(); kvTxn t (txn.write (table, key) none) }} := by
  wp_start as Ht
  iapply wp_kvWrite "Delete" _ t table key none txn Φ ⟨rfl, rfl⟩ $$ Ht
  iintro Ht
  iapply HΦ $$ Ht

omit [HasExt tcpExt] in
theorem wp_Abort (t : w64) (txn : KvTxn) :
    {{ (kvTxn t txn : IProp GF) }} (App (Val (@! Abort)) (Val #t)) {{ RET #(); True }} := by
  wp_start as Ht
  iapply wp_kvAbort t txn Φ $$ Ht
  iapply HΦ
  itrivial

/-- `Commit` takes the action `action` of the model `A`, whose state is in the database. If the
transaction commits, the action has the result `result`; if it fails, `refused`. If the outcome
is unknown, the transaction is in doubt, and the proof has nothing left of the request. -/
theorem wp_Commit (A : Wandler.App) [Pos.Countable A.State] [Pos.Countable A.Result]
    (names : AppNames) (Stores : KvStore → A.State → Prop) (requestId : ReqId)
    (action : A.Action) (next : A.Result → Procedure A.Action A.Result)
    (t : w64) (txn : KvTxn) (result refused : A.Result)
    (commits : A.Commits Stores txn action result)
    (refuses : ∀ state : A.State, A.step state action refused state) :
    {{ A.inDatabase (GF := GF) names Stores ∗ A.isApp names ∗ kvTxn t txn ∗
        A.remaining names requestId (.perform action next) }}
      (App (Val (@! Commit)) (Val #t))
    {{ (outcome : w64), RET #outcome;
        (⌜outcome = kvCommitted⌝ ∗ A.remaining names requestId (next result)) ∨
        (⌜outcome = kvFailed⌝ ∗ A.remaining names requestId (next refused)) ∨
        ⌜outcome = kvUnknown⌝ }} := by
  wp_start as ⟨#Hdb, #Happ, Ht, Hleft⟩
  iapply A.wp_commitTxn names Stores requestId action next t txn result refused commits refuses Φ
    $$ Hdb Happ Ht Hleft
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
