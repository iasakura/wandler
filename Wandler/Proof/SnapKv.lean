/-
The functions of package snapkv, for the proofs of applications whose model is `Snapshot.app`
(`Wandler/SnapKv/App.lean`).

A try of a transaction is `Begin`, some `Get`s, `Put`s and `Delete`s, and `Commit`. In the model
it is `Snapshot.attempt`: the action `begin`, and after it one `commit` of what the transaction
decides from its snapshot.

* `wp_Begin` takes the action `begin`. What is left for the request is `Snapshot.attemptAfter` of
  its result.
* `wp_Get` returns what the key has in the snapshot, unless the transaction has lost its snapshot
  (`SnapTxn.Read`). The code cannot tell which before `Commit`.
* `wp_Commit` takes the action `commit`, for a transaction that, if it still has its snapshot,
  writes what the model's transaction decides to write. If it returns `snapCommitted`, the
  transaction had its snapshot, so what its `Get`s returned was right.
-/
module

public import Perennial.Proof.ProofPrelude
public import Wandler.SnapKv.App
public import Wandler.GeneratedProof.github_com.iasakura.wandler.snapkv

@[expose] public section

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt snapExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.snapkv.Assumptions]

namespace github_com.iasakura.wandler.snapkv

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.github_com.iasakura.wandler.snapkv :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.github_com.iasakura.wandler.snapkv :=
  build_get_is_pkg_init_wf

omit [HasExt tcpExt] [HasExt snapExt] package_sem in
theorem wp_initialize' (get_is_pkg_init : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.github_com.iasakura.wandler.snapkv get_is_pkg_init) :
    {{ ownInitializing get_is_pkg_init }}
      (App (Val initialize') (Val #()))
    {{ RET #(); ownInitializing get_is_pkg_init ∗
        isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.snapkv }} := by
  wp_start as Hown
  iapply wp_package_init (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  iframe Hown
  is_pkg_init_finish

omit [HasExt tcpExt] in
/-- `Get` returns the value `seen` of the key in the snapshot, if it has one. Or the transaction
has lost its snapshot, and what `Get` returns says nothing. -/
theorem wp_Get (t : w64) (table key : GoString) (txn : SnapTxn) :
    {{ (snapTxn t txn : IProp GF) }}
      (App (App (App (Val (@! Get)) (Val #t)) (Val #table)) (Val #key))
    {{ (seen : Option GoString) (after : SnapTxn),
        RET (PairV #(seen.getD (go!"")) #seen.isSome);
        snapTxn t after ∗
        ⌜txn.Read after fun view : SnapStore => view.valueOf (table, key) = seen⌝ }} := by
  wp_start as Ht
  iapply wp_snapGet t table key txn Φ $$ Ht
  isplit
  · iintro Ht
    rw [show (PairV #(go!"") #false : val) =
      PairV #((none : Option GoString).getD (go!"")) #(none : Option GoString).isSome from rfl]
    iapply HΦ $$ %(none : Option GoString) %txn.fail
    iframe Ht
    ipureintro
    exact ⟨rfl, .inl rfl⟩
  · iintro %start %view %taken Ht
    iapply HΦ $$ %(view.valueOf (table, key)) %txn
    iframe Ht
    ipureintro
    refine ⟨rfl, .inr ⟨rfl, fun start' view' taken' => ?_⟩⟩
    cases taken.symm.trans taken'
    rfl

omit [HasExt tcpExt] in
theorem wp_Put (t : w64) (table key value : GoString) (txn : SnapTxn) :
    {{ (snapTxn t txn : IProp GF) }}
      (App (App (App (App (Val (@! Put)) (Val #t)) (Val #table)) (Val #key)) (Val #value))
    {{ RET #(); snapTxn t (txn.write (table, key) (some value)) }} := by
  wp_start as Ht
  iapply wp_snapWrite "Put" _ t table key (some value) txn Φ ⟨rfl, rfl⟩ $$ Ht
  iintro Ht
  iapply HΦ $$ Ht

omit [HasExt tcpExt] in
theorem wp_Delete (t : w64) (table key : GoString) (txn : SnapTxn) :
    {{ (snapTxn t txn : IProp GF) }}
      (App (App (App (Val (@! Delete)) (Val #t)) (Val #table)) (Val #key))
    {{ RET #(); snapTxn t (txn.write (table, key) none) }} := by
  wp_start as Ht
  iapply wp_snapWrite "Delete" _ t table key none txn Φ ⟨rfl, rfl⟩ $$ Ht
  iintro Ht
  iapply HΦ $$ Ht

omit [HasExt tcpExt] in
theorem wp_Abort (t : w64) (txn : SnapTxn) :
    {{ (snapTxn t txn : IProp GF) }} (App (Val (@! Abort)) (Val #t)) {{ RET #(); True }} := by
  wp_start as Ht
  iapply wp_snapAbort t txn Φ $$ Ht
  iapply HΦ
  itrivial

section model
variable {Choice Outcome : Type} [Pos.Countable Choice]
variable (initial : SnapStore)
  (procedure : Wandler.Request → Procedure (Snapshot.Action SnapKey (Option GoString))
    (Snapshot.Result SnapKey (Option GoString) Choice))
  (names : AppNames)

/-- `Begin` takes the action `begin` of the model. Its transaction has a snapshot, or none if
`Begin` failed, and writes nothing yet. -/
theorem wp_Begin (requestId : ReqId)
    (next : Snapshot.Result SnapKey (Option GoString) Choice →
      Procedure (Snapshot.Action SnapKey (Option GoString))
        (Snapshot.Result SnapKey (Option GoString) Choice)) :
    {{ Snapshot.inDatabase (GF := GF) initial procedure names ∗
        (Snapshot.app initial procedure).isApp names ∗
        (Snapshot.app initial procedure).remaining names requestId (.perform .begin next) }}
      (App (Val (@! Begin)) (Val #()))
    {{ (t : w64) (snapshot : Option (Nat × SnapStore)), RET #t;
        snapTxn t { snapshot := snapshot } ∗
        (Snapshot.app initial procedure).remaining names requestId
          (next (Snapshot.beginResult snapshot)) }} := by
  wp_start as ⟨#Hdb, #Happ, Hleft⟩
  iapply Snapshot.wp_begin initial procedure names requestId next Φ $$ Hdb Happ Hleft
  iintro %t %snapshot Ht Hleft
  iapply HΦ $$ %t %snapshot
  iframe Ht Hleft

/-- `Commit` ends a try of the transaction `body` that began with `snapshot`. The transaction
`txn` of the program has lost its snapshot, or it has `snapshot` and writes what `body` decides
to write. If it is committed, it had its snapshot, and the request goes on with what `body`
returns. If the database refused, the request goes on with `otherwise`, and if the database does
not say, with `unknown`. -/
theorem wp_Commit (body : Transaction SnapKey (Option GoString) Outcome)
    (next : Option Outcome → Procedure (Snapshot.Action SnapKey (Option GoString))
      (Snapshot.Result SnapKey (Option GoString) Choice))
    (unknown otherwise : Procedure (Snapshot.Action SnapKey (Option GoString))
      (Snapshot.Result SnapKey (Option GoString) Choice))
    (requestId : ReqId) (t : w64) (snapshot : Option (Nat × SnapStore)) (txn : SnapTxn)
    (kept : txn.snapshot = none ∨ txn.snapshot = snapshot)
    (decided : ∀ (start : Nat) (view : SnapStore), txn.snapshot = some (start, view) →
      txn.writes = (body view).writes) :
    {{ Snapshot.inDatabase (GF := GF) initial procedure names ∗
        (Snapshot.app initial procedure).isApp names ∗ snapTxn t txn ∗
        (Snapshot.app initial procedure).remaining names requestId
          (Snapshot.attemptAfter body next unknown otherwise (Snapshot.beginResult snapshot)) }}
      (App (Val (@! Commit)) (Val #t))
    {{ (outcome : w64), RET #outcome;
        (⌜outcome = snapCommitted⌝ ∗ ∃ (start : Nat) (view : SnapStore),
          ⌜txn.snapshot = some (start, view)⌝ ∗
          (Snapshot.app initial procedure).remaining names requestId
            (next (some (body view).outcome))) ∨
        (⌜outcome = snapFailed⌝ ∗
          (Snapshot.app initial procedure).remaining names requestId otherwise) ∨
        (⌜outcome = snapUnknown⌝ ∗
          (Snapshot.app initial procedure).remaining names requestId unknown) }} := by
  wp_start as ⟨#Hdb, #Happ, Ht, Hleft⟩
  cases snapshot with
  | none =>
    -- `Begin` failed: the request is already at `otherwise`
    have lost : txn.snapshot = none := kept.elim id id
    simp only [Snapshot.beginResult, Snapshot.attemptAfter]
    iapply Snapshot.wp_commit_lost initial procedure names t txn lost Φ $$ Hdb Ht
    iapply HΦ $$ %snapFailed
    iright; ileft
    iframe Hleft
    ipureintro; rfl
  | some taken =>
    obtain ⟨start, view⟩ := taken
    have same (writes : SnapStore) (isDecided : (body view).writes = writes) (start' : Nat)
        (view' : SnapStore) (has : txn.snapshot = some (start', view')) :
        start' = start ∧ txn.writes = writes := by
      have here : txn.snapshot = some (start, view) := kept.elim (fun lost => by
        rw [lost] at has; cases has) id
      cases has.symm.trans here
      exact ⟨rfl, (decided start view here).trans isDecided⟩
    have had (isSome : txn.snapshot.isSome) : txn.snapshot = some (start, view) :=
      kept.elim (fun lost => by rw [lost] at isSome; cases isSome) id
    cases decidedAs : body view with
    | done outcome =>
      simp only [Snapshot.beginResult, Snapshot.attemptAfter, decidedAs]
      iapply Snapshot.wp_commit initial procedure names requestId start ∅ _ t txn
        (same ∅ (by rw [decidedAs]; rfl)) Φ $$ Hdb Happ Ht Hleft
      isplit
      · iintro %isSome Hleft
        dsimp only
        iapply HΦ $$ %snapCommitted
        ileft
        isplit
        · ipureintro; rfl
        iexists start, view
        simp only [decidedAs, Decision.outcome]
        iframe Hleft
        ipureintro; exact had isSome
      isplit
      · iintro Hleft
        dsimp only
        iapply HΦ $$ %snapFailed
        iright; ileft
        iframe Hleft
        ipureintro; rfl
      · iintro %impossible
        exact absurd rfl impossible.2
    | write writes outcome =>
      simp only [Snapshot.beginResult, Snapshot.attemptAfter, decidedAs]
      iapply Snapshot.wp_commit initial procedure names requestId start writes _ t txn
        (same writes (by rw [decidedAs]; rfl)) Φ $$ Hdb Happ Ht Hleft
      isplit
      · iintro %isSome Hleft
        dsimp only
        iapply HΦ $$ %snapCommitted
        ileft
        isplit
        · ipureintro; rfl
        iexists start, view
        simp only [decidedAs, Decision.outcome]
        iframe Hleft
        ipureintro; exact had isSome
      isplit
      · iintro Hleft
        dsimp only
        iapply HΦ $$ %snapFailed
        iright; ileft
        iframe Hleft
        ipureintro; rfl
      · iintro - Hleft
        dsimp only
        iapply HΦ $$ %snapUnknown
        iright; iright
        iframe Hleft
        ipureintro; rfl

end model

end github_com.iasakura.wandler.snapkv

end proof

end Perennial
