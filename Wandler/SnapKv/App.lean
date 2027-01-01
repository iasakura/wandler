/-
Applications whose model is `Snapshot.app`: their state is the database.

In the proof of such an application nobody owns the state of the model. It is in an invariant with
the state of the database, and the two are the same (`Snapshot.inDatabase`). So the operations of
the database are actions of the model, taken at the step at which the operation takes effect:

* `Snapshot.wp_begin`: `Begin` is the action `begin`, with the snapshot of the transaction as its
  result, or `failed`.
* `Snapshot.wp_commit`: `Commit` is the action `commit`, with the result `committed`, `failed` or
  `unknown`. The transaction has to be the one that the action names: it has the snapshot of the
  `begin`, and writes what the action writes. A transaction that has lost its snapshot may commit
  for any action: its `Commit` fails, and so does the action.
* `Snapshot.choose`: the action `choose`, which is no operation of the database.

`Get`, `Put` and `Delete` are no actions: they read and change the transaction, which the model does
not have (`Wandler/SnapKv/Specs.lean`). `SnapTxn.Read` says what a proof knows after some `Get`s:
facts about the snapshot, if the transaction still has it.
-/
module

public import Wandler.App.Contract
public import Wandler.SnapKv.Specs

@[expose] public section

noncomputable section

namespace Wandler

open Perennial Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

/-! ## What a transaction has read -/

namespace SnapTxn

/-- Since it was `txn`, the transaction has only read, and is now `after`: it writes the same. It
has lost its snapshot, or it has the snapshot of `txn`, and then `fact` holds of what the snapshot
holds. -/
structure Read (txn after : SnapTxn) (fact : SnapStore → Prop) : Prop where
  writes : after.writes = txn.writes
  snapshot : after.snapshot = none ∨
    (after.snapshot = txn.snapshot ∧
      ∀ (start : Nat) (view : SnapStore), txn.snapshot = some (start, view) → fact view)

theorem Read.refl (txn : SnapTxn) : txn.Read txn fun _ => True :=
  ⟨rfl, .inr ⟨rfl, fun _ _ _ => trivial⟩⟩

theorem Read.trans {txn middle after : SnapTxn} {fact more : SnapStore → Prop}
    (first : txn.Read middle fact) (second : middle.Read after more) :
    txn.Read after fun view => fact view ∧ more view := by
  refine ⟨second.writes.trans first.writes, ?_⟩
  rcases second.snapshot with lost | ⟨same, holds⟩
  · exact .inl lost
  · rcases first.snapshot with lost | ⟨same', holds'⟩
    · exact .inl (same.trans lost)
    · exact .inr ⟨same.trans same', fun start view taken =>
        ⟨holds' start view taken, holds start view (same'.trans taken)⟩⟩

theorem Read.mono {txn after : SnapTxn} {fact more : SnapStore → Prop}
    (read : txn.Read after fact) (implies : ∀ view : SnapStore, fact view → more view) :
    txn.Read after more :=
  ⟨read.writes, read.snapshot.imp_right fun ⟨same, holds⟩ =>
    ⟨same, fun start view taken => implies view (holds start view taken)⟩⟩

/-- If the transaction still has a snapshot, it is that of `txn`, and the fact holds of it. -/
theorem Read.kept {txn after : SnapTxn} {fact : SnapStore → Prop} (read : txn.Read after fact)
    {start : Nat} {view : SnapStore} (taken : after.snapshot = some (start, view)) :
    txn.snapshot = some (start, view) ∧ fact view := by
  rcases read.snapshot with lost | ⟨same, holds⟩
  · rw [lost] at taken; cases taken
  · exact ⟨same ▸ taken, holds start view (same ▸ taken)⟩

/-- The transaction `txn` of the program is a try of the transaction `body` of the model that began
with `snapshot`. It has lost its snapshot, or it has `snapshot`; then it writes what `body` decides
to write from it, and `body` returns `outcome`. -/
structure Tries {Outcome : Type} (txn : SnapTxn) (snapshot : Option (Nat × SnapStore))
    (body : Transaction SnapKey (Option GoString) Outcome) (outcome : Outcome) : Prop where
  kept : txn.snapshot = none ∨ txn.snapshot = snapshot
  decided : ∀ (start : Nat) (view : SnapStore), txn.snapshot = some (start, view) →
    txn.writes = (body view).writes ∧ (body view).outcome = outcome

/-- A try that has read, and then noted what to write: it is enough to look at the snapshots of
which the facts that it read hold. -/
theorem Tries.of_read {Outcome : Type} {snapshot : Option (Nat × SnapStore)}
    {after final : SnapTxn} {fact : SnapStore → Prop}
    {body : Transaction SnapKey (Option GoString) Outcome} {outcome : Outcome}
    (read : SnapTxn.Read { snapshot := snapshot } after fact)
    (sameSnapshot : final.snapshot = after.snapshot)
    (decided : ∀ view : SnapStore, fact view →
      final.writes = (body view).writes ∧ (body view).outcome = outcome) :
    final.Tries snapshot body outcome where
  kept := by
    rw [sameSnapshot]
    exact read.snapshot.imp_right fun kept => kept.1
  decided start view taken := decided view (read.kept (sameSnapshot ▸ taken)).2

end SnapTxn

/-! ## The invariant, and the operations as actions -/

/-- How a result is counted. -/
def Snapshot.Result.code {Key Value Choice : Type} :
    Snapshot.Result Key Value Choice → ((Nat × GMap Key Value) ⊕ Choice) ⊕ Nat
  | .snapshot start store => .inl (.inl (start, store))
  | .chosen choice => .inl (.inr choice)
  | .committed => .inr 0
  | .failed => .inr 1
  | .unknown => .inr 2

instance snapshotResult_countable {Key Value Choice : Type} [DecidableEq Key] [Pos.Countable Key]
    [Pos.Countable Value] [Pos.Countable Choice] :
    Pos.Countable (Snapshot.Result Key Value Choice) :=
  .ofInjective (fun result => Pos.Countable.encode result.code) fun a b h => by
    have h : a.code = b.code := Pos.encode_inj h
    cases a <;> cases b <;> cases h <;> rfl

/-- The result of `begin` for a transaction that `Begin` returned with `snapshot`. -/
def Snapshot.beginResult {Key Value Choice : Type} :
    Option (Nat × GMap Key Value) → Snapshot.Result Key Value Choice
  | some (start, view) => .snapshot start view
  | none => .failed

/-- The namespace of the invariant of the database. -/
def snapN : Namespace := nroot.@"wandler.snapkv"

theorem appN_sub_snap : (↑appN : CoPset) ⊆ ⊤ ∖ ↑snapN := by
  unfold appN snapN; solve_ndisj

section app
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt snapExt]
variable [go_gctx : GoGlobalContext] [go.IntoValInj GoString] [go.IntoValInj w64]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable {Choice : Type} [Pos.Countable Choice]
variable (initial : SnapStore)
  (procedure : Request → Procedure (Snapshot.Action SnapKey (Option GoString))
    (Snapshot.Result SnapKey (Option GoString) Choice))
  (names : AppNames)

instance : Pos.Countable (Snapshot.app initial procedure).State := snapshotState_countable
instance : Pos.Countable (Snapshot.app initial procedure).Result := snapshotResult_countable

/-- What the invariant of the database holds: the database is in `state`, and so is the model. -/
def Snapshot.stored : IProp GF :=
  iprop(∃ state : SnapState,
    snapStored state ∗ (Snapshot.app initial procedure).modelState names state)

instance Snapshot.stored_timeless :
    Timeless (Snapshot.stored (GF := GF) initial procedure names) := by
  unfold Snapshot.stored App.modelState; infer_instance

/-- The state of the model `Snapshot.app initial procedure` is the state of the database, at any
moment. -/
def Snapshot.inDatabase : IProp GF := inv snapN (Snapshot.stored initial procedure names)

instance Snapshot.inDatabase_persistent :
    Persistent (Snapshot.inDatabase (GF := GF) initial procedure names) := by
  unfold Snapshot.inDatabase; infer_instance

/-- When the server starts, the database holds `initial` and nothing is committed yet, which is the
initial state of the model. -/
theorem Snapshot.inDatabase_alloc :
    ⊢ snapStored (GF := GF) { store := initial, commits := [] } -∗
      (Snapshot.app initial procedure).modelState names (Snapshot.app initial procedure).initial
      ={⊤}=∗ Snapshot.inDatabase initial procedure names := by
  iintro Hs Hstate
  unfold Snapshot.inDatabase
  iapply inv_alloc snapN ⊤ (Snapshot.stored (GF := GF) initial procedure names) $$ [Hs Hstate]
  inext
  unfold Snapshot.stored
  iexists { store := initial, commits := [] }
  iframe Hs Hstate

/-- The server chooses `choice`: the action `choose` of the model. -/
theorem Snapshot.choose (requestId : ReqId)
    (next : Snapshot.Result SnapKey (Option GoString) Choice →
      Procedure (Snapshot.Action SnapKey (Option GoString))
        (Snapshot.Result SnapKey (Option GoString) Choice))
    (choice : Choice) :
    ⊢ Snapshot.inDatabase (GF := GF) initial procedure names -∗
      (Snapshot.app initial procedure).isApp names -∗
      (Snapshot.app initial procedure).remaining names requestId (.perform .choose next) ={⊤}=∗
      (Snapshot.app initial procedure).remaining names requestId (next (.chosen choice)) := by
  iintro #Hdb #Happ Hleft
  unfold Snapshot.inDatabase
  imod inv_acc (E := ⊤) (N := snapN) (fun _ _ => CoPset.mem_full) $$ Hdb with ⟨>Hstored, Hclose⟩
  unfold Snapshot.stored
  icases Hstored with ⟨%state, Hs, Hstate⟩
  imod (Snapshot.app initial procedure).commit names appN_sub_snap requestId .choose next state
    state (.chosen choice) (.choose choice) $$ Happ Hstate Hleft with ⟨Hstate, Hleft⟩
  imod Hclose $$ [Hs Hstate] with -
  · inext
    iexists state
    iframe Hs Hstate
  imodintro
  iexact Hleft

/-- `Begin` as the action `begin` of the model. -/
theorem Snapshot.wp_begin (requestId : ReqId)
    (next : Snapshot.Result SnapKey (Option GoString) Choice →
      Procedure (Snapshot.Action SnapKey (Option GoString))
        (Snapshot.Result SnapKey (Option GoString) Choice))
    (Φ : val → IProp GF) :
    ⊢ Snapshot.inDatabase initial procedure names -∗
      (Snapshot.app initial procedure).isApp names -∗
      (Snapshot.app initial procedure).remaining names requestId (.perform .begin next) -∗
      (∀ (t : w64) (snapshot : Option (Nat × SnapStore)),
        snapTxn t { snapshot := snapshot } -∗
        (Snapshot.app initial procedure).remaining names requestId
          (next (Snapshot.beginResult snapshot)) -∗
        Φ #t) -∗
      WP (ExternalOp snapExt.name "Begin" (Val #())) {{ Φ }} := by
  iintro #Hdb #Happ Hleft HΦ
  iapply wp_snapBegin Φ
  iintro -
  unfold Snapshot.inDatabase
  imod inv_acc (E := ⊤) (N := snapN) (fun _ _ => CoPset.mem_full) $$ Hdb with ⟨>Hstored, Hclose⟩
  unfold Snapshot.stored
  icases Hstored with ⟨%state, Hs, Hstate⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  iexists state
  iframe Hs
  iintro %snapshot %taken Hs
  imod Hmask
  have step : Snapshot.Step (Choice := Choice) state .begin (Snapshot.beginResult snapshot)
      state := by
    rcases taken with rfl | rfl
    · exact .beginFails
    · exact .begin
  imod (Snapshot.app initial procedure).commit names appN_sub_snap requestId .begin next state
    state (Snapshot.beginResult snapshot) step $$ Happ Hstate Hleft with ⟨Hstate, Hleft⟩
  imod Hclose $$ [Hs Hstate] with -
  · inext
    iexists state
    iframe Hs Hstate
  imodintro
  iintro %t Ht
  iapply HΦ $$ Ht Hleft

/-- `Commit` as the action `commit` of the model, for a transaction that has the snapshot of the
action's `begin` and writes what the action writes, or has lost its snapshot. It is committed only
if it has its snapshot, and the outcome is unknown only if it also writes something. -/
theorem Snapshot.wp_commit (requestId : ReqId) (start : Nat) (writes : SnapStore)
    (next : Snapshot.Result SnapKey (Option GoString) Choice →
      Procedure (Snapshot.Action SnapKey (Option GoString))
        (Snapshot.Result SnapKey (Option GoString) Choice))
    (t : w64) (txn : SnapTxn)
    (same : ∀ (start' : Nat) (view : SnapStore), txn.snapshot = some (start', view) →
      start' = start ∧ txn.writes = writes)
    (Φ : val → IProp GF) :
    ⊢ Snapshot.inDatabase initial procedure names -∗
      (Snapshot.app initial procedure).isApp names -∗ snapTxn t txn -∗
      (Snapshot.app initial procedure).remaining names requestId
        (.perform (.commit start writes) next) -∗
      ((⌜txn.snapshot.isSome⌝ -∗
          (Snapshot.app initial procedure).remaining names requestId (next .committed) -∗
          Φ #snapCommitted) ∧
       ((Snapshot.app initial procedure).remaining names requestId (next .failed) -∗
          Φ #snapFailed) ∧
       (⌜txn.snapshot.isSome ∧ writes ≠ ∅⌝ -∗
          (Snapshot.app initial procedure).remaining names requestId (next .unknown) -∗
          Φ #snapUnknown)) -∗
      WP (ExternalOp snapExt.name "Commit" (Val #t)) {{ Φ }} := by
  iintro #Hdb #Happ Ht Hleft HΦ
  iapply wp_snapCommit t txn Φ $$ Ht
  iintro -
  unfold Snapshot.inDatabase
  imod inv_acc (E := ⊤) (N := snapN) (fun _ _ => CoPset.mem_full) $$ Hdb with ⟨>Hstored, Hclose⟩
  unfold Snapshot.stored
  icases Hstored with ⟨%state, Hs, Hstate⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  iexists state
  iframe Hs
  isplit
  · iintro %start' %view %effect Hs
    obtain ⟨taken, noConflict⟩ := effect
    obtain ⟨rfl, rfl⟩ := same start' view taken
    imod Hmask
    imod (Snapshot.app initial procedure).commit names appN_sub_snap requestId
      (.commit start' txn.writes) next state (state.commit txn.writes) .committed
      (.commit noConflict) $$ Happ Hstate Hleft with ⟨Hstate, Hleft⟩
    imod Hclose $$ [Hs Hstate] with -
    · inext
      iexists state.commit txn.writes
      iframe Hs Hstate
    imodintro
    icases HΦ with ⟨HΦ, -⟩
    iapply HΦ $$ %(by rw [taken]; rfl) Hleft
  isplit
  · iintro Hs
    imod Hmask
    imod (Snapshot.app initial procedure).commit names appN_sub_snap requestId
      (.commit start writes) next state state .failed .commitFails
      $$ Happ Hstate Hleft with ⟨Hstate, Hleft⟩
    imod Hclose $$ [Hs Hstate] with -
    · inext
      iexists state
      iframe Hs Hstate
    imodintro
    icases HΦ with ⟨-, HΦ, -⟩
    iapply HΦ $$ Hleft
  · iintro %start' %view %state' %effect Hs
    obtain ⟨taken, hasWrites, effect⟩ := effect
    obtain ⟨rfl, rfl⟩ := same start' view taken
    imod Hmask
    have step : Snapshot.Step (Choice := Choice) state (.commit start' txn.writes) .unknown
        state' := by
      rcases effect with rfl | ⟨noConflict, rfl⟩
      · exact .unknownFailed
      · exact .unknownCommitted noConflict
    imod (Snapshot.app initial procedure).commit names appN_sub_snap requestId
      (.commit start' txn.writes) next state state' .unknown step
      $$ Happ Hstate Hleft with ⟨Hstate, Hleft⟩
    imod Hclose $$ [Hs Hstate] with -
    · inext
      iexists state'
      iframe Hs Hstate
    imodintro
    icases HΦ with ⟨-, -, HΦ⟩
    iapply HΦ $$ %(⟨by rw [taken]; rfl, hasWrites⟩ : _ ∧ _) Hleft

/-- `Commit` of a transaction that has lost its snapshot fails, and is no action of the model. -/
theorem Snapshot.wp_commit_lost (t : w64) (txn : SnapTxn) (lost : txn.snapshot = none)
    (Φ : val → IProp GF) :
    ⊢ Snapshot.inDatabase initial procedure names -∗ snapTxn t txn -∗ Φ #snapFailed -∗
      WP (ExternalOp snapExt.name "Commit" (Val #t)) {{ Φ }} := by
  iintro #Hdb Ht HΦ
  iapply wp_snapCommit t txn Φ $$ Ht
  iintro -
  unfold Snapshot.inDatabase
  imod inv_acc (E := ⊤) (N := snapN) (fun _ _ => CoPset.mem_full) $$ Hdb with ⟨>Hstored, Hclose⟩
  unfold Snapshot.stored
  icases Hstored with ⟨%state, Hs, Hstate⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  iexists state
  iframe Hs
  isplit
  · iintro %start %view %effect
    rw [lost] at effect
    exact nomatch effect.1
  isplit
  · iintro Hs
    imod Hmask
    imod Hclose $$ [Hs Hstate] with -
    · inext
      iexists state
      iframe Hs Hstate
    imodintro
    iexact HΦ
  · iintro %start %view %state' %effect
    rw [lost] at effect
    exact nomatch effect.1

end app

end Wandler
