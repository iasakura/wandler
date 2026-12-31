/-
Applications that keep their state in the database.

In the proof of such an application nobody owns `A.modelState`. It is in an invariant, with what
the database holds: `A.inDatabase names Stores` says that at any moment the database holds a
`store` and the model is in a `state` with `Stores store state`. The application chooses
`Stores`.

`App.wp_commitTxn` is the rule for a transaction. It takes one action of the model at the step
at which `Commit` takes effect: if the transaction commits, the action has the result `result`
and the model moves so that `Stores` holds of what the transaction wrote; if it fails, the action
has the result `refused` and the model stays. When `Commit` does not know which it was, the
model has moved as the database has, but the proof cannot tell which, and has nothing left to
answer the request with. `App.refuse` takes an action without a transaction.

Some facts about transactions, for the premise `commits` of the rule, are at the start.
-/
module

public import Wandler.App.Contract
public import Wandler.Kv.Specs

@[expose] public section

noncomputable section

namespace Wandler

open Perennial Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

/-! ## Transactions -/

namespace KvTxn

@[simp] theorem current_empty (store : KvStore) : ({} : KvTxn).Current store :=
  fun _ _ h => nomatch h

@[simp] theorem current_read (txn : KvTxn) (key : KvKey) (seen : Option (Option GoString))
    (store : KvStore) :
    (txn.read key seen).Current store ↔ txn.Current store ∧ seen = some (store !! key) := by
  refine ⟨fun h => ⟨fun k s hk => h k s (List.mem_append_left _ hk),
    h key seen (List.mem_append_right _ (List.mem_singleton.2 rfl))⟩, fun h k s hk => ?_⟩
  rcases List.mem_append.1 hk with hk | hk
  · exact h.1 k s hk
  · cases List.mem_singleton.1 hk; exact h.2

@[simp] theorem current_write (txn : KvTxn) (key : KvKey) (value : Option GoString)
    (store : KvStore) : (txn.write key value).Current store ↔ txn.Current store := Iff.rfl

@[simp] theorem apply_empty (store : KvStore) : ({} : KvTxn).apply store = store := rfl

@[simp] theorem apply_read (txn : KvTxn) (key : KvKey) (seen : Option (Option GoString))
    (store : KvStore) : (txn.read key seen).apply store = txn.apply store := rfl

@[simp] theorem apply_put (txn : KvTxn) (key : KvKey) (value : GoString) (store : KvStore) :
    (txn.write key (some value)).apply store = <[key := value]> (txn.apply store) := by
  simp [KvTxn.apply, KvTxn.write, KvTxn.applyWrite]

@[simp] theorem apply_delete (txn : KvTxn) (key : KvKey) (store : KvStore) :
    (txn.write key none).apply store = (txn.apply store).delete key := by
  simp [KvTxn.apply, KvTxn.write, KvTxn.applyWrite]

/-- A transaction that only reads leaves the database as it is. -/
theorem apply_of_writes_nil {txn : KvTxn} (h : txn.writes = []) (store : KvStore) :
    txn.apply store = store := by
  unfold KvTxn.apply; rw [h]; rfl

end KvTxn

/-! ## The invariant -/

/-- The namespace of the invariant of the database. -/
def kvN : Namespace := nroot.@"wandler.kv"

theorem appN_sub_kv : (↑appN : CoPset) ⊆ ⊤ ∖ ↑kvN := by
  unfold appN kvN; solve_ndisj

section app
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt kvExt]
variable [go_gctx : GoGlobalContext] [go.IntoValInj GoString] [go.IntoValInj w64]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable (A : App) [Pos.Countable A.State] [Pos.Countable A.Result] (names : AppNames)

/-- What the invariant of the database holds: the database holds `store`, the model is in
`state`, and `Stores store state`. -/
def App.stored (Stores : KvStore → A.State → Prop) : IProp GF :=
  iprop(∃ (store : KvStore) (state : A.State),
    kvStored store ∗ A.modelState names state ∗ ⌜Stores store state⌝)

instance App.stored_timeless (Stores : KvStore → A.State → Prop) :
    Timeless (A.stored (GF := GF) names Stores) := by
  unfold App.stored App.modelState; infer_instance

/-- The state of the model `A` is in the database: at any moment, `Stores` holds of what the
database holds and the state of the model. -/
def App.inDatabase (Stores : KvStore → A.State → Prop) : IProp GF :=
  inv kvN (A.stored names Stores)

instance App.inDatabase_persistent (Stores : KvStore → A.State → Prop) :
    Persistent (A.inDatabase (GF := GF) names Stores) := by
  unfold App.inDatabase; infer_instance

/-- When the server starts, the database holds `store` and the model is in its initial state. -/
theorem App.inDatabase_alloc (Stores : KvStore → A.State → Prop) (store : KvStore)
    (stores : Stores store A.initial) :
    ⊢ kvStored (GF := GF) store -∗ A.modelState names A.initial ={⊤}=∗
      A.inDatabase names Stores := by
  iintro Hs Hstate
  unfold App.inDatabase
  iapply inv_alloc kvN ⊤ (A.stored (GF := GF) names Stores) $$ [Hs Hstate]
  inext
  unfold App.stored
  iexists store, A.initial
  iframe Hs Hstate
  ipureintro; exact stores

/-- An action that the server refuses without asking the database: the model takes it with the
result `refused`, and stays as it is. -/
theorem App.refuse (Stores : KvStore → A.State → Prop) (requestId : ReqId) (action : A.Action)
    (next : A.Result → Procedure A.Action A.Result) (refused : A.Result)
    (refuses : ∀ state : A.State, A.step state action refused state) :
    ⊢ A.inDatabase (GF := GF) names Stores -∗ A.isApp names -∗
      A.remaining names requestId (.perform action next) ={⊤}=∗
      A.remaining names requestId (next refused) := by
  iintro #Hdb #Happ Hleft
  unfold App.inDatabase
  imod inv_acc (E := ⊤) (N := kvN) (fun _ _ => CoPset.mem_full) $$ Hdb with ⟨>Hstored, Hclose⟩
  unfold App.stored
  icases Hstored with ⟨%store, %state, Hs, Hstate, %stores⟩
  imod A.commit names appN_sub_kv requestId action next state state refused (refuses state)
    $$ Happ Hstate Hleft with ⟨Hstate, Hleft⟩
  imod Hclose $$ [Hs Hstate] with -
  · inext
    iexists store, state
    iframe Hs Hstate
    ipureintro; exact stores
  imodintro
  iexact Hleft

/-- A transaction as one action of the model. -/
theorem App.wp_commitTxn (Stores : KvStore → A.State → Prop) (requestId : ReqId)
    (action : A.Action) (next : A.Result → Procedure A.Action A.Result)
    (t : w64) (txn : KvTxn) (result refused : A.Result)
    (commits : ∀ (store : KvStore) (state : A.State), Stores store state → txn.Current store →
      ∃ stateAfter : A.State,
        A.step state action result stateAfter ∧ Stores (txn.apply store) stateAfter)
    (refuses : ∀ state : A.State, A.step state action refused state)
    (Φ : val → IProp GF) :
    ⊢ A.inDatabase names Stores -∗ A.isApp names -∗ kvTxn t txn -∗
      A.remaining names requestId (.perform action next) -∗
      ((A.remaining names requestId (next result) -∗ Φ #kvCommitted) ∧
       (A.remaining names requestId (next refused) -∗ Φ #kvFailed) ∧
       Φ #kvUnknown) -∗
      WP (ExternalOp kvExt.name "Commit" (Val #t)) {{ Φ }} := by
  iintro #Hdb #Happ Ht Hleft HΦ
  iapply wp_kvCommit t txn Φ $$ Ht
  iintro -
  unfold App.inDatabase
  imod inv_acc (E := ⊤) (N := kvN) (fun _ _ => CoPset.mem_full) $$ Hdb with ⟨>Hstored, Hclose⟩
  unfold App.stored
  icases Hstored with ⟨%store, %state, Hs, Hstate, %stores⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  iexists store
  iframe Hs
  isplit
  · iintro %current Hs
    obtain ⟨stateAfter, step, storesAfter⟩ := commits store state stores current
    imod Hmask
    imod A.commit names appN_sub_kv requestId action next state stateAfter result step
      $$ Happ Hstate Hleft with ⟨Hstate, Hleft⟩
    imod Hclose $$ [Hs Hstate] with -
    · inext
      iexists txn.apply store, stateAfter
      iframe Hs Hstate
      ipureintro; exact storesAfter
    imodintro
    icases HΦ with ⟨HΦ, -⟩
    iapply HΦ $$ Hleft
  isplit
  · iintro Hs
    imod Hmask
    imod A.commit names appN_sub_kv requestId action next state state refused (refuses state)
      $$ Happ Hstate Hleft with ⟨Hstate, Hleft⟩
    imod Hclose $$ [Hs Hstate] with -
    · inext
      iexists store, state
      iframe Hs Hstate
      ipureintro; exact stores
    imodintro
    icases HΦ with ⟨-, HΦ, -⟩
    iapply HΦ $$ Hleft
  · iintro %store' %effect Hs
    imod Hmask
    icases HΦ with ⟨-, -, HΦ⟩
    rcases effect.2 with rfl | ⟨current, rfl⟩
    · imod Hclose $$ [Hs Hstate] with -
      · inext
        iexists store', state
        iframe Hs Hstate
        ipureintro; exact stores
      imodintro
      iexact HΦ
    · obtain ⟨stateAfter, step, storesAfter⟩ := commits store state stores current
      imod A.commit names appN_sub_kv requestId action next state stateAfter result step
        $$ Happ Hstate Hleft with ⟨Hstate, -⟩
      imod Hclose $$ [Hs Hstate] with -
      · inext
        iexists txn.apply store, stateAfter
        iframe Hs Hstate
        ipureintro; exact storesAfter
      imodintro
      iexact HΦ

end app

end Wandler
