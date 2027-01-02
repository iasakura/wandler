/-
Applications that keep their state in the database.

In the proof of such an application nobody owns `A.modelState`. It is in an invariant, with the
database: `A.inDatabase names Stores` says that at any moment the database holds a `store` and the
model is in a `state` with `Stores store state`. The application chooses `Stores`. The invariant
holds across a crash of the server, because the database and the state of the model do.

`App.wp_commitTxn` is the rule for a transaction. It takes one action of the model at the step
at which the database commits the transaction (`App.Commits`): the action has the result
`result`, and the model moves so that `Stores` holds of what the transaction wrote. If `Commit`
fails, the action has the result `refused` and the model stays. `App.refuse` takes an action
without a transaction. A handler that tries again after a `Commit` that failed has the rules of
`Wandler/Kv/Retry.lean`.

`App.wp_beginView` is the rule for a view, a transaction that only reads. It takes the action at the
step at which the view begins, with the result that follows from what the database holds then. So
there is no rule for the end: if the view ends well, what the program has read in it is from there.

When `Commit` does not know, the transaction is in doubt, and the database may commit it later,
at a step of another request or after a crash. So the proof leaves in the invariant what it
takes to take the action then (`App.inDoubt`): what is left of the request. It has nothing left
to answer the request with. Whoever looks at the database next takes the action, if the database
has committed the transaction by then (`App.settle`).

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
  ⟨nofun, nofun⟩

@[simp] theorem current_read (txn : KvTxn) (key : KvKey) (seen : Option (Option GoString))
    (store : KvStore) :
    (txn.read key seen).Current store ↔ txn.Current store ∧ seen = some (store !! key) := by
  simp only [KvTxn.Current, KvTxn.read, List.mem_append, List.mem_singleton, or_imp, forall_and,
    Prod.mk.injEq, and_imp, forall_eq_apply_imp_iff, forall_eq]
  exact and_right_comm

/-- What an application learns from a `list`, when the transaction commits. -/
@[simp] theorem current_list (txn : KvTxn) (range : KvRange) (seen : Option (List KvRow))
    (store : KvStore) :
    (txn.list range seen).Current store ↔
      txn.Current store ∧ ∃ rows, seen = some rows ∧ store.IsPage range rows := by
  simp only [KvTxn.Current, KvTxn.list, List.mem_append, List.mem_singleton, or_imp, forall_and,
    Prod.mk.injEq, and_imp, forall_eq_apply_imp_iff, forall_eq, and_assoc]

/-- A transaction that has listed `range` and nothing else commits only if the rows are still those
of the database. -/
example (range : KvRange) (seen : Option (List KvRow)) (store : KvStore)
    (current : (({} : KvTxn).list range seen).Current store) :
    ∃ rows, seen = some rows ∧ store.IsPage range rows := by simpa using current

@[simp] theorem current_write (txn : KvTxn) (key : KvKey) (value : Option GoString)
    (store : KvStore) : (txn.write key value).Current store ↔ txn.Current store := Iff.rfl

@[simp] theorem lastRows_list (txn : KvTxn) (range : KvRange) (seen : Option (List KvRow)) :
    (txn.list range seen).lastRows = seen.getD [] := by
  simp [KvTxn.lastRows, KvTxn.list]

@[simp] theorem apply_empty (store : KvStore) : ({} : KvTxn).apply store = store := rfl

@[simp] theorem apply_read (txn : KvTxn) (key : KvKey) (seen : Option (Option GoString))
    (store : KvStore) : (txn.read key seen).apply store = txn.apply store := rfl

@[simp] theorem apply_list (txn : KvTxn) (range : KvRange) (seen : Option (List KvRow))
    (store : KvStore) : (txn.list range seen).apply store = txn.apply store := rfl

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

/-- If the database commits `txn`, the model takes `action` with the result `result`: where
`Stores` holds and the transaction finds what it read, the model can take the action, and
`Stores` holds of what the transaction has written and the state after the action. -/
def App.Commits (Stores : KvStore → A.State → Prop) (txn : KvTxn) (action : A.Action)
    (result : A.Result) : Prop :=
  ∀ (store : KvStore) (state : A.State), Stores store state → txn.Current store →
    ∃ stateAfter : A.State,
      A.step state action result stateAfter ∧ Stores (txn.apply store) stateAfter

/-- What the invariant keeps of a transaction in doubt: some request has an action left that the
model takes if the database commits the transaction. -/
def App.inDoubt (Stores : KvStore → A.State → Prop) (txn : KvTxn) : IProp GF :=
  iprop(∃ (requestId : ReqId) (action : A.Action)
      (next : A.Result → Procedure A.Action A.Result) (result : A.Result),
    A.remaining names requestId (.perform action next) ∗
    ⌜A.Commits Stores txn action result⌝)

/-- What the invariant of the database holds: the database is `db`, the model is in `state`,
`Stores` holds of what the database holds and `state`, and each transaction in doubt has its
action left. -/
def App.stored (Stores : KvStore → A.State → Prop) : IProp GF :=
  iprop(∃ (db : KvDb) (state : A.State),
    kvDb db ∗ A.modelState names state ∗ ⌜Stores db.store state⌝ ∗
    [∗list] txn ∈ db.inDoubt, A.inDoubt names Stores txn)

omit [HasExt tcpExt] [HasExt kvExt] [go.IntoValInj GoString] [go.IntoValInj w64]
  [Pos.Countable A.State] in
theorem App.inDoubt_iff (Stores : KvStore → A.State → Prop) (txn : KvTxn) :
    A.inDoubt (GF := GF) names Stores txn ⊣⊢
      iprop(∃ (requestId : ReqId) (action : A.Action)
          (next : A.Result → Procedure A.Action A.Result) (result : A.Result),
        A.remaining names requestId (.perform action next) ∗
        ⌜A.Commits Stores txn action result⌝) := .rfl

instance App.inDoubt_timeless (Stores : KvStore → A.State → Prop) (txn : KvTxn) :
    Timeless (A.inDoubt (GF := GF) names Stores txn) := by
  unfold App.inDoubt App.remaining; infer_instance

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

omit [HasExt tcpExt] [go.IntoValInj GoString] [go.IntoValInj w64] in
/-- When the server first starts, the database holds `store`, no transaction is in doubt, and the
model is in its initial state. -/
theorem App.inDatabase_alloc (Stores : KvStore → A.State → Prop) (store : KvStore)
    (stores : Stores store A.initial) :
    ⊢ kvDb (GF := GF) { store := store } -∗ A.modelState names A.initial ={⊤}=∗
      A.inDatabase names Stores := by
  iintro Hs Hstate
  unfold App.inDatabase
  iapply inv_alloc kvN ⊤ (A.stored (GF := GF) names Stores) $$ [Hs Hstate]
  inext
  unfold App.stored
  iexists { store := store }, A.initial
  iframe Hs Hstate
  isplitl []
  · ipureintro; exact stores
  · iapply BigSepL.bigSepL_nil.2
    itrivial

omit [go.IntoValInj GoString] [go.IntoValInj w64] in
/-- The database commits transactions in doubt: the model takes their actions. -/
theorem App.settle (Stores : KvStore → A.State → Prop) {mask : CoPset}
    (maskHasApp : ↑appN ⊆ mask) {db db' : KvDb} (settles : db.Settles db') (state : A.State)
    (stores : Stores db.store state) :
    ⊢ A.isApp (GF := GF) names -∗ A.modelState names state -∗
      ([∗list] txn ∈ db.inDoubt, A.inDoubt names Stores txn) ={mask}=∗
      ∃ state' : A.State, A.modelState names state' ∗ ⌜Stores db'.store state'⌝ ∗
        [∗list] txn ∈ db'.inDoubt, A.inDoubt names Stores txn := by
  induction settles generalizing state with
  | none db =>
    iintro - Hstate Hdoubt
    imodintro
    iexists state
    iframe Hstate Hdoubt
    ipureintro; exact stores
  | @commit store before after txn db' current _ ih =>
    iintro #Happ Hstate Hdoubt
    icases BigSepL.bigSepL_append.1 $$ Hdoubt with ⟨Hbefore, Hrest⟩
    icases BigSepL.bigSepL_cons.1 $$ Hrest with ⟨Htxn, Hafter⟩
    icases (A.inDoubt_iff names Stores txn).mp $$ Htxn
      with ⟨%requestId, %action, %next, %result, Hleft, %commits⟩
    obtain ⟨stateAfter, step, storesAfter⟩ := commits store state stores current
    imod A.commit names maskHasApp requestId action next state stateAfter result step
      $$ Happ Hstate Hleft with ⟨Hstate, -⟩
    iapply ih stateAfter storesAfter $$ Happ Hstate [Hbefore Hafter]
    iapply BigSepL.bigSepL_append.2
    iframe Hbefore Hafter

omit [go.IntoValInj GoString] [go.IntoValInj w64] in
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
  icases Hstored with ⟨%db, %state, Hs, Hstate, %stores, Hdoubt⟩
  imod A.commit names appN_sub_kv requestId action next state state refused (refuses state)
    $$ Happ Hstate Hleft with ⟨Hstate, Hleft⟩
  imod Hclose $$ [Hs Hstate Hdoubt] with -
  · inext
    iexists db, state
    iframe Hs Hstate Hdoubt
    ipureintro; exact stores
  imodintro
  iexact Hleft

/-- `Get` in a transaction of the application. What it saw is some value: the rule for `Commit`
says what follows from it. -/
theorem App.wp_getTxn (Stores : KvStore → A.State → Prop) (t : w64) (table key : GoString)
    (txn : KvTxn) (Φ : val → IProp GF) :
    ⊢ A.inDatabase names Stores -∗ A.isApp names -∗ kvTxn t txn -∗
      (∀ seen : Option (Option GoString), kvTxn t (txn.read (table, key) seen) -∗
        Φ (PairV #(seen.join.getD (go!"")) #seen.join.isSome)) -∗
      WP (ExternalOp kvExt.name "Get" (Val (PairV (PairV #t #table) #key))) {{ Φ }} := by
  iintro #Hdb #Happ Ht HΦ
  iapply wp_kvGet t table key txn $$ Ht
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
  iintro %db' %seen ⟨-, Hs, %effect⟩
  have settles : db.Settles db' := by
    rcases effect with ⟨-, rfl⟩ | ⟨settles, -⟩
    · exact .none db'
    · exact settles
  imod Hmask
  imod A.settle names Stores appN_sub_kv settles state stores $$ Happ Hstate Hdoubt
    with ⟨%state', Hstate, %stores', Hdoubt⟩
  imod Hclose $$ [Hs Hstate Hdoubt] with -
  · inext
    iexists db', state'
    iframe Hs Hstate Hdoubt
    ipureintro; exact stores'
  imodintro
  iintro Ht
  iapply HΦ $$ Ht

/-- `list` in a transaction of the application, as `Get`. The Go function `List` has the rule that
programs use (`wp_List`). -/
theorem App.wp_listTxn (Stores : KvStore → A.State → Prop) (t : w64) (table after : GoString)
    (limit : w64) (txn : KvTxn) (Φ : val → IProp GF) :
    ⊢ A.inDatabase names Stores -∗ A.isApp names -∗ kvTxn t txn -∗
      (∀ seen : Option (List KvRow), ⌜(seen.getD []).length ≤ limit.toNat⌝ -∗
        kvTxn t (txn.list ⟨table, after, limit.toNat⟩ seen) -∗
        Φ #(W64 (seen.getD []).length)) -∗
      WP (ExternalOp kvExt.name "list"
        (Val (PairV (PairV (PairV #t #table) #after) #limit))) {{ Φ }} := by
  iintro #Hdb #Happ Ht HΦ
  iapply wp_kvList t table after limit txn $$ Ht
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
  iintro %db' %seen ⟨-, Hs, %effect⟩
  have settles : db.Settles db' := by
    rcases effect with ⟨-, rfl⟩ | ⟨settles, -⟩
    · exact .none db'
    · exact settles
  have fits : (seen.getD []).length ≤ limit.toNat := by
    rcases effect with ⟨rfl, -⟩ | ⟨-, rows, rfl, isPage⟩
    · exact Nat.zero_le _
    · exact isPage.atMost
  imod Hmask
  imod A.settle names Stores appN_sub_kv settles state stores $$ Happ Hstate Hdoubt
    with ⟨%state', Hstate, %stores', Hdoubt⟩
  imod Hclose $$ [Hs Hstate Hdoubt] with -
  · inext
    iexists db', state'
    iframe Hs Hstate Hdoubt
    ipureintro; exact stores'
  imodintro
  iintro Ht
  iapply HΦ $$ %seen %fits Ht

/-- What is left of a request after its view has begun. If the view `sees` the database, the database holds some
`state` of the model, and the action has been taken, with the result `resultOf state`. If the view will fail, the
request still has its action left. -/
def App.afterBeginView (Stores : KvStore → A.State → Prop) (requestId : ReqId) (action : A.Action)
    (next : A.Result → Procedure A.Action A.Result) (resultOf : A.State → A.Result)
    (sees : Option KvStore) : IProp GF :=
  match sees with
  | none => A.remaining names requestId (.perform action next)
  | some store => iprop(∃ state : A.State, ⌜Stores store state⌝ ∗
      A.remaining names requestId (next (resultOf state)))

/-- A view as one action of the model, which does not change its state. `resultOf state` is the
result of the action if the model is in `state` when the view begins. When the view fails, the model does
not move, and the request still has its action left. -/
theorem App.wp_beginView (Stores : KvStore → A.State → Prop) (requestId : ReqId)
    (action : A.Action) (next : A.Result → Procedure A.Action A.Result)
    (resultOf : A.State → A.Result)
    (isResult : ∀ (store : KvStore) (state : A.State), Stores store state →
      A.step state action (resultOf state) state)
    (Φ : val → IProp GF) :
    ⊢ A.inDatabase names Stores -∗ A.isApp names -∗
      A.remaining names requestId (.perform action next) -∗
      (∀ (n : w64) (sees : Option KvStore), kvView n { sees } -∗
        A.afterBeginView names Stores requestId action next resultOf sees -∗ Φ #n) -∗
      WP (ExternalOp kvExt.name "beginView" (Val #())) {{ Φ }} := by
  iintro #Hdb #Happ Hleft HΦ
  iapply wp_kvBeginView $$ []
  · itrivial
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
  iintro %db' %sees ⟨-, Hs, %effect⟩
  have settles : db.Settles db' := by
    rcases effect with ⟨-, rfl⟩ | ⟨settles, -⟩
    · exact .none db'
    · exact settles
  imod Hmask
  imod A.settle names Stores appN_sub_kv settles state stores $$ Happ Hstate Hdoubt
    with ⟨%state', Hstate, %stores', Hdoubt⟩
  cases sees with
  | none =>
    imod Hclose $$ [Hs Hstate Hdoubt] with -
    · inext
      iexists db', state'
      iframe Hs Hstate Hdoubt
      ipureintro; exact stores'
    imodintro
    iintro %n Hn
    iapply HΦ $$ %n %none Hn
    unfold App.afterBeginView
    iexact Hleft
  | some store =>
    obtain rfl : store = db'.store := by
      rcases effect with ⟨none, -⟩ | ⟨-, same⟩
      · cases none
      · cases same; rfl
    imod A.commit names appN_sub_kv requestId action next state' state' (resultOf state')
      (isResult _ _ stores') $$ Happ Hstate Hleft with ⟨Hstate, Hleft⟩
    imod Hclose $$ [Hs Hstate Hdoubt] with -
    · inext
      iexists db', state'
      iframe Hs Hstate Hdoubt
      ipureintro; exact stores'
    imodintro
    iintro %n Hn
    iapply HΦ $$ %n %(some db'.store) Hn
    unfold App.afterBeginView
    iexists state'
    iframe Hleft
    ipureintro; exact stores'

/-- A transaction as one action of the model. -/
theorem App.wp_commitTxn (Stores : KvStore → A.State → Prop) (requestId : ReqId)
    (action : A.Action) (next : A.Result → Procedure A.Action A.Result)
    (t : w64) (txn : KvTxn) (result refused : A.Result)
    (commits : A.Commits Stores txn action result)
    (refuses : ∀ state : A.State, A.step state action refused state)
    (Φ : val → IProp GF) :
    ⊢ A.inDatabase names Stores -∗ A.isApp names -∗ kvTxn t txn -∗
      A.remaining names requestId (.perform action next) -∗
      ((A.remaining names requestId (next result) -∗ Φ #kvCommitted) ∧
       (A.remaining names requestId (next refused) -∗ Φ #kvFailed) ∧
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
    imod A.commit names appN_sub_kv requestId action next state state refused (refuses state)
      $$ Happ Hstate Hleft with ⟨Hstate, Hleft⟩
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

end app

end Wandler
