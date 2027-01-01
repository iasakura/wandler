/-
Applications that call other servers and keep their own state in the database.

The state of a model `App.withCalls initial step procedure` has two parts: the state of the
application itself, and the calls that it has made. `callsInv` (`Wandler/Dial/App.lean`) keeps the
calls, with the record of the connections that the program opened, and leaves the first part to the
application: `ownState names value`. Here it is in an invariant, with the database:
`ownInDatabase initial step procedure names Stores` says that at any moment the database holds a
`store` and the application itself is in a state `value` with `Stores store value`. The application
chooses `Stores`. Both invariants hold across a crash of a node, and for all nodes that share the
database and the two records.

The rules are those of `Wandler/Kv/App.lean`, for the actions of the application itself
(`CallAction.own`), and are read in the same way:

* `App.wp_commitOwnTxn`, for `Commit`: a transaction is one action, taken at the step at which the
  database commits it (`CommitsOwn`). If `Commit` fails, the action has the result `refused` and
  the state stays. If `Commit` does not know, the transaction is in doubt: the invariant keeps what
  is left of the request, and the proof has nothing left to answer the request with.
* `App.wp_getOwnTxn`, for `Get`.
* `App.refuseOwn`: an action that the server refuses without asking the database.
* `App.settleOwn`: the database commits transactions in doubt, and the model takes their actions.

The rules for the calls are those of `Wandler/Dial/App.lean`, unchanged. Between two transactions a
handler may start a call, send, receive and finish it: the two invariants are apart, and each rule
opens only what it needs.
-/
module

public import Wandler.Dial.App
public import Wandler.Kv.App

@[expose] public section

noncomputable section

namespace Wandler

open Perennial Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

theorem callN_sub_kv : (↑callN : CoPset) ⊆ ⊤ ∖ ↑kvN := by
  unfold callN kvN; solve_ndisj

theorem appN_sub_kv_call : (↑appN : CoPset) ⊆ (⊤ ∖ ↑kvN) ∖ ↑callN := by
  unfold appN kvN callN; solve_ndisj

section app
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt kvExt] [HasExt dialExt]
variable [go_gctx : GoGlobalContext] [go.IntoValInj GoString] [go.IntoValInj w64]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable {State Action Result : Type} [Pos.Countable State] [Pos.Countable Result]
variable (initial : State) (step : State → Action → Result → State → Prop)
  (procedure : Request → Procedure (CallAction Action) (CallResult Result))
variable (names : CallNames)

/-! ## The invariant -/

/-- If the database commits `txn`, the application itself takes `action` with the result `result`:
where `Stores` holds and the transaction finds what it read, the application can take the action,
and `Stores` holds of what the transaction has written and the state after the action. -/
def CommitsOwn (Stores : KvStore → State → Prop) (txn : KvTxn) (action : Action)
    (result : Result) : Prop :=
  ∀ (store : KvStore) (value : State), Stores store value → txn.Current store →
    ∃ valueAfter : State,
      step value action result valueAfter ∧ Stores (txn.apply store) valueAfter

/-- What the invariant keeps of a transaction in doubt: some request has an action of the
application itself left that the model takes if the database commits the transaction. -/
def ownInDoubt (Stores : KvStore → State → Prop)
    (environment : WithCalls State → WithCalls State → Prop) (txn : KvTxn) : IProp GF :=
  iprop(∃ (requestId : ReqId) (action : Action)
      (next : CallResult Result → Procedure (CallAction Action) (CallResult Result))
      (result : Result),
    (App.withCalls initial step procedure environment).remaining names.app requestId
      (.perform (.own action) next) ∗
    ⌜CommitsOwn step Stores txn action result⌝)

/-- What the invariant of the database holds: the database is `db`, the application itself is in
the state `value`, `Stores` holds of what the database holds and `value`, and each transaction in
doubt has its action left. -/
def ownStored (Stores : KvStore → State → Prop)
    (environment : WithCalls State → WithCalls State → Prop) : IProp GF :=
  iprop(∃ (db : KvDb) (value : State),
    kvDb db ∗ ownState names value ∗ ⌜Stores db.store value⌝ ∗
    [∗list] txn ∈ db.inDoubt, ownInDoubt initial step procedure names Stores environment txn)

omit [GooseSemantics] [HasExt tcpExt] [HasExt kvExt] [HasExt dialExt] go_gctx
  [go.IntoValInj GoString] [go.IntoValInj w64] [Pos.Countable State] in
theorem ownInDoubt_iff (Stores : KvStore → State → Prop)
    (environment : WithCalls State → WithCalls State → Prop) (txn : KvTxn) :
    ownInDoubt (GF := GF) initial step procedure names Stores environment txn ⊣⊢
      iprop(∃ (requestId : ReqId) (action : Action)
          (next : CallResult Result → Procedure (CallAction Action) (CallResult Result))
          (result : Result),
        (App.withCalls initial step procedure environment).remaining names.app requestId
          (.perform (.own action) next) ∗
        ⌜CommitsOwn step Stores txn action result⌝) := .rfl

instance ownInDoubt_timeless (Stores : KvStore → State → Prop)
    (environment : WithCalls State → WithCalls State → Prop) (txn : KvTxn) :
    Timeless (ownInDoubt (GF := GF) initial step procedure names Stores environment txn) := by
  unfold ownInDoubt App.remaining; infer_instance

instance ownStored_timeless (Stores : KvStore → State → Prop)
    (environment : WithCalls State → WithCalls State → Prop) :
    Timeless (ownStored (GF := GF) initial step procedure names Stores environment) := by
  unfold ownStored ownState; infer_instance

/-- The state of the application itself is in the database: at any moment, `Stores` holds of what
the database holds and the state of the application itself. -/
def ownInDatabase (Stores : KvStore → State → Prop)
    (environment : WithCalls State → WithCalls State → Prop := fun _ _ => False) : IProp GF :=
  inv kvN (ownStored initial step procedure names Stores environment)

instance ownInDatabase_persistent (Stores : KvStore → State → Prop)
    (environment : WithCalls State → WithCalls State → Prop) :
    Persistent (ownInDatabase (GF := GF) initial step procedure names Stores environment) := by
  unfold ownInDatabase; infer_instance

omit [HasExt tcpExt] [HasExt dialExt] [go.IntoValInj GoString] [go.IntoValInj w64] in
/-- When the nodes first start, the database holds `store`, no transaction is in doubt, and the
application itself is in its initial state. -/
theorem ownInDatabase_alloc (Stores : KvStore → State → Prop)
    (environment : WithCalls State → WithCalls State → Prop) (store : KvStore)
    (stores : Stores store initial) :
    ⊢ kvDb (GF := GF) { store := store } -∗ ownState names initial ={⊤}=∗
      ownInDatabase initial step procedure names Stores environment := by
  iintro Hs Hown
  unfold ownInDatabase
  iapply inv_alloc kvN ⊤ (ownStored (GF := GF) initial step procedure names Stores environment)
    $$ [Hs Hown]
  inext
  unfold ownStored
  iexists { store := store }, initial
  iframe Hs Hown
  isplitl []
  · ipureintro; exact stores
  · iapply BigSepL.bigSepL_nil.2
    itrivial

/-! ## Actions -/

variable {initial step procedure}
variable {environment : WithCalls State → WithCalls State → Prop}

omit [HasExt kvExt] [go.IntoValInj GoString] [go.IntoValInj w64] in
/-- `App.commitOwn`, while other invariants are open. -/
theorem App.commitOwnIn {mask : CoPset} (maskHasCalls : ↑callN ⊆ mask)
    (maskHasApp : ↑appN ⊆ mask ∖ ↑callN) (requestId : ReqId) (action : Action)
    (next : CallResult Result → Procedure (CallAction Action) (CallResult Result))
    (stateBefore stateAfter : State) (result : Result)
    (allowed : step stateBefore action result stateAfter) :
    ⊢ callsInv (GF := GF) State names -∗
      (App.withCalls initial step procedure environment).isApp names.app -∗
      ownState names stateBefore -∗
      (App.withCalls initial step procedure environment).remaining names.app requestId
        (.perform (.own action) next) ={mask}=∗
      ownState names stateAfter ∗
      (App.withCalls initial step procedure environment).remaining names.app requestId
        (next (.own result)) := by
  iintro #Hcalls #Happ Hown Hleft
  unfold callsInv
  imod inv_acc (E := mask) (N := callN) maskHasCalls $$ Hcalls with ⟨>Hbody, Hclose⟩
  unfold callsBody ownState
  icases Hbody with ⟨%value, %calls, %dialed, %unfinished, Hdial, Hstate, Hown', HM, %agree⟩
  icases ghostVar_agree _ _ _ _ _ $$ Hown Hown' with %same
  subst same
  imod ghostVar_update_halves stateAfter _ _ _ $$ Hown Hown' with ⟨Hown, Hown'⟩
  imod (App.withCalls initial step procedure environment).commit names.app maskHasApp requestId
    (.own action) next ⟨stateBefore, calls⟩ ⟨stateAfter, calls⟩ (.own result) (.own allowed)
    $$ Happ [Hstate] Hleft with ⟨Hstate, Hleft⟩
  · unfold App.modelState; iexact Hstate
  imod Hclose $$ [Hdial Hstate Hown' HM] with -
  · inext
    iexists stateAfter, calls, dialed, unfinished
    unfold App.modelState
    iframe Hdial Hstate Hown' HM
    ipureintro; exact agree
  imodintro
  iframe Hown Hleft

omit [HasExt kvExt] [go.IntoValInj GoString] [go.IntoValInj w64] in
/-- The database commits transactions in doubt: the model takes their actions. -/
theorem App.settleOwn (Stores : KvStore → State → Prop) {mask : CoPset}
    (maskHasCalls : ↑callN ⊆ mask) (maskHasApp : ↑appN ⊆ mask ∖ ↑callN) {db db' : KvDb}
    (settles : db.Settles db') (value : State) (stores : Stores db.store value) :
    ⊢ callsInv (GF := GF) State names -∗
      (App.withCalls initial step procedure environment).isApp names.app -∗
      ownState names value -∗
      ([∗list] txn ∈ db.inDoubt,
        ownInDoubt initial step procedure names Stores environment txn) ={mask}=∗
      ∃ value' : State, ownState names value' ∗ ⌜Stores db'.store value'⌝ ∗
        [∗list] txn ∈ db'.inDoubt, ownInDoubt initial step procedure names Stores environment txn
          := by
  induction settles generalizing value with
  | none db =>
    iintro - - Hown Hdoubt
    imodintro
    iexists value
    iframe Hown Hdoubt
    ipureintro; exact stores
  | @commit store before after txn db' current _ ih =>
    iintro #Hcalls #Happ Hown Hdoubt
    icases BigSepL.bigSepL_append.1 $$ Hdoubt with ⟨Hbefore, Hrest⟩
    icases BigSepL.bigSepL_cons.1 $$ Hrest with ⟨Htxn, Hafter⟩
    icases (ownInDoubt_iff initial step procedure names Stores environment txn).mp $$ Htxn
      with ⟨%requestId, %action, %next, %result, Hleft, %commits⟩
    obtain ⟨valueAfter, allowed, storesAfter⟩ := commits store value stores current
    imod App.commitOwnIn names maskHasCalls maskHasApp requestId action next value valueAfter
      result allowed $$ Hcalls Happ Hown Hleft with ⟨Hown, -⟩
    iapply ih valueAfter storesAfter $$ Hcalls Happ Hown [Hbefore Hafter]
    iapply BigSepL.bigSepL_append.2
    iframe Hbefore Hafter

omit [go.IntoValInj GoString] [go.IntoValInj w64] in
/-- An action of the application itself that the server refuses without asking the database: the
model takes it with the result `refused`, and stays as it is. -/
theorem App.refuseOwn (Stores : KvStore → State → Prop) (requestId : ReqId) (action : Action)
    (next : CallResult Result → Procedure (CallAction Action) (CallResult Result))
    (refused : Result) (refuses : ∀ value : State, step value action refused value) :
    ⊢ ownInDatabase (GF := GF) initial step procedure names Stores environment -∗
      callsInv State names -∗
      (App.withCalls initial step procedure environment).isApp names.app -∗
      (App.withCalls initial step procedure environment).remaining names.app requestId
        (.perform (.own action) next) ={⊤}=∗
      (App.withCalls initial step procedure environment).remaining names.app requestId
        (next (.own refused)) := by
  iintro #Hdb #Hcalls #Happ Hleft
  unfold ownInDatabase
  imod inv_acc (E := ⊤) (N := kvN) (fun _ _ => CoPset.mem_full) $$ Hdb with ⟨>Hstored, Hclose⟩
  unfold ownStored
  icases Hstored with ⟨%db, %value, Hs, Hown, %stores, Hdoubt⟩
  imod App.commitOwnIn names callN_sub_kv appN_sub_kv_call requestId action next value value
    refused (refuses value) $$ Hcalls Happ Hown Hleft with ⟨Hown, Hleft⟩
  imod Hclose $$ [Hs Hown Hdoubt] with -
  · inext
    iexists db, value
    iframe Hs Hown Hdoubt
    ipureintro; exact stores
  imodintro
  iexact Hleft

/-- `Get` in a transaction of the application. What it saw is some value: the rule for `Commit`
says what follows from it. -/
theorem App.wp_getOwnTxn (Stores : KvStore → State → Prop) (t : w64) (table key : GoString)
    (txn : KvTxn) (Φ : val → IProp GF) :
    ⊢ ownInDatabase initial step procedure names Stores environment -∗ callsInv State names -∗
      (App.withCalls initial step procedure environment).isApp names.app -∗ kvTxn t txn -∗
      (∀ seen : Option (Option GoString), kvTxn t (txn.read (table, key) seen) -∗
        Φ (PairV #(seen.join.getD (go!"")) #seen.join.isSome)) -∗
      WP (ExternalOp kvExt.name "Get" (Val (PairV (PairV #t #table) #key))) {{ Φ }} := by
  iintro #Hdb #Hcalls #Happ Ht HΦ
  iapply wp_kvGet t table key txn $$ Ht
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
  iintro %db' %seen ⟨-, Hs, %effect⟩
  have settles : db.Settles db' := by
    rcases effect with ⟨-, rfl⟩ | ⟨settles, -⟩
    · exact .none db'
    · exact settles
  imod Hmask
  imod App.settleOwn names Stores callN_sub_kv appN_sub_kv_call settles value stores
    $$ Hcalls Happ Hown Hdoubt with ⟨%value', Hown, %stores', Hdoubt⟩
  imod Hclose $$ [Hs Hown Hdoubt] with -
  · inext
    iexists db', value'
    iframe Hs Hown Hdoubt
    ipureintro; exact stores'
  imodintro
  iintro Ht
  iapply HΦ $$ Ht

/-- `list` in a transaction of the application, as `Get`. The Go function `List` has the rule that
programs use (`wp_ListOwn`). -/
theorem App.wp_listOwnTxn (Stores : KvStore → State → Prop) (t : w64) (table after : GoString)
    (limit : w64) (txn : KvTxn) (Φ : val → IProp GF) :
    ⊢ ownInDatabase initial step procedure names Stores environment -∗ callsInv State names -∗
      (App.withCalls initial step procedure environment).isApp names.app -∗ kvTxn t txn -∗
      (∀ seen : Option (List KvRow), ⌜(seen.getD []).length ≤ limit.toNat⌝ -∗
        kvTxn t (txn.list ⟨table, after, limit.toNat⟩ seen) -∗
        Φ #(W64 (seen.getD []).length)) -∗
      WP (ExternalOp kvExt.name "list"
        (Val (PairV (PairV (PairV #t #table) #after) #limit))) {{ Φ }} := by
  iintro #Hdb #Hcalls #Happ Ht HΦ
  iapply wp_kvList t table after limit txn $$ Ht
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
  imod App.settleOwn names Stores callN_sub_kv appN_sub_kv_call settles value stores
    $$ Hcalls Happ Hown Hdoubt with ⟨%value', Hown, %stores', Hdoubt⟩
  imod Hclose $$ [Hs Hown Hdoubt] with -
  · inext
    iexists db', value'
    iframe Hs Hown Hdoubt
    ipureintro; exact stores'
  imodintro
  iintro Ht
  iapply HΦ $$ %seen %fits Ht

/-- A transaction as one action of the application itself. -/
theorem App.wp_commitOwnTxn (Stores : KvStore → State → Prop) (requestId : ReqId)
    (action : Action)
    (next : CallResult Result → Procedure (CallAction Action) (CallResult Result))
    (t : w64) (txn : KvTxn) (result refused : Result)
    (commits : CommitsOwn step Stores txn action result)
    (refuses : ∀ value : State, step value action refused value)
    (Φ : val → IProp GF) :
    ⊢ ownInDatabase initial step procedure names Stores environment -∗ callsInv State names -∗
      (App.withCalls initial step procedure environment).isApp names.app -∗ kvTxn t txn -∗
      (App.withCalls initial step procedure environment).remaining names.app requestId
        (.perform (.own action) next) -∗
      (((App.withCalls initial step procedure environment).remaining names.app requestId
            (next (.own result)) -∗ Φ #kvCommitted) ∧
       ((App.withCalls initial step procedure environment).remaining names.app requestId
            (next (.own refused)) -∗ Φ #kvFailed) ∧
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
    imod App.commitOwnIn names callN_sub_kv appN_sub_kv_call requestId action next value value
      refused (refuses value) $$ Hcalls Happ Hown Hleft with ⟨Hown, Hleft⟩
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

end app

end Wandler
