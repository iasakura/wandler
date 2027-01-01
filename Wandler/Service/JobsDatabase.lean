/-
Applications with jobs that keep their own state in the database.

`Wandler/Service/Database.lean` is for a model of requests: the state of the application itself is
in an invariant with the database, and a transaction is one action of a request. Here the model has
jobs too (`App.withJobs`), and whoever commits a transaction is a request or a job (`Actor`):
`actorLeft … actor left` is `App.remaining` for a request and `jobLeft` for a job.

The invariant of the jobs (`jobsInv`) holds the state of the application itself, so the database
is kept there: `jobsInDatabase … names Stores` is `jobsInv` with `keptInDatabase`, which says that
the database holds a `store` with `Stores store value`. The rules are the four of
`Wandler/Service/Database.lean`, read in the same way, for any actor:

* `App.wp_commitTxnAs`, for `Commit`;
* `App.wp_getTxnAs`, for `Get`;
* `App.refuseAs`;
* `App.settleAs`.

A transaction in doubt keeps what is left of its actor, a request or a job.
-/
module

public import Wandler.App.JobFacts
public import Wandler.Service.Database
public import Wandler.Service.Jobs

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
variable (initial : State) (step : State → Action → Result → State → Prop)
  (procedure : Request → Procedure (CallAction Action) (CallResult Result))
  (work : Job → Procedure (CallAction Action) (CallResult Result))
variable (names : JobNames)

/-! ## The invariant -/

/-- `left` is left to do for `actor`. -/
def actorLeft (actor : Actor) (left : Procedure (CallAction Action) (CallResult Result)) :
    IProp GF :=
  match actor with
  | .request requestId =>
    (App.withJobs initial step procedure work).remaining names.calls.app requestId left
  | .job number => jobLeft work names number left

instance actorLeft_timeless (actor : Actor)
    (left : Procedure (CallAction Action) (CallResult Result)) :
    Timeless (actorLeft (GF := GF) initial step procedure work names actor left) := by
  cases actor <;> unfold actorLeft
  · unfold App.remaining; infer_instance
  · unfold jobLeft; infer_instance

/-- What the invariant keeps of a transaction in doubt: a request or a job has an action of the
application itself left that the model takes if the database commits the transaction. -/
def actorInDoubt (Stores : KvStore → State → Prop) (txn : KvTxn) : IProp GF :=
  iprop(∃ (actor : Actor) (action : Action)
      (next : CallResult Result → Procedure (CallAction Action) (CallResult Result))
      (result : Result),
    actorLeft initial step procedure work names actor (.perform (.own action) next) ∗
    ⌜CommitsOwn step Stores txn action result⌝)

omit [GooseSemantics] [HasExt tcpExt] [HasExt kvExt] [HasExt dialExt] go_gctx
  [go.IntoValInj GoString] [go.IntoValInj w64] [Pos.Countable State] in
theorem actorInDoubt_iff (Stores : KvStore → State → Prop) (txn : KvTxn) :
    actorInDoubt (GF := GF) initial step procedure work names Stores txn ⊣⊢
      iprop(∃ (actor : Actor) (action : Action)
          (next : CallResult Result → Procedure (CallAction Action) (CallResult Result))
          (result : Result),
        actorLeft initial step procedure work names actor (.perform (.own action) next) ∗
        ⌜CommitsOwn step Stores txn action result⌝) := .rfl

instance actorInDoubt_timeless (Stores : KvStore → State → Prop) (txn : KvTxn) :
    Timeless (actorInDoubt (GF := GF) initial step procedure work names Stores txn) := by
  unfold actorInDoubt; infer_instance

/-- What the application keeps with its own state `value`: the database is some `db`, `Stores`
holds of what the database holds and `value`, and each transaction in doubt has its action
left. -/
def keptInDatabase (Stores : KvStore → State → Prop) (value : State) : IProp GF :=
  iprop(∃ db : KvDb, kvDb db ∗ ⌜Stores db.store value⌝ ∗
    [∗list] txn ∈ db.inDoubt, actorInDoubt initial step procedure work names Stores txn)

instance keptInDatabase_timeless (Stores : KvStore → State → Prop) (value : State) :
    Timeless (keptInDatabase (GF := GF) initial step procedure work names Stores value) := by
  unfold keptInDatabase; infer_instance

/-- The state of the application itself is in the database, and the jobs that were started are
known: `jobsInv`, where what the application keeps with its own state is the database. -/
def jobsInDatabase (Stores : KvStore → State → Prop) : IProp GF :=
  jobsInv Job Result names (keptInDatabase initial step procedure work names Stores)

instance jobsInDatabase_persistent (Stores : KvStore → State → Prop) :
    Persistent (jobsInDatabase (GF := GF) initial step procedure work names Stores) := by
  unfold jobsInDatabase; infer_instance

/-! ## Actions -/

variable {initial step procedure work}

omit [HasExt kvExt] [go.IntoValInj GoString] [go.IntoValInj w64] in
/-- An action of the application itself, of a request or of a job, while the invariant of the jobs
is open: whoever uses it has the parts of that invariant, and gets them back for the state after
the action. -/
theorem App.actOwn {mask : CoPset} (maskHasCalls : ↑callN ⊆ mask)
    (maskHasApp : ↑appN ⊆ mask ∖ ↑callN) (actor : Actor) (action : Action)
    (next : CallResult Result → Procedure (CallAction Action) (CallResult Result))
    (value valueAfter : State) (result : Result)
    (allowed : step value action result valueAfter)
    (jobs : List (Job × List (CallResult Result)))
    (known : GMap Nat (Job × List (CallResult Result)))
    (same : ∀ number : Nat, known.lookup number = jobs[number]?) :
    ⊢ callsInv (GF := GF) (WithJobs State Job (CallResult Result)) names.calls -∗
      (App.withJobs initial step procedure work).isApp names.calls.app -∗
      ownState names.calls (⟨value, jobs⟩ : WithJobs State Job (CallResult Result)) -∗
      ghostMapAuth names.jobs 1 known -∗
      actorLeft initial step procedure work names actor (.perform (.own action) next) ={mask}=∗
      ∃ (jobsAfter : List (Job × List (CallResult Result)))
          (knownAfter : GMap Nat (Job × List (CallResult Result))),
        ⌜∀ number : Nat, knownAfter.lookup number = jobsAfter[number]?⌝ ∗
        ownState names.calls (⟨valueAfter, jobsAfter⟩ : WithJobs State Job (CallResult Result)) ∗
        ghostMapAuth names.jobs 1 knownAfter ∗
        actorLeft initial step procedure work names actor (next (.own result)) := by
  iintro #Hcalls #Happ Hown HM Hleft
  cases actor with
  | request requestId =>
    unfold actorLeft
    imod App.commitOwnIn names.calls maskHasCalls maskHasApp requestId action next
      (⟨value, jobs⟩ : WithJobs State Job (CallResult Result)) ⟨valueAfter, jobs⟩ result
      ⟨allowed, rfl⟩ $$ Hcalls Happ Hown Hleft with ⟨Hown, Hleft⟩
    imodintro
    iexists jobs, known
    iframe Hown HM Hleft
    ipureintro; exact same
  | job number =>
    unfold actorLeft jobLeft
    icases Hleft with ⟨%job, %results, Hjob, %isLeft⟩
    unfold callsInv
    imod inv_acc (E := mask) (N := callN) maskHasCalls $$ Hcalls with ⟨>Hmade, Hcloses⟩
    unfold callsBody ownState
    icases Hmade with ⟨%own, %calls, %dialed, %unfinished, Hdial, Hstate, Hown', HU, %agree⟩
    icases ghostVar_agree _ _ _ _ _ $$ Hown Hown' with %isOwn
    subst isOwn
    icases Perennial.ghost_map_lookup $$ HM Hjob with %here
    rw [same] at here
    imod ghostVar_update_halves
      (⟨valueAfter, jobs.set number (job, results ++ [.own result])⟩ :
        WithJobs State Job (CallResult Result)) _ _ _ $$ Hown Hown' with ⟨Hown, Hown'⟩
    imod (App.withJobs initial step procedure work).commitEnvironment names.calls.app maskHasApp
      ⟨⟨value, jobs⟩, calls⟩
      ⟨⟨valueAfter, jobs.set number (job, results ++ [.own result])⟩, calls⟩
      (.acts here isLeft (.own allowed)) $$ Happ [Hstate] with Hstate
    · unfold App.modelState; iexact Hstate
    imod Perennial.ghost_map_update
      ((job, results ++ [.own result]) : Job × List (CallResult Result))
      $$ HM Hjob with ⟨HM, Hjob⟩
    imod Hcloses $$ [Hdial Hstate Hown' HU] with -
    · inext
      iexists ⟨valueAfter, jobs.set number (job, results ++ [.own result])⟩, calls, dialed,
        unfinished
      unfold App.modelState
      iframe Hdial Hstate Hown' HU
      ipureintro; exact agree
    imodintro
    iexists jobs.set number (job, results ++ [.own result]),
      known.insert number (job, results ++ [.own result])
    iframe Hown HM
    isplitr
    · ipureintro; exact known_set same here _
    iexists job, results ++ [.own result]
    iframe Hjob
    ipureintro; exact Procedure.after_snoc (.own result) isLeft

omit [HasExt kvExt] [go.IntoValInj GoString] [go.IntoValInj w64] in
/-- The database commits transactions in doubt: the model takes their actions. -/
theorem App.settleAs (Stores : KvStore → State → Prop) {mask : CoPset}
    (maskHasCalls : ↑callN ⊆ mask) (maskHasApp : ↑appN ⊆ mask ∖ ↑callN) {db db' : KvDb}
    (settles : db.Settles db') (value : State) (stores : Stores db.store value)
    (jobs : List (Job × List (CallResult Result)))
    (known : GMap Nat (Job × List (CallResult Result)))
    (same : ∀ number : Nat, known.lookup number = jobs[number]?) :
    ⊢ callsInv (GF := GF) (WithJobs State Job (CallResult Result)) names.calls -∗
      (App.withJobs initial step procedure work).isApp names.calls.app -∗
      ownState names.calls (⟨value, jobs⟩ : WithJobs State Job (CallResult Result)) -∗
      ghostMapAuth names.jobs 1 known -∗
      ([∗list] txn ∈ db.inDoubt,
        actorInDoubt initial step procedure work names Stores txn) ={mask}=∗
      ∃ (valueAfter : State) (jobsAfter : List (Job × List (CallResult Result)))
          (knownAfter : GMap Nat (Job × List (CallResult Result))),
        ⌜Stores db'.store valueAfter ∧
          ∀ number : Nat, knownAfter.lookup number = jobsAfter[number]?⌝ ∗
        ownState names.calls (⟨valueAfter, jobsAfter⟩ : WithJobs State Job (CallResult Result)) ∗
        ghostMapAuth names.jobs 1 knownAfter ∗
        [∗list] txn ∈ db'.inDoubt, actorInDoubt initial step procedure work names Stores txn := by
  induction settles generalizing value jobs known with
  | none db =>
    iintro - - Hown HM Hdoubt
    imodintro
    iexists value, jobs, known
    iframe Hown HM Hdoubt
    ipureintro; exact ⟨stores, same⟩
  | @commit store before after txn db' current _ ih =>
    iintro #Hcalls #Happ Hown HM Hdoubt
    icases BigSepL.bigSepL_append.1 $$ Hdoubt with ⟨Hbefore, Hrest⟩
    icases BigSepL.bigSepL_cons.1 $$ Hrest with ⟨Htxn, Hafter⟩
    icases (actorInDoubt_iff initial step procedure work names Stores txn).mp $$ Htxn
      with ⟨%actor, %action, %next, %result, Hleft, %commits⟩
    obtain ⟨valueAfter, allowed, storesAfter⟩ := commits store value stores current
    imod App.actOwn names maskHasCalls maskHasApp actor action next value valueAfter result
      allowed jobs known same $$ Hcalls Happ Hown HM Hleft
      with ⟨%jobsAfter, %knownAfter, %sameAfter, Hown, HM, -⟩
    iapply ih valueAfter storesAfter jobsAfter knownAfter sameAfter $$ Hcalls Happ Hown HM
      [Hbefore Hafter]
    iapply BigSepL.bigSepL_append.2
    iframe Hbefore Hafter

omit [go.IntoValInj GoString] [go.IntoValInj w64] in
/-- An action of the application itself that the server refuses without asking the database: the
model takes it with the result `refused`, and stays as it is. -/
theorem App.refuseAs (Stores : KvStore → State → Prop) (actor : Actor) (action : Action)
    (next : CallResult Result → Procedure (CallAction Action) (CallResult Result))
    (refused : Result) (refuses : ∀ value : State, step value action refused value) :
    ⊢ jobsInDatabase (GF := GF) initial step procedure work names Stores -∗
      callsInv (WithJobs State Job (CallResult Result)) names.calls -∗
      (App.withJobs initial step procedure work).isApp names.calls.app -∗
      actorLeft initial step procedure work names actor (.perform (.own action) next) ={⊤}=∗
      actorLeft initial step procedure work names actor (next (.own refused)) := by
  iintro #Hdb #Hcalls #Happ Hleft
  unfold jobsInDatabase jobsInv
  imod inv_acc (E := ⊤) (N := jobsN) (fun _ _ => CoPset.mem_full) $$ Hdb with ⟨>Hbody, Hclose⟩
  unfold jobsBody
  icases Hbody with ⟨%value, %jobs, %known, Hown, HM, %same, Hkeeps⟩
  imod App.actOwn names callN_sub_jobs appN_sub_jobs_call actor action next value value refused
    (refuses value) jobs known same $$ Hcalls Happ Hown HM Hleft
    with ⟨%jobsAfter, %knownAfter, %sameAfter, Hown, HM, Hleft⟩
  imod Hclose $$ [Hown HM Hkeeps] with -
  · inext
    iexists value, jobsAfter, knownAfter
    iframe Hown HM Hkeeps
    ipureintro; exact sameAfter
  imodintro
  iexact Hleft

/-- `Get` in a transaction of the application. What it saw is some value: the rule for `Commit`
says what follows from it. -/
theorem App.wp_getTxnAs (Stores : KvStore → State → Prop) (t : w64) (table key : GoString)
    (txn : KvTxn) (Φ : val → IProp GF) :
    ⊢ jobsInDatabase initial step procedure work names Stores -∗
      callsInv (WithJobs State Job (CallResult Result)) names.calls -∗
      (App.withJobs initial step procedure work).isApp names.calls.app -∗ kvTxn t txn -∗
      (∀ seen : Option (Option GoString), kvTxn t (txn.read (table, key) seen) -∗
        Φ (PairV #(seen.join.getD (go!"")) #seen.join.isSome)) -∗
      WP (ExternalOp kvExt.name "Get" (Val (PairV (PairV #t #table) #key))) {{ Φ }} := by
  iintro #Hdb #Hcalls #Happ Ht HΦ
  iapply wp_kvGet t table key txn $$ Ht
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
  iintro %db' %seen ⟨-, Hs, %effect⟩
  have settles : db.Settles db' := by
    rcases effect with ⟨-, rfl⟩ | ⟨settles, -⟩
    · exact .none db'
    · exact settles
  imod Hmask
  imod App.settleAs names Stores callN_sub_jobs appN_sub_jobs_call settles value stores jobs
    known same $$ Hcalls Happ Hown HM Hdoubt
    with ⟨%valueAfter, %jobsAfter, %knownAfter, %after, Hown, HM, Hdoubt⟩
  imod Hclose $$ [Hs Hown HM Hdoubt] with -
  · inext
    iexists valueAfter, jobsAfter, knownAfter
    iframe Hown HM
    isplitr
    · ipureintro; exact after.2
    iexists db'
    iframe Hs Hdoubt
    ipureintro; exact after.1
  imodintro
  iintro Ht
  iapply HΦ $$ Ht

/-- `list` in a transaction of the application, as `Get`. The Go function `List` has the rule that
programs use (`wp_ListAs`). -/
theorem App.wp_listTxnAs (Stores : KvStore → State → Prop) (t : w64) (table after : GoString)
    (limit : w64) (txn : KvTxn) (Φ : val → IProp GF) :
    ⊢ jobsInDatabase initial step procedure work names Stores -∗
      callsInv (WithJobs State Job (CallResult Result)) names.calls -∗
      (App.withJobs initial step procedure work).isApp names.calls.app -∗ kvTxn t txn -∗
      (∀ seen : Option (List KvRow), ⌜(seen.getD []).length ≤ limit.toNat⌝ -∗
        kvTxn t (txn.list ⟨table, after, limit.toNat⟩ seen) -∗
        Φ #(W64 (seen.getD []).length)) -∗
      WP (ExternalOp kvExt.name "list"
        (Val (PairV (PairV (PairV #t #table) #after) #limit))) {{ Φ }} := by
  iintro #Hdb #Hcalls #Happ Ht HΦ
  iapply wp_kvList t table after limit txn $$ Ht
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
  imod App.settleAs names Stores callN_sub_jobs appN_sub_jobs_call settles value stores jobs
    known same $$ Hcalls Happ Hown HM Hdoubt
    with ⟨%valueAfter, %jobsAfter, %knownAfter, %after, Hown, HM, Hdoubt⟩
  imod Hclose $$ [Hs Hown HM Hdoubt] with -
  · inext
    iexists valueAfter, jobsAfter, knownAfter
    iframe Hown HM
    isplitr
    · ipureintro; exact after.2
    iexists db'
    iframe Hs Hdoubt
    ipureintro; exact after.1
  imodintro
  iintro Ht
  iapply HΦ $$ %seen %fits Ht

/-- A transaction as one action of the application itself, of a request or of a job. -/
theorem App.wp_commitTxnAs (Stores : KvStore → State → Prop) (actor : Actor)
    (action : Action)
    (next : CallResult Result → Procedure (CallAction Action) (CallResult Result))
    (t : w64) (txn : KvTxn) (result refused : Result)
    (commits : CommitsOwn step Stores txn action result)
    (refuses : ∀ value : State, step value action refused value)
    (Φ : val → IProp GF) :
    ⊢ jobsInDatabase initial step procedure work names Stores -∗
      callsInv (WithJobs State Job (CallResult Result)) names.calls -∗
      (App.withJobs initial step procedure work).isApp names.calls.app -∗ kvTxn t txn -∗
      actorLeft initial step procedure work names actor (.perform (.own action) next) -∗
      ((actorLeft initial step procedure work names actor (next (.own result)) -∗
          Φ #kvCommitted) ∧
       (actorLeft initial step procedure work names actor (next (.own refused)) -∗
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
    imod App.actOwn names callN_sub_jobs appN_sub_jobs_call actor action next value value
      refused (refuses value) jobs known same $$ Hcalls Happ Hown HM Hleft
      with ⟨%jobsAfter, %knownAfter, %sameAfter, Hown, HM, Hleft⟩
    imod Hclose $$ [Hs Hown HM Hdoubt] with -
    · inext
      iexists value, jobsAfter, knownAfter
      iframe Hown HM
      isplitr
      · ipureintro; exact sameAfter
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

end jobs

end Wandler
