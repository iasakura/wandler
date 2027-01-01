/-
Views (`Wandler/Proof/KvView.lean`) in applications with jobs that keep their own state in the
database (`Wandler/Service/JobsDatabase.lean`).

`wp_BeginViewAs` is the rule for `BeginView`: it takes an action of the application itself, of a
request or of a job, which does not change the state. `App.wp_beginViewAs` is the rule for the
operation of the database behind it.
-/
module

public import Wandler.Proof.KvView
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

/-- What is left after the view that sees `sees` has begun: if `resultOf` has a result for it, the
action has been taken, with this result. -/
def leftInView (resultOf : KvStore → Option Result) (sees : Option KvStore) (action : Action)
    (next : CallResult Result → Procedure (CallAction Action) (CallResult Result)) :
    Procedure (CallAction Action) (CallResult Result) :=
  match sees.bind resultOf with
  | some result => next (.own result)
  | none => .perform (.own action) next

omit [Pos.Countable Result] in
theorem leftInView_some {resultOf : KvStore → Option Result} {sees : Option KvStore}
    {result : Result} (isResult : sees.bind resultOf = some result) (action : Action)
    (next : CallResult Result → Procedure (CallAction Action) (CallResult Result)) :
    leftInView resultOf sees action next = next (.own result) := by
  unfold leftInView; rw [isResult]

omit [Pos.Countable Result] in
theorem leftInView_none {resultOf : KvStore → Option Result} {sees : Option KvStore}
    (noResult : sees.bind resultOf = none) (action : Action)
    (next : CallResult Result → Procedure (CallAction Action) (CallResult Result)) :
    leftInView resultOf sees action next = .perform (.own action) next := by
  unfold leftInView; rw [noResult]

/-- A view as one action of the application itself, of a request or of a job, which does not change
the state. The action is taken when the view begins. -/
theorem App.wp_beginViewAs (names : JobNames) (Stores : KvStore → State → Prop) (actor : Actor)
    (action : Action)
    (next : CallResult Result → Procedure (CallAction Action) (CallResult Result))
    (resultOf : KvStore → Option Result)
    (isResult : ∀ (store : KvStore) (value : State) (result : Result), Stores store value →
      resultOf store = some result → step value action result value)
    (Φ : val → IProp GF) :
    ⊢ jobsInDatabase initial step procedure work names Stores -∗
      callsInv (WithJobs State Job (CallResult Result)) names.calls -∗
      (App.withJobs initial step procedure work).isApp names.calls.app -∗
      actorLeft initial step procedure work names actor (.perform (.own action) next) -∗
      (∀ (n : w64) (sees : Option KvStore), kvView n { sees } -∗
        ⌜∀ store, sees = some store → ∃ value, Stores store value⌝ -∗
        actorLeft initial step procedure work names actor (leftInView resultOf sees action next) -∗
        Φ #n) -∗
      WP (ExternalOp kvExt.name "beginView" (Val #())) {{ Φ }} := by
  iintro #Hdb #Hcalls #Happ Hleft HΦ
  iapply wp_kvBeginView $$ []
  · itrivial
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
  iintro %db' %sees ⟨-, Hs, %effect⟩
  have settles : db.Settles db' := by
    rcases effect with ⟨-, rfl⟩ | ⟨settles, -⟩
    · exact .none db'
    · exact settles
  imod Hmask
  imod App.settleAs names Stores callN_sub_jobs appN_sub_jobs_call settles value stores jobs
    known same $$ Hcalls Happ Hown HM Hdoubt
    with ⟨%valueAfter, %jobsSettled, %knownSettled, %settled, Hown, HM, Hdoubt⟩
  have seen : ∀ store, sees = some store → ∃ value, Stores store value := by
    rintro store rfl
    rcases effect with ⟨none, -⟩ | ⟨-, same⟩
    · cases none
    · cases same; exact ⟨valueAfter, settled.1⟩
  unfold leftInView
  cases found : sees.bind resultOf with
  | none =>
    imod Hclose $$ [Hs Hown HM Hdoubt] with -
    · inext
      iexists valueAfter, jobsSettled, knownSettled
      iframe Hown HM
      isplitr
      · ipureintro; exact settled.2
      iexists db'
      iframe Hs Hdoubt
      ipureintro; exact settled.1
    imodintro
    iintro %n Hn
    ihave HΦ := HΦ $$ %n %sees Hn %seen
    rw [found]
    iapply HΦ $$ Hleft
  | some result =>
    have isResult' : resultOf db'.store = some result := by
      rcases effect with ⟨rfl, -⟩ | ⟨-, rfl⟩
      · cases found
      · exact found
    imod App.actOwn names callN_sub_jobs appN_sub_jobs_call actor action next valueAfter valueAfter
      result (isResult _ _ _ settled.1 isResult') jobsSettled knownSettled settled.2
      $$ Hcalls Happ Hown HM Hleft with ⟨%jobsAfter, %knownAfter, %sameAfter, Hown, HM, Hleft⟩
    imod Hclose $$ [Hs Hown HM Hdoubt] with -
    · inext
      iexists valueAfter, jobsAfter, knownAfter
      iframe Hown HM
      isplitr
      · ipureintro; exact sameAfter
      iexists db'
      iframe Hs Hdoubt
      ipureintro; exact settled.1
    imodintro
    iintro %n Hn
    ihave HΦ := HΦ $$ %n %sees Hn %seen
    rw [found]
    iapply HΦ $$ Hleft

end jobs

end Wandler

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

/-- `BeginView` takes the action `action` of the application itself, for `actor`, with the result
that `resultOf` gives for what the view sees. If the view will fail, or `resultOf` has no result,
the action is still left. What the view sees is a state of the application (`Stores`). -/
theorem wp_BeginViewAs (names : JobNames) (Stores : KvStore → State → Prop) (actor : Actor)
    (action : Action)
    (next : CallResult Result → Procedure (CallAction Action) (CallResult Result))
    (resultOf : KvStore → Option Result)
    (isResult : ∀ (store : KvStore) (value : State) (result : Result), Stores store value →
      resultOf store = some result → step value action result value) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.kv ∗
        jobsInDatabase (GF := GF) initial step procedure work names Stores ∗
        callsInv (WithJobs State Job (CallResult Result)) names.calls ∗
        (App.withJobs initial step procedure work).isApp names.calls.app ∗
        actorLeft initial step procedure work names actor (.perform (.own action) next) }}
      (App (Val (@! BeginView)) (Val #()))
    {{ (v : View) (sees : Option KvStore), RET #v; ownView v sees ∗
        ⌜∀ store, sees = some store → ∃ value, Stores store value⌝ ∗
        actorLeft initial step procedure work names actor
          (leftInView resultOf sees action next) }} := by
  iintro %Φ ⟨#Hpkg, #Hdb, #Hcalls, #Happ, Hleft⟩ HΦ
  iapply wp_BeginView_of (fun sees => iprop(
    ⌜∀ store, sees = some store → ∃ value, Stores store value⌝ ∗
      actorLeft initial step procedure work names actor (leftInView resultOf sees action next))) Φ
    $$ Hpkg [Hleft]
  · iintro %Ψ HΨ
    iapply App.wp_beginViewAs names Stores actor action next resultOf isResult Ψ
      $$ Hdb Hcalls Happ Hleft
    iintro %n %sees Hn %seen Hleft
    iapply HΨ $$ %n %sees Hn
    iframe
    ipureintro; exact seen
  · inext
    iintro %v %sees Hv ⟨%seen, Hleft⟩
    iapply HΦ
    iframe
    ipureintro; exact seen

end github_com.iasakura.wandler.kv

end proof

end Perennial
