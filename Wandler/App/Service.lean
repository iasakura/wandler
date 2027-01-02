/-
Applications that keep their state in a database, ask other servers, and work by themselves.

`StoredApp` (`Wandler/App/Stored.lean`) is for an application that answers each request after one action on a
database. `ServiceApp` is for one that does more: a request takes several steps, such as a transaction, a
question to another server, and a second transaction; and the server does such work with no request too, in
jobs. It says what such an application has: its state and actions, what a request does (`procedure`), what one
round of each job does (`work`), how the database holds the state (`Stores`), and for which settings of a
process all this is right (`configured`).

Whoever takes the steps is an `Actor`: a request, or a job. `S.left names actor procedure` says that `procedure`
is left to do for `actor`. A proof follows the code, and each rule takes one step off what is left:

* `ServiceApp.wp_DoOrStop`: a transaction is one action, taken when it commits;
* `ServiceApp.wp_BeginView`: a view is one action that only reads, taken when it begins;
* `ServiceApp.wp_Ask`: `wandler.Ask` is one question to another server. With no answer, what is left is what
  the model does without one;
* `ServiceApp.take`: an action at any time, with a result that fits every state.

The rules are the same for a request and for a job, so a Go function that both call has one proof. An
application has three kinds of things to show:

* for each route, `S.Answers`: its function writes the response that is left at the end of the request's
  procedure;
* for each transaction, `S.Commits`: an ordinary proposition about the model and `Stores`;
* for each job, `S.Works`: its function takes the steps of the job, as far as it gets.

`S.works_any` then says that the function of a job can be called at any time, in a thread of its own or in a
handler, and `S.answer` ends the proof of a route.

The machine is the one of `Wandler/Service/Machine.lean`, which has the network, the database, `tcp.Dial`, the
clocks, the settings and package `secret`. `Wandler/App/ServiceNodes.lean` has what follows for every execution.
-/
module

public import Wandler.App.Stored
public import Wandler.Proof.HttpClient
public import Wandler.Service.Asker
public import Wandler.Service.JobsKv
public import Wandler.Service.JobsRetry
public import Wandler.Service.JobsView
public import Wandler.Settings.Impl

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Wandler

open Perennial Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

/-- An application with its state in a database, whose requests and jobs take actions on it and ask other
servers. -/
structure ServiceApp where
  State : Type
  Action : Type
  Result : Type
  /-- the kinds of work that the server does without a request -/
  Job : Type
  [countableState : Pos.Countable State]
  [countableResult : Pos.Countable Result]
  [countableJob : Pos.Countable Job]
  /-- the state when the servers first start -/
  initial : State
  /-- what the actions of the application itself do -/
  step : (stateBefore : State) → (action : Action) → (result : Result) → (stateAfter : State) → Prop
  /-- what a request does -/
  procedure : (request : Request) → Procedure (CallAction Action) (CallResult Result)
  /-- what one round of a job does -/
  work : (job : Job) → Procedure (CallAction Action) (CallResult Result)
  /-- the database holds this state -/
  Stores : KvStore → State → Prop
  /-- the result of an action that was not done, because the database failed -/
  unavailable : Result
  refuses : ∀ state action, step state action unavailable state
  /-- the settings of a process for which this is its application -/
  configured : Settings → Prop := fun _ => True

attribute [instance] ServiceApp.countableState ServiceApp.countableResult ServiceApp.countableJob

/-- The model: requests and jobs take the actions of `S` and call other servers (`App.withJobs`). -/
abbrev ServiceApp.app (S : ServiceApp) : App := App.withJobs S.initial S.step S.procedure S.work

/-- What a request or a job of `S` has left to do. -/
abbrev ServiceApp.Steps (S : ServiceApp) : Type := Procedure (CallAction S.Action) (CallResult S.Result)

/-- If the database commits `txn`, the application takes `action` with the result `result`: where `Stores`
holds and the transaction finds what it read, the model can take the action, and `Stores` holds of what the
transaction has written and the state after the action. -/
abbrev ServiceApp.Commits (S : ServiceApp) (txn : KvTxn) (action : S.Action) (result : S.Result) : Prop :=
  CommitsOwn S.step S.Stores txn action result

section rules
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt kvExt] [HasExt dialExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable (S : ServiceApp) (names : JobNames)

/-- What all requests and all jobs of all processes share: the model, its calls, and the database with the
state. It can be used any number of times. -/
def ServiceApp.shared : IProp GF :=
  iprop(S.app.isApp names.calls.app ∗
    callsInv (WithJobs S.State S.Job (CallResult S.Result)) names.calls ∗
    jobsInDatabase S.initial S.step S.procedure S.work names S.Stores)

instance ServiceApp.shared_persistent : Persistent (S.shared (GF := GF) names) := by
  unfold ServiceApp.shared; infer_instance

/-- `left` is what `actor`, a request or a job, has still to do. -/
abbrev ServiceApp.left : Actor → S.Steps → IProp GF
  | .request requestId, left => S.app.remaining names.calls.app requestId left
  | .job number, left => jobLeft S.work names number left

theorem ServiceApp.left_eq (actor : Actor) (left : S.Steps) :
    S.left (GF := GF) names actor left =
      actorLeft S.initial S.step S.procedure S.work names actor left := by
  cases actor <;> rfl

/-- `call`, a function of `package`, answers a request that has `procedure` left, with the writer `w`. -/
abbrev ServiceApp.Answers (package : GoString) [IsPkgInit (IProp GF) package] (w : Loc)
    (procedure : S.Steps) (call : Expr) : Prop :=
  ∀ requestId : ReqId,
    {{ isPkgInit (PROP := IProp GF) package ∗ S.shared names ∗ ownWriter w .initial ∗
        S.left names (.request requestId) procedure }}
      call
    {{ (response : Response), RET #(); ownWriter (GF := GF) w response ∗ ⌜response.Valid⌝ ∗
        S.left names (.request requestId) (.respond response) }}

/-- `call` does a round of the job `job`, with `Needs`, which it can use any number of times: it takes the
steps of `S.work job`, in their order, as far as it gets. -/
abbrev ServiceApp.Works (Needs : IProp GF) (job : S.Job) (call : Expr) : Prop :=
  ∀ number : Nat,
    {{ Needs ∗ S.left names (.job number) (S.work job) }} call {{ RET #(); True }}

/-- The server starts a round of the job `job`. -/
theorem ServiceApp.startJob (job : S.Job) :
    ⊢ S.shared (GF := GF) names ={⊤}=∗ ∃ number : Nat, S.left names (.job number) (S.work job) := by
  unfold ServiceApp.shared
  iintro ⟨#Happ, #Hcalls, #Hdb⟩
  unfold jobsInDatabase
  iapply App.startJob names _ job $$ Hcalls Happ Hdb

/-- A function that does a round of a job can be called at any time: the round starts then. -/
theorem ServiceApp.works_any (Needs : IProp GF) [Persistent Needs] (job : S.Job) (call : Expr)
    (works : S.Works (GF := GF) names Needs job call) :
    {{ Needs ∗ S.shared names }} call {{ RET #(); True }} := by
  iintro %Φ ⟨#Hneeds, #Hshared⟩ HΦ
  imod S.startJob names job $$ Hshared with ⟨%number, Hleft⟩
  wp_apply works number $$ [$Hneeds $Hleft] HΦ

/-- The response that is left has been written. -/
theorem ServiceApp.answer (w : Loc) (requestId : ReqId) (written response : Response)
    (Φ : val → IProp GF) (same : written = response) (valid : response.Valid) :
    ⊢ (∀ response : Response, ownWriter w response ∗ ⌜response.Valid⌝ ∗
        S.left names (.request requestId) (.respond response) -∗ Φ #()) -∗
      ownWriter w written -∗ S.left names (.request requestId) (.respond response) -∗ Φ #() := by
  subst same
  iintro HΦ Hw Hleft
  iapply HΦ $$ %written
  iframe
  ipureintro; exact valid

/-- `service_answer S valid` ends the proof of a route: `Hw : ownWriter w response` and
`Hleft : S.left names (.request requestId) (.respond response)`, and `valid` says that this response is one. -/
macro "service_answer " S:term:max valid:term:max : tactic => do
  let id (name : Lean.Name) := Lean.mkIdent name
  `(tactic| (
    iapply ServiceApp.answer $S _ $(id `w) $(id `requestId) _ _ _ ?_ $valid
      $$ $(id `HΦ):ident $(id `Hw):ident $(id `Hleft):ident
    rfl))

/-- An action that does not change the state, with a result that the model allows in every state. -/
theorem ServiceApp.take (actor : Actor) (action : S.Action) (next : S.Result → S.Steps)
    (result : S.Result) (allowed : ∀ state, S.step state action result state) :
    ⊢ S.shared (GF := GF) names -∗ S.left names actor (.act action next) ={⊤}=∗
      S.left names actor (next result) := by
  unfold ServiceApp.shared
  iintro ⟨#Happ, #Hcalls, #Hdb⟩ Hleft
  rw [S.left_eq, S.left_eq]
  unfold Procedure.act
  iapply App.refuseAs names S.Stores actor action _ result allowed $$ Hdb Hcalls Happ Hleft

/-- Whoever has steps left may ask other servers. -/
theorem ServiceApp.mayAsk [go.IntoValInj GoString] [go.IntoValInj w64] (actor : Actor) :
    ⊢ S.shared (GF := GF) names -∗
      mayAsk (WithJobs S.State S.Job (CallResult S.Result)) names.calls (S.left names actor) := by
  unfold ServiceApp.shared
  iintro ⟨#Happ, #Hcalls, #Hdb⟩
  rw [show S.left (GF := GF) names actor = actorLeft S.initial S.step S.procedure S.work names actor from
    funext fun left => S.left_eq names actor left]
  iapply App.mayAsk_actor names S.Stores actor $$ Hdb Hcalls Happ

end rules

end Wandler

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.iasakura.wandler

section database
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt kvExt] [HasExt dialExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.kv.retry.Assumptions]
variable (S : ServiceApp) (names : JobNames)

/-- `BeginView` takes an action that only reads, for `actor`. Its result is `resultOf store`, a function of
what the view sees. If the view will fail, the result is `unavailable`. -/
theorem _root_.Wandler.ServiceApp.wp_BeginView (actor : Actor) (action : S.Action)
    (next : S.Result → S.Steps) (resultOf : KvStore → S.Result)
    (isResult : ∀ store state, S.Stores store state → S.step state action (resultOf store) state) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.kv ∗
        S.shared names ∗ S.left names actor (.act action next) }}
      (App (Val (@! kv.BeginView)) (Val #()))
    {{ (v : kv.View) (sees : Option KvStore), RET #v; kv.ownView v sees ∗
        match sees with
        | none => S.left names actor (next S.unavailable)
        | some store => S.left names actor (next (resultOf store)) }} := by
  iintro %Φ ⟨#Hpkg, #Hshared, Hleft⟩ HΦ
  ihave #Hparts := Hshared
  unfold ServiceApp.shared
  icases Hparts with ⟨#Happ, #Hcalls, #Hdb⟩
  rw [S.left_eq]
  unfold Procedure.act
  iapply wp_fupd
  wp_apply kv.wp_BeginViewAs names S.Stores actor action _ (fun store => some (resultOf store))
    (fun store state result stores isIt => by cases isIt; exact isResult store state stores)
    $$ [$Hpkg $Hdb $Hcalls $Happ $Hleft] as %v %sees ⟨Hv, -, Hleft⟩
  cases sees with
  | none =>
    rw [leftInView_none (by rfl)]
    imod App.refuseAs names S.Stores actor action _ S.unavailable
      (fun state => S.refuses state action) $$ Hdb Hcalls Happ Hleft with Hleft
    imodintro
    iapply HΦ $$ %v %none
    iframe Hv
    dsimp only
    rw [S.left_eq]
    iexact Hleft
  | some store =>
    rw [leftInView_some (result := resultOf store) (by rfl)]
    imodintro
    iapply HΦ $$ %v %(some store)
    iframe Hv
    dsimp only
    rw [S.left_eq]
    iexact Hleft

/-- `Get` in a transaction. It returns the value `seen.join` of the key, if it has one, and the transaction
notes `seen`. What follows from it is said when the transaction commits (`ServiceApp.Commits`). -/
theorem _root_.Wandler.ServiceApp.wp_Get (t : w64) (table key : GoString) (txn : KvTxn) :
    {{ S.shared (GF := GF) names ∗ kvTxn t txn }}
      (App (App (App (Val (@! kv.Get)) (Val #t)) (Val #table)) (Val #key))
    {{ (seen : Option (Option GoString)), RET (PairV #(seen.join.getD (go!"")) #seen.join.isSome);
        kvTxn t (txn.read (table, key) seen) }} := by
  iintro %Φ ⟨#Hshared, Ht⟩ HΦ
  unfold ServiceApp.shared
  icases Hshared with ⟨#Happ, #Hcalls, #Hdb⟩
  iapply kv.wp_GetAs names S.Stores t table key txn $$ [$Hdb $Hcalls $Happ $Ht] HΦ

/-- `List` in a transaction. It returns the rows `seen.getD []`, and the transaction notes `seen`. -/
theorem _root_.Wandler.ServiceApp.wp_List (t : w64) (table after : GoString) (limit : w64)
    (txn : KvTxn) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.kv ∗ S.shared names ∗
        kvTxn t txn }}
      (App (App (App (App (Val (@! kv.List')) (Val #t)) (Val #table)) (Val #after)) (Val #limit))
    {{ (seen : Option (List KvRow)) (rows : GoSlice),
        RET #rows; ⌜(seen.getD []).length ≤ limit.toNat⌝ ∗
          rows ↦* (seen.getD []).map KvRow.toGo ∗
          kvTxn t (txn.list ⟨table, after, limit.toNat⟩ seen) }} := by
  iintro %Φ ⟨#Hpkg, #Hshared, Ht⟩ HΦ
  unfold ServiceApp.shared
  icases Hshared with ⟨#Happ, #Hcalls, #Hdb⟩
  iapply kv.wp_ListAs names S.Stores t table after limit txn $$ [$Hpkg $Hdb $Hcalls $Happ $Ht] HΦ

/-- `DoOrStop(tries, stop, f)` takes an action of `actor` at the step at which a transaction that `f` has
built commits. Each run of `f` begins with `before` and a new transaction. If it returns true, the transaction
does the action, with some result, and `f` has found out `after result`. If `DoOrStop` returns false, the
database has failed, and the action has the result `unavailable`. If nobody knows what has become of the
transaction, the program stops. -/
theorem _root_.Wandler.ServiceApp.wp_DoOrStop (actor : Actor) (action : S.Action)
    (next : S.Result → S.Steps) (tries : w64) (stop f : GoFunc) (before : IProp GF)
    (after : S.Result → IProp GF) (again : ∀ result, after result ⊢ before) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.kv.retry ∗
        S.shared names ∗ isStop stop ∗ S.left names actor (.act action next) ∗ before ∗
        □ (∀ t : w64, {{ before ∗ kvTxn t {} }} (App (Val #f) (Val #t))
          {{ (ok : Bool) (txn : KvTxn), RET #ok; kvTxn t txn ∗
            if ok then ∃ result, ⌜S.Commits txn action result⌝ ∗ after result
            else before }}) }}
      (App (App (App (Val (@! kv.retry.DoOrStop)) (Val #tries)) (Val #stop)) (Val #f))
    {{ (committed : Bool), RET #committed;
        if committed then ∃ result, S.left names actor (next result) ∗ after result
        else S.left names actor (next S.unavailable) ∗ before }} := by
  iintro %Φ ⟨#Hpkg, #Hshared, #Hstop, Hleft, Hbefore, #Hf⟩ HΦ
  ihave #Hparts := Hshared
  unfold ServiceApp.shared
  icases Hparts with ⟨#Happ, #Hcalls, #Hdb⟩
  rw [S.left_eq]
  unfold Procedure.act
  wp_func_call
  wp_call
  wp_auto
  wp_apply kv.retry.wp_DoAs names S.Stores actor action _ tries f before after again
    $$ [$Hpkg $Hdb $Hcalls $Happ $Hleft $Hbefore $Hf] as %outcome Hout
  have codes : decide (kvCommitted = W64 2) = false ∧ decide (kvFailed = W64 2) = false ∧
      decide (retryRefused = W64 2) = false ∧ decide (kvUnknown = W64 2) = true ∧
      decide (kvCommitted = W64 1) = true ∧ decide (kvFailed = W64 1) = false ∧
      decide (retryRefused = W64 1) = false := by decide
  icases Hout with (⟨%committed, %result, Hleft, Hafter⟩ | ⟨%failed, Hleft, Hbefore⟩ | %unknown)
  · subst committed
    rw [codes.1]
    wp_auto
    iapply HΦ $$ %true
    simp only [↓reduceIte]
    iexists result
    iframe Hafter
    rw [S.left_eq]
    iexact Hleft
  · have other : decide (outcome = W64 2) = false ∧ decide (outcome = W64 1) = false := by
      rcases failed with rfl | rfl
      · exact ⟨codes.2.1, codes.2.2.2.2.2.1⟩
      · exact ⟨codes.2.2.1, codes.2.2.2.2.2.2⟩
    imod App.refuseAs names S.Stores actor action _ S.unavailable
      (fun state => S.refuses state action) $$ Hdb Hcalls Happ Hleft with Hleft
    rw [other.1]
    wp_auto
    rw [other.2]
    iapply HΦ $$ %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    iframe Hbefore
    rw [S.left_eq]
    iexact Hleft
  · subst unknown
    rw [codes.2.2.2.1]
    wp_auto
    unfold isStop
    wp_apply Hstop as %Hfalse
    exact Hfalse.elim

end database

section asking
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt kvExt] [HasExt dialExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.Assumptions]
variable (S : ServiceApp) (names : JobNames)

/-- `wandler.Ask` is one question to another server, for a request or for a job: what is left after it is
what the model does with the response, or what it does without one. -/
theorem _root_.Wandler.ServiceApp.wp_Ask (actor : Actor) (address : GoString) (p : Loc)
    (question : Wandler.Request) (proto : GoString) (config : AskConfig)
    (next : Option Response → S.Steps) :
    {{ S.shared (GF := GF) names ∗ ownRequest p { question with proto } ∗
        S.left names actor (.askHttp address question next) }}
      (App (App (App (Val (@! Ask)) (Val #address)) (Val #p)) (Val #config))
    {{ (answer : Loc) (ok : Bool), RET (PairV #answer #ok);
        ownRequest p { question with proto } ∗
        if ok then ∃ response : Response, ownAnswer answer response ∗
          S.left names actor (next (some response))
        else S.left names actor (next none) }} := by
  iintro %Φ ⟨#Hshared, Hr, Hleft⟩ HΦ
  ihave #Hasks := S.mayAsk names actor $$ Hshared
  iapply wp_AskAs names.calls (S.left names actor) address p question proto config next
    $$ [$Hasks $Hr $Hleft] HΦ

end asking

end Perennial
