/-
Applications that keep their state in a database and answer a request after one action.

`StoredApp` says what such an application has beside its model: how the database holds the state, the response
for each result, and the result of an action that was not done because the database failed.

A function that answers a request has the specification `StoredApp.Answers`. In its proof the request first has
its action left (`StoredApp.left`), and then has taken it, with some result (`StoredApp.acted`):

* `StoredApp.wp_BeginView`: a request that only reads takes its action when its view begins. The result is a
  function of the state;
* `StoredApp.wp_Do`: a request that writes takes its action when a transaction commits;
* `StoredApp.take`: a request takes its action at any time, with a result that fits every state, such as
  `unavailable`.

Then it writes the response for this result, and `stored_answer` ends the proof.
-/
module

public import Wandler.App.RouteTable
public import Wandler.Proof.KvView
public import Wandler.Proof.Retry

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Wandler

open Perennial Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

/-- An application with its state in a database, where a request is answered after one action. -/
structure StoredApp where
  app : App
  /-- the database holds this state -/
  Stores : KvStore → app.State → Prop
  /-- the response to a request that took this action, with this result -/
  response : app.Action → app.Result → Response
  response_valid : ∀ action result, (response action result).Valid
  /-- the result of an action that was not done, because the database failed -/
  unavailable : app.Result
  refuses : ∀ state action, app.step state action unavailable state

/-- Act once, and answer with the result. -/
abbrev StoredApp.act (S : StoredApp) (action : S.app.Action) : Procedure S.app.Action S.app.Result :=
  .perform action fun result => .respond (S.response action result)

section rules
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt kvExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]

/-- `f()` does not return. -/
def isStop (f : GoFunc) : IProp GF :=
  iprop(□ {{ True }} (Expr.App (Val #f) (Val #())) {{ RET #(); False }})

instance isStop_persistent (f : GoFunc) : Persistent (isStop (GF := GF) f) := by
  unfold isStop; infer_instance

variable (S : StoredApp) [Pos.Countable S.app.State] [Pos.Countable S.app.Result] (names : AppNames)

/-- The state of the application is in the database. -/
def StoredApp.inDatabase : IProp GF :=
  iprop(S.app.isApp names ∗ S.app.inDatabase names S.Stores)

instance StoredApp.inDatabase_persistent : Persistent (S.inDatabase (GF := GF) names) := by
  unfold StoredApp.inDatabase; infer_instance

/-- The request `requestId` has still to take its action, which is `action`. -/
abbrev StoredApp.left (requestId : ReqId) (action : S.app.Action) : IProp GF :=
  S.app.remaining names requestId (S.act action)

/-- The request `requestId` has taken its action, with this result, and has still to be answered. -/
abbrev StoredApp.acted (requestId : ReqId) (action : S.app.Action) (result : S.app.Result) : IProp GF :=
  S.app.remaining names requestId (.respond (S.response action result))

/-- `call`, a function of `package`, answers a request whose action is `action` with the writer `w`. -/
abbrev StoredApp.Answers (package : GoString) [IsPkgInit (IProp GF) package] (w : Loc)
    (action : S.app.Action) (call : Expr) : Prop :=
  ∀ requestId : ReqId,
    {{ isPkgInit (PROP := IProp GF) package ∗ S.inDatabase names ∗ ownWriter w .initial ∗ S.left names requestId action }}
      call
    {{ (response : Response), RET #(); ownWriter (GF := GF) w response ∗ ⌜response.Valid⌝ ∗
        S.app.remaining names requestId (.respond response) }}

/-- The response for the result has been written. -/
theorem StoredApp.answer (w : Loc) (requestId : ReqId) (action : S.app.Action) (result : S.app.Result)
    (written : Response) (Φ : val → IProp GF) (same : written = S.response action result) :
    ⊢ (∀ response : Response, ownWriter w response ∗ ⌜response.Valid⌝ ∗
        S.app.remaining names requestId (.respond response) -∗ Φ #()) -∗
      ownWriter w written -∗ S.acted names requestId action result -∗ Φ #() := by
  subst same
  iintro HΦ Hw Hleft
  iapply HΦ $$ %(S.response action result)
  iframe
  ipureintro; exact S.response_valid _ _

/-- `stored_answer S action result` ends the proof of `S.Answers`: `Hw : ownWriter w response`, where `response`
is that of `result`, and `Hleft : S.acted names requestId action result`. -/
macro "stored_answer " S:term:max action:term:max result:term:max : tactic => do
  let id (name : Lean.Name) := Lean.mkIdent name
  `(tactic| (
    iapply StoredApp.answer $S _ $(id `w) $(id `requestId) $action $result _ _ ?_
      $$ $(id `HΦ):ident $(id `Hw):ident $(id `Hleft):ident
    rfl))

/-- An action that does not change the state, with a result that the model allows in every state. -/
theorem StoredApp.take (requestId : ReqId) (action : S.app.Action) (result : S.app.Result)
    (allowed : ∀ state, S.app.step state action result state) :
    ⊢ S.inDatabase (GF := GF) names -∗ S.left names requestId action ={⊤}=∗
      S.acted names requestId action result := by
  unfold StoredApp.inDatabase
  iintro ⟨#Happ, #Hdb⟩ Hleft
  iapply S.app.refuse names S.Stores requestId action _ result allowed $$ Hdb Happ Hleft

/-- If the database commits `txn`, the application takes `action` with the result `result` (`App.Commits`). -/
abbrev StoredApp.Commits (S : StoredApp) (txn : KvTxn) (action : S.app.Action) (result : S.app.Result) :
    Prop :=
  S.app.Commits S.Stores txn action result

end rules

end Wandler

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section rules
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [HasExt kvExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.kv.retry.Assumptions]
variable (S : StoredApp) [Pos.Countable S.app.State] [Pos.Countable S.app.Result] (names : AppNames)

open github_com.iasakura.wandler

/-- `BeginView` takes the action of a request that only reads, with a result that is a function of the state.
If the view `sees` the database, the database holds such a state. If the view will fail, nothing was done. -/
theorem _root_.Wandler.StoredApp.wp_BeginView (requestId : ReqId) (action : S.app.Action)
    (resultOf : S.app.State → S.app.Result)
    (isResult : ∀ state, S.app.step state action (resultOf state) state) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.kv ∗
        S.inDatabase names ∗ S.left names requestId action }}
      (App (Val (@! kv.BeginView)) (Val #()))
    {{ (v : kv.View) (sees : Option KvStore), RET #v; kv.ownView v sees ∗
        match sees with
        | none => S.acted names requestId action S.unavailable
        | some store => ∃ state, ⌜S.Stores store state⌝ ∗
            S.acted names requestId action (resultOf state) }} := by
  iintro %Φ ⟨#Hpkg, #Hdb, Hleft⟩ HΦ
  ihave #Hstored := Hdb
  unfold StoredApp.inDatabase
  icases Hstored with ⟨#Happ, #Hstored⟩
  iapply wp_fupd
  wp_apply kv.wp_BeginView S.app names S.Stores requestId action _ resultOf
    (fun _ state _ => isResult state) $$ [$Hpkg $Hstored $Happ $Hleft] as %v %sees ⟨Hv, Hleft⟩
  unfold App.afterBeginView
  cases sees with
  | none =>
    dsimp only
    imod S.app.refuse names S.Stores requestId action _ S.unavailable (fun state => S.refuses state action)
      $$ Hstored Happ Hleft with Hleft
    imodintro
    iapply HΦ $$ %v %none
    iframe
  | some store =>
    imodintro
    iapply HΦ $$ %v %(some store)
    iframe

/-- `Get` in a transaction. It returns the value `seen.join` of the key, if it has one, and the transaction notes
`seen`. What follows from it is said when the transaction commits (`StoredApp.Commits`). -/
theorem _root_.Wandler.StoredApp.wp_Get (t : w64) (table key : GoString) (txn : KvTxn) :
    {{ S.inDatabase (GF := GF) names ∗ kvTxn t txn }}
      (App (App (App (Val (@! kv.Get)) (Val #t)) (Val #table)) (Val #key))
    {{ (seen : Option (Option GoString)), RET (PairV #(seen.join.getD (go!"")) #seen.join.isSome);
        kvTxn t (txn.read (table, key) seen) }} := by
  iintro %Φ ⟨#Hdb, Ht⟩ HΦ
  unfold StoredApp.inDatabase
  icases Hdb with ⟨#Happ, #Hdb⟩
  iapply kv.wp_Get S.app names S.Stores t table key txn $$ [$Hdb $Happ $Ht] HΦ

/-- `GetForUpdate` has the specification of `Get`. That others wait for the key is not said here. -/
theorem _root_.Wandler.StoredApp.wp_GetForUpdate (t : w64) (table key : GoString) (txn : KvTxn) :
    {{ S.inDatabase (GF := GF) names ∗ kvTxn t txn }}
      (App (App (App (Val (@! kv.GetForUpdate)) (Val #t)) (Val #table)) (Val #key))
    {{ (seen : Option (Option GoString)), RET (PairV #(seen.join.getD (go!"")) #seen.join.isSome);
        kvTxn t (txn.read (table, key) seen) }} := by
  iintro %Φ ⟨#Hdb, Ht⟩ HΦ
  unfold StoredApp.inDatabase
  icases Hdb with ⟨#Happ, #Hdb⟩
  iapply kv.wp_GetForUpdate S.app names S.Stores t table key txn $$ [$Hdb $Happ $Ht] HΦ

/-- `List` in a transaction. It returns the rows `seen.getD []`, and the transaction notes `seen`. What follows
from it is said when the transaction commits (`StoredApp.Commits`): then `seen` is the page that the database has at
that moment (`KvTxn.current_list`), so also a key that is not in it is not there. -/
theorem _root_.Wandler.StoredApp.wp_List (t : w64) (table after : GoString) (limit : w64) (txn : KvTxn) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.kv ∗ S.inDatabase names ∗
        kvTxn t txn }}
      (App (App (App (App (Val (@! kv.List')) (Val #t)) (Val #table)) (Val #after)) (Val #limit))
    {{ (seen : Option (List KvRow)) (rows : GoSlice),
        RET #rows; ⌜(seen.getD []).length ≤ limit.toNat⌝ ∗
          rows ↦* (seen.getD []).map KvRow.toGo ∗
          kvTxn t (txn.list ⟨table, after, limit.toNat⟩ seen) }} := by
  iintro %Φ ⟨#Hpkg, #Hdb, Ht⟩ HΦ
  unfold StoredApp.inDatabase
  icases Hdb with ⟨#Happ, #Hdb⟩
  iapply kv.wp_List S.app names S.Stores t table after limit txn $$ [$Hpkg $Hdb $Happ $Ht] HΦ

/-- `Do(tries, f)` takes the action of a request at the step at which a transaction that `f` has built commits.
Each run of `f` begins with `before` and a new transaction. If it returns true, the transaction does the action,
with some result, and `f` has found out `after result`. If `Do` returns that the transaction has
failed, nothing was done. If it returns `kvUnknown`, nobody knows, and the program has to stop. -/
theorem _root_.Wandler.StoredApp.wp_Do (requestId : ReqId) (action : S.app.Action) (tries : w64)
    (f : GoFunc) (before : IProp GF) (after : S.app.Result → IProp GF)
    (again : ∀ result, after result ⊢ before) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.kv.retry ∗
        S.inDatabase names ∗ S.left names requestId action ∗ before ∗
        □ (∀ t : w64, {{ before ∗ kvTxn t {} }} (App (Val #f) (Val #t))
          {{ (ok : Bool) (txn : KvTxn), RET #ok; kvTxn t txn ∗
            if ok then ∃ result, ⌜S.Commits txn action result⌝ ∗ after result
            else before }}) }}
      (App (App (Val (@! kv.retry.Do)) (Val #tries)) (Val #f))
    {{ (outcome : w64), RET #outcome;
        (⌜outcome = kvCommitted⌝ ∗ ∃ result, S.acted names requestId action result ∗ after result) ∨
        (⌜outcome = kvFailed ∨ outcome = retryRefused⌝ ∗
          S.acted names requestId action S.unavailable ∗ before) ∨
        ⌜outcome = kvUnknown⌝ }} := by
  iintro %Φ ⟨#Hpkg, #Hdb, Hleft, Hbefore, #Hf⟩ HΦ
  ihave #Hstored := Hdb
  unfold StoredApp.inDatabase
  icases Hstored with ⟨#Happ, #Hstored⟩
  iapply wp_fupd
  wp_apply kv.retry.wp_Do S.app names S.Stores requestId action _ tries f before after again
    $$ [$Hpkg $Hstored $Happ $Hleft $Hbefore $Hf] as %outcome Hout
  icases Hout with (Hdone | ⟨%failed, Hleft, Hbefore⟩ | %unknown)
  · imodintro
    iapply HΦ
    ileft; iframe
  · imod S.app.refuse names S.Stores requestId action _ S.unavailable
      (fun state => S.refuses state action) $$ Hstored Happ Hleft with Hleft
    imodintro
    iapply HΦ
    iright; ileft
    iframe
    ipureintro; exact failed
  · imodintro
    iapply HΦ
    iright; iright
    ipureintro; exact unknown

end rules

end Perennial
