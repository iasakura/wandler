/-
The contract of an application that is specified by a model, and the main theorem.

A proof about a handler has two resources, neither of which can be copied:

* `A.modelState names state`: the model is in `state`. It belongs to whatever protects the
  application's data, usually a lock.
* `A.remaining names requestId procedure`: `procedure` is left to do for `requestId`. The handler
  gets it with the request.

Two rules change them.

* `App.commit` takes one action off the procedure and moves the state along `A.step`, so it needs a
  proof that the action is permitted in the current state. The handler starts with the procedure of
  its request and must end with `.respond` of its response (`Contract.ofApp`), so it has to commit
  the actions of the procedure, each once and in order.
* `App.commitEnvironment` is for the changes that no request asks for. It moves the state along
  `A.environment`, and leaves the procedures alone.

The main theorem is `ofApp_good`: every HTTP history of the server is one that the model produces.
-/
module

public import Perennial.Golang.Theory.IrisTactics
public import Perennial.Ghost.GhostVar
public import Wandler.Framework.Contract
public import Wandler.Framework.Countable
public import Wandler.App.Facts

@[expose] public section

noncomputable section

namespace Wandler

open Perennial Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

/-! ## What is left to do, as ghost state

Actions need not be countable, so the ghost state does not hold a procedure. It holds the request
and the results of its actions so far, from which the procedure left to do can be computed. -/

/-- What is left of the procedure after actions with these results. -/
def Procedure.replay {Action Result : Type} :
    Procedure Action Result → List Result → Option (Procedure Action Result)
  | procedure, [] => some procedure
  | .perform _ next, result :: results => (next result).replay results
  | .respond _, _ :: _ => none

theorem Procedure.replay_nil {Action Result : Type} (procedure : Procedure Action Result) :
    procedure.replay [] = some procedure := by
  cases procedure <;> simp [Procedure.replay]

theorem Procedure.replay_snoc {Action Result : Type} {procedure : Procedure Action Result}
    {results : List Result} {action : Action} {next : Result → Procedure Action Result}
    (result : Result) (h : procedure.replay results = some (.perform action next)) :
    procedure.replay (results ++ [result]) = some (next result) := by
  induction results generalizing procedure with
  | nil => rw [Procedure.replay_nil] at h; cases h; simp [Procedure.replay]
  | cons y ys ih =>
    cases procedure with
    | respond v => simp [Procedure.replay] at h
    | perform b next' => simp only [List.cons_append, Procedure.replay] at h ⊢; exact ih h

/-- For each request without a response, the request and the results of its actions. -/
abbrev App.Log (A : App) := GMap ReqId (Request × List A.Result)

def App.Log.pending {A : App} (log : A.Log) : A.Pending := fun i =>
  (log.lookup i).bind fun entry => (A.procedure entry.1).replay entry.2

theorem App.Log.pending_insert {A : App} (log : A.Log) (i : ReqId)
    (entry : Request × List A.Result) :
    App.Log.pending (log.insert i entry) =
      log.pending.set i ((A.procedure entry.1).replay entry.2) := by
  funext j
  have h : (log.insert i entry).lookup j = if i = j then some entry else log.lookup j :=
    GMap.lookup_insert_eq_iff log i j entry
  unfold App.Log.pending App.Pending.set
  rw [h]
  by_cases hij : i = j
  · subst hij; simp
  · rw [ite_eq_right hij, ite_eq_right fun h => hij h.symm]

theorem App.Log.pending_delete {A : App} (log : A.Log) (i : ReqId) :
    App.Log.pending (log.delete i) = log.pending.set i none := by
  funext j
  have h : (log.delete i).lookup j = if i = j then none else log.lookup j :=
    GMap.lookup_delete_iff log i j
  unfold App.Log.pending App.Pending.set
  rw [h]
  by_cases hij : i = j
  · subst hij; simp
  · rw [ite_eq_right hij, ite_eq_right fun h => hij h.symm]

/-! ## The resources -/

/-- The namespace of the invariant of the model. -/
def appN : Namespace := nroot.@"wandler.app"

theorem appN_sub : (↑appN : CoPset) ⊆ ⊤ ∖ ↑httpN := by
  unfold appN httpN; solve_ndisj

/-- The names of the ghost state, chosen when the server starts. -/
structure AppNames where
  history : GName
  state : GName
  log : GName

section app
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable (A : App) [Pos.Countable A.State] [Pos.Countable A.Result] (names : AppNames)

/-- The model is in `state`. -/
def App.modelState (state : A.State) : IProp GF := ghostVar names.state (1 : Qp).half state

/-- `procedure` is left to do for `requestId`. -/
def App.remaining (requestId : ReqId) (procedure : Procedure A.Action A.Result) : IProp GF :=
  iprop(∃ (request : Request) (results : List A.Result),
    requestId ↪[names.log] (request, results) ∗
    ⌜(A.procedure request).replay results = some procedure⌝)

/-- What the invariant of the model holds: some run of the model has the HTTP history of the server
and ends in the current state, with what the handlers have left to do. -/
def App.body : IProp GF :=
  iprop(∃ (history : List Event) (state : A.State) (log : A.Log),
    ghostVar names.history (1 : Qp).half history ∗
    ghostVar names.state (1 : Qp).half state ∗
    ghostMapAuth names.log 1 log ∗
    ⌜∃ trace : List (TraceItem A), A.Run trace state log.pending ∧ httpEvents trace = history⌝ ∗
    ⌜∀ requestId, log.lookup requestId ≠ none → ∃ request, .req requestId request ∈ history⌝)

instance App.body_timeless : Timeless (A.body (GF := GF) names) := by
  unfold App.body; infer_instance

/-- The invariant of the model. -/
def App.isApp : IProp GF := inv appN (A.body names)

instance App.isApp_persistent : Persistent (A.isApp (GF := GF) names) := by
  unfold App.isApp; infer_instance

/-- The commit rule: take one action, with a proof that it is permitted in the current state. -/
theorem App.commit {mask : CoPset} (maskHasApp : ↑appN ⊆ mask)
    (requestId : ReqId) (action : A.Action) (next : A.Result → Procedure A.Action A.Result)
    (stateBefore stateAfter : A.State) (result : A.Result)
    (allowed : A.step stateBefore action result stateAfter) :
    ⊢ A.isApp (GF := GF) names -∗
      A.modelState names stateBefore -∗
      A.remaining names requestId (.perform action next) ={mask}=∗
      A.modelState names stateAfter ∗
      A.remaining names requestId (next result) := by
  unfold App.isApp App.remaining App.modelState
  iintro #Hinv Hs ⟨%request, %results, Hi, %Hp⟩
  imod inv_acc (E := mask) (N := appN) maskHasApp $$ Hinv with ⟨>Hbody, Hclose⟩
  unfold App.body
  icases Hbody with ⟨%H, %state, %log, Hh, Hs', HM, ⟨%trace, %Hrun, %HT⟩, %Hdom⟩
  icases ghostVar_agree _ _ _ _ _ $$ Hs Hs' with %Heq
  subst Heq
  icases Perennial.ghost_map_lookup $$ HM Hi with %HM
  imod ghostVar_update_halves stateAfter _ _ _ $$ Hs Hs' with ⟨Hs, Hs'⟩
  imod Perennial.ghost_map_update ((request, results ++ [result]) : Request × List A.Result)
    $$ HM Hi with ⟨HM, Hi⟩
  have hR : log.pending requestId = some (.perform action next) := by
    unfold App.Log.pending; rw [HM]; exact Hp
  have hp' := Procedure.replay_snoc result Hp
  imod Hclose $$ [Hh Hs' HM] with -
  · inext
    iexists H, stateAfter, log.insert requestId (request, results ++ [result])
    iframe Hh Hs' HM
    ipureintro
    refine ⟨?_, fun j hj => ?_⟩
    · rw [App.Log.pending_insert, hp']
      exact ⟨_, .actionHappens Hrun hR allowed, by
        rw [httpEvents_append, HT, httpEvents_action, List.append_nil]⟩
    · by_cases hij : requestId = j
      · subst hij; exact Hdom requestId (by rw [HM]; simp)
      · refine Hdom j ?_
        have h : (log.insert requestId (request, results ++ [result])).lookup j =
            if requestId = j then _ else log.lookup j :=
          GMap.lookup_insert_eq_iff log requestId j _
        rwa [h, ite_eq_right hij] at hj
  imodintro
  iframe Hs
  iexists request, results ++ [result]
  iframe Hi
  ipureintro; exact hp'

/-- The commit rule for a change without a request: whoever has the state of the model may change it
as `environment` allows. -/
theorem App.commitEnvironment {mask : CoPset} (maskHasApp : ↑appN ⊆ mask)
    (stateBefore stateAfter : A.State) (allowed : A.environment stateBefore stateAfter) :
    ⊢ A.isApp (GF := GF) names -∗
      A.modelState names stateBefore ={mask}=∗
      A.modelState names stateAfter := by
  unfold App.isApp App.modelState
  iintro #Hinv Hs
  imod inv_acc (E := mask) (N := appN) maskHasApp $$ Hinv with ⟨>Hbody, Hclose⟩
  unfold App.body
  icases Hbody with ⟨%H, %state, %log, Hh, Hs', HM, ⟨%trace, %Hrun, %HT⟩, %Hdom⟩
  icases ghostVar_agree _ _ _ _ _ $$ Hs Hs' with %Heq
  subst Heq
  imod ghostVar_update_halves stateAfter _ _ _ $$ Hs Hs' with ⟨Hs, Hs'⟩
  imod Hclose $$ [Hh Hs' HM] with -
  · inext
    iexists H, stateAfter, log
    iframe Hh Hs' HM
    ipureintro
    exact ⟨⟨_, .environmentActs Hrun allowed, by
      rw [httpEvents_append, HT, httpEvents_environment, List.append_nil]⟩, Hdom⟩
  imodintro
  iframe Hs

/-- One HTTP event that the model allows, and what it does to the log. The four updates of
`Contract.ofApp` are instances. -/
theorem App.event (H : List Event) (event : Event) (Before After : IProp GF)
    (hstep : ∀ log : A.Log,
      (∀ requestId, log.lookup requestId ≠ none → ∃ request, .req requestId request ∈ H) →
      ⊢ ghostMapAuth names.log 1 log -∗ Before ==∗ ∃ log' : A.Log,
        ghostMapAuth names.log 1 log' ∗ After ∗
        ⌜(∀ trace state, A.Run trace state log.pending → httpEvents trace = H →
            A.Run (trace ++ [.http event]) state log'.pending) ∧
          ∀ requestId, log'.lookup requestId ≠ none →
            ∃ request, .req requestId request ∈ H ++ [event]⌝) :
    ⊢ (ghostVar names.history (1 : Qp).half H ∗ A.isApp names) -∗ Before ={⊤ ∖ ↑httpN}=∗
      (ghostVar names.history (1 : Qp).half (H ++ [event]) ∗ A.isApp names) ∗ After := by
  unfold App.isApp
  iintro ⟨Hh, #Hinv⟩ HB
  imod inv_acc (E := ⊤ ∖ ↑httpN) (N := appN) appN_sub $$ Hinv with ⟨>Hbody, Hclose⟩
  unfold App.body
  icases Hbody with ⟨%H₁, %state, %log, Hh', Hs, HM, ⟨%trace, %Hrun, %HT⟩, %Hdom⟩
  icases ghostVar_agree _ _ _ _ _ $$ Hh Hh' with %Heq
  subst Heq
  imod ghostVar_update_halves (H ++ [event]) _ _ _ $$ Hh Hh' with ⟨Hh, Hh'⟩
  imod hstep log Hdom $$ HM HB with ⟨%log', HM, HA, %Hrun', %Hdom'⟩
  imod Hclose $$ [Hh' Hs HM] with -
  · inext
    iexists H ++ [event], state, log'
    iframe Hh' Hs HM
    ipureintro
    exact ⟨⟨_, Hrun' _ _ Hrun HT, by rw [httpEvents_append, HT, httpEvents_http]⟩, Hdom'⟩
  imodintro
  iframe Hh Hinv HA

/-- The contract of an application whose specification is the model `A`. It does not use the order
of the requests of a connection, so it is one for every version of HTTP. -/
def Contract.ofApp : Contract GF where
  inv history := iprop(ghostVar names.history (1 : Qp).half history ∗ A.isApp names)
  pre requestId request := A.remaining names requestId (A.procedure request)
  post requestId _ response := A.remaining names requestId (.respond response)
  on_req H i r wf := by
    iintro HC
    iapply A.event names H (.req i r) iprop(True) _ ?_ $$ HC []
    · intro log Hdom
      have hfresh : log.lookup i = none := Classical.byContradiction fun h =>
        let ⟨r', h'⟩ := Hdom i h; (req_fresh wf).1 r' h'
      iintro HM -
      imod Perennial.ghost_map_insert i ((r, []) : Request × List A.Result) hfresh $$ HM
        with ⟨HM, Hi⟩
      imodintro
      iexists log.insert i (r, [])
      iframe HM
      unfold App.remaining
      isplitl [Hi]
      · iexists r, []
        iframe Hi
        ipureintro; exact Procedure.replay_nil _
      ipureintro
      refine ⟨fun trace state run _ => ?_, fun j hj => ?_⟩
      · rw [App.Log.pending_insert, Procedure.replay_nil]; exact .requestArrives i r run
      · by_cases hij : i = j
        · subst hij; exact ⟨r, by simp⟩
        · have h : (log.insert i (r, [])).lookup j = if i = j then _ else log.lookup j :=
            GMap.lookup_insert_eq_iff log i j _
          rw [h, ite_eq_right hij] at hj
          obtain ⟨r', h'⟩ := Hdom j hj
          exact ⟨r', List.mem_append_left _ h'⟩
    · itrivial
  on_resp H i r v wf hr := by
    iintro HC Hpost
    ihave Hdone : iprop(|={⊤ ∖ ↑httpN}=> (ghostVar names.history (1 : Qp).half (H ++ [.resp i v]) ∗
      A.isApp names) ∗ True) $$ [HC Hpost]
    · iapply A.event names H (.resp i v) _ iprop(True) ?_ $$ HC Hpost
      intro log Hdom
      unfold App.remaining
      iintro HM ⟨%request, %results, Hi, %Hp⟩
      icases Perennial.ghost_map_lookup $$ HM Hi with %HM
      imod Perennial.ghost_map_delete $$ HM Hi with HM
      imodintro
      iexists log.delete i
      iframe HM
      isplitr
      · itrivial
      ipureintro
      refine ⟨fun trace state run _ => ?_, fun j hj => ?_⟩
      · rw [App.Log.pending_delete]
        exact .responseLeaves run (by unfold App.Log.pending; rw [HM]; exact Hp)
      · have h : (log.delete i).lookup j = if i = j then none else log.lookup j :=
          GMap.lookup_delete_iff log i j
        rw [h] at hj
        by_cases hij : i = j
        · rw [ite_eq_left hij] at hj; exact absurd rfl hj
        · rw [ite_eq_right hij] at hj
          obtain ⟨r', h'⟩ := Hdom j hj
          exact ⟨r', List.mem_append_left _ h'⟩
    imod Hdone with ⟨HC, -⟩
    imodintro
    iexact HC
  on_bad H i why wf := by
    iintro HC
    ihave Hdone : iprop(|={⊤ ∖ ↑httpN}=> (ghostVar names.history (1 : Qp).half (H ++ [.bad i why]) ∗
      A.isApp names) ∗ True) $$ [HC]
    · iapply A.event names H (.bad i why) iprop(True) iprop(True) ?_ $$ HC []
      · intro log Hdom
        iintro HM -
        imodintro
        iexists log
        iframe HM
        isplitr
        · itrivial
        ipureintro
        exact ⟨fun trace state run _ => .refusedArrives i why run, fun j hj =>
          let ⟨r', h'⟩ := Hdom j hj; ⟨r', List.mem_append_left _ h'⟩⟩
      · itrivial
    imod Hdone with ⟨HC, -⟩
    imodintro
    iexact HC
  on_refuse H i why wf hb := by
    iintro HC
    ihave Hdone : iprop(|={⊤ ∖ ↑httpN}=> (ghostVar names.history (1 : Qp).half
      (H ++ [.resp i (.refusal why)]) ∗ A.isApp names) ∗ True) $$ [HC]
    · iapply A.event names H (.resp i (.refusal why)) iprop(True) iprop(True) ?_ $$ HC []
      · intro log Hdom
        iintro HM -
        imodintro
        iexists log
        iframe HM
        isplitr
        · itrivial
        ipureintro
        exact ⟨fun trace state run hT => .refusalLeaves run (by rw [hT]; exact hb), fun j hj =>
          let ⟨r', h'⟩ := Hdom j hj; ⟨r', List.mem_append_left _ h'⟩⟩
      · itrivial
    imod Hdone with ⟨HC, -⟩
    imodintro
    iexact HC

theorem ofApp_inv (H : List Event) : (Contract.ofApp (GF := GF) A names).inv H =
    iprop(ghostVar names.history (1 : Qp).half H ∗ A.isApp names) := rfl

/-- When the server starts, there are resources for the empty history and the model's initial
state. The caller keeps `isApp`, for the handlers' proofs and for `ofApp_good`. -/
theorem App.start :
    ⊢ |={⊤}=> ∃ names : AppNames,
      A.modelState (GF := GF) names A.initial ∗ A.isApp names ∗
      (Contract.ofApp A names).inv [] := by
  imod ghostVar_alloc (GF := GF) ([] : List Event) with ⟨%historyName, Hh⟩
  imod ghostVar_alloc (GF := GF) A.initial with ⟨%stateName, Hs⟩
  imod ghost_map_alloc_empty (GF := GF) (K := ReqId) (V := Request × List A.Result)
    with ⟨%logName, HM⟩
  icases (ghostVar_split_half historyName 1 ([] : List Event)).1 $$ Hh with ⟨Hh, Hh'⟩
  icases (ghostVar_split_half stateName 1 A.initial).1 $$ Hs with ⟨Hs, Hs'⟩
  imod inv_alloc appN ⊤ (A.body (GF := GF) ⟨historyName, stateName, logName⟩)
    $$ [Hh' Hs' HM] with #Hinv
  · inext
    unfold App.body
    iexists [], A.initial, ∅
    iframe Hh' Hs' HM
    ipureintro
    exact ⟨⟨[], .start, rfl⟩, fun _ h => absurd rfl h⟩
  imodintro
  iexists ⟨historyName, stateName, logName⟩
  rw [ofApp_inv]
  unfold App.modelState App.isApp
  iframe Hs Hh Hinv

/-- The main theorem: at any moment, the HTTP history computed from the network's record is
well-formed, and the model `A` produces it. -/
theorem ofApp_good (limits : Limits) (networkHistory : List NetEvent) :
    ⊢ httpInv (GF := GF) limits (Contract.ofApp A names).toOrdered -∗
      A.isApp names -∗
      tcpHalf (extGlobalGS tcpExt) networkHistory ={⊤, ∅}=∗
      ⌜Wf (httpOf limits networkHistory) ∧ A.Produces (httpOf limits networkHistory)⌝ := by
  iintro #Hinv #Happ Hnet
  iapply httpInv_good limits _ A.Produces ∅ networkHistory $$ Hinv [] Hnet
  rw [Contract.toOrdered_inv, ofApp_inv]
  iintro ⟨>Hh, -⟩
  unfold App.isApp
  imod inv_acc (E := ⊤ ∖ ↑httpN) (N := appN) appN_sub $$ Happ with ⟨>Hbody, -⟩
  unfold App.body
  icases Hbody with ⟨%H, %state, %log, Hh', -, -, ⟨%trace, %Hrun, %HT⟩, -⟩
  icases ghostVar_agree _ _ _ _ _ $$ Hh Hh' with %Heq
  subst Heq
  iapply fupd_mask_intro_discard Std.LawfulSet.empty_subset
  ipureintro
  exact ⟨trace, state, _, Hrun, HT⟩

end app

end Wandler
