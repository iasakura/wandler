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
public import Wandler.App.Parts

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
  stream : GName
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

/-- What the invariant of the model holds: some run of the model has the HTTP history of the server,
`history`, and ends in the current state, with what the handlers have left to do. While it goes on,
clients see `stream`. -/
def App.body : IProp GF :=
  iprop(∃ (history : List Event) (stream : List StreamEvent) (state : A.State) (log : A.Log),
    ghostVar names.history (1 : Qp).half history ∗
    ghostVar names.stream (1 : Qp).half stream ∗
    ghostVar names.state (1 : Qp).half state ∗
    ghostMapAuth names.log 1 log ∗
    ⌜∃ trace : List (TraceItem A), A.Run trace state log.pending ∧ httpEvents trace = history ∧
      A.Shows trace stream⌝ ∗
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
  icases Hbody with
    ⟨%H, %stream, %state, %log, Hh, Hp, Hs', HM, ⟨%trace, %Hrun, %HT, %Hshows⟩, %Hdom⟩
  icases ghostVar_agree _ _ _ _ _ $$ Hs Hs' with %Heq
  subst Heq
  icases Perennial.ghost_map_lookup $$ HM Hi with %HM
  imod ghostVar_update_halves stateAfter _ _ _ $$ Hs Hs' with ⟨Hs, Hs'⟩
  imod Perennial.ghost_map_update ((request, results ++ [result]) : Request × List A.Result)
    $$ HM Hi with ⟨HM, Hi⟩
  have hR : log.pending requestId = some (.perform action next) := by
    unfold App.Log.pending; rw [HM]; exact Hp
  have hp' := Procedure.replay_snoc result Hp
  imod Hclose $$ [Hh Hp Hs' HM] with -
  · inext
    iexists H, stream, stateAfter, log.insert requestId (request, results ++ [result])
    iframe Hh Hp Hs' HM
    ipureintro
    refine ⟨?_, fun j hj => ?_⟩
    · rw [App.Log.pending_insert, hp']
      exact ⟨_, .actionHappens Hrun hR allowed, by
        rw [httpEvents_append, HT, httpEvents_action, List.append_nil],
        .unseenHappens _ Hshows rfl⟩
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
  icases Hbody with
    ⟨%H, %stream, %state, %log, Hh, Hp, Hs', HM, ⟨%trace, %Hrun, %HT, %Hshows⟩, %Hdom⟩
  icases ghostVar_agree _ _ _ _ _ $$ Hs Hs' with %Heq
  subst Heq
  imod ghostVar_update_halves stateAfter _ _ _ $$ Hs Hs' with ⟨Hs, Hs'⟩
  imod Hclose $$ [Hh Hp Hs' HM] with -
  · inext
    iexists H, stream, stateAfter, log
    iframe Hh Hp Hs' HM
    ipureintro
    exact ⟨⟨_, .environmentActs Hrun allowed, by
      rw [httpEvents_append, HT, httpEvents_environment, List.append_nil],
      .unseenHappens _ Hshows rfl⟩, Hdom⟩
  imodintro
  iframe Hs

/-- The HTTP history is `history`, as the handlers answered, and clients have seen `stream`. The
contract of `A` keeps this, and the invariant of the model agrees with it. -/
def App.record (history : List Event) (stream : List StreamEvent) : IProp GF :=
  iprop(ghostVar names.history (1 : Qp).half history ∗ ghostVar names.stream (1 : Qp).half stream ∗
    A.isApp names)

/-- One HTTP event that the model allows, and what it does to the log. The four updates below are
instances. -/
theorem App.event (H : List Event) (stream : List StreamEvent) (event : Event)
    (Before After : IProp GF)
    (hstep : ∀ log : A.Log,
      (∀ requestId, log.lookup requestId ≠ none → ∃ request, .req requestId request ∈ H) →
      ⊢ ghostMapAuth names.log 1 log -∗ Before ==∗ ∃ log' : A.Log,
        ghostMapAuth names.log 1 log' ∗ After ∗
        ⌜(∀ trace state, A.Run trace state log.pending → httpEvents trace = H →
            A.Run (trace ++ [.http event]) state log'.pending) ∧
          ∀ requestId, log'.lookup requestId ≠ none →
            ∃ request, .req requestId request ∈ H ++ [event]⌝) :
    ⊢ A.record names H stream -∗ Before ={⊤ ∖ ↑httpN}=∗
      A.record names (H ++ [event]) (stream ++ [.whole (wireEvent H event)]) ∗ After := by
  unfold App.record App.isApp
  iintro ⟨Hh, Hp, #Hinv⟩ HB
  imod inv_acc (E := ⊤ ∖ ↑httpN) (N := appN) appN_sub $$ Hinv with ⟨>Hbody, Hclose⟩
  unfold App.body
  icases Hbody with
    ⟨%H₁, %stream₁, %state, %log, Hh', Hp', Hs, HM, ⟨%trace, %Hrun, %HT, %Hshows⟩, %Hdom⟩
  icases ghostVar_agree _ _ _ _ _ $$ Hh Hh' with %Heq
  subst Heq
  icases ghostVar_agree _ _ _ _ _ $$ Hp Hp' with %Heq
  subst Heq
  imod ghostVar_update_halves (H ++ [event]) _ _ _ $$ Hh Hh' with ⟨Hh, Hh'⟩
  imod ghostVar_update_halves (stream ++ [.whole (wireEvent H event)]) _ _ _ $$ Hp Hp'
    with ⟨Hp, Hp'⟩
  imod hstep log Hdom $$ HM HB with ⟨%log', HM, HA, %Hrun', %Hdom'⟩
  imod Hclose $$ [Hh' Hp' Hs HM] with -
  · inext
    iexists H ++ [event], stream ++ [.whole (wireEvent H event)], state, log'
    iframe Hh' Hp' Hs HM
    ipureintro
    exact ⟨⟨_, Hrun' _ _ Hrun HT, by rw [httpEvents_append, HT, httpEvents_http],
      HT ▸ .eventHappens event Hshows⟩, Hdom'⟩
  imodintro
  iframe Hh Hp Hinv HA

/-- A request arrives: its handler gets the procedure of the request. -/
theorem App.record_req (H : List Event) (stream : List StreamEvent) (i : ReqId) (r : Request)
    (wf : Wf (H ++ [.req i r])) :
    ⊢ A.record (GF := GF) names H stream ={⊤ ∖ ↑httpN}=∗
      A.record names (H ++ [.req i r]) (stream ++ [.whole (.req i r)]) ∗
        A.remaining names i (A.procedure r) := by
  rw [show StreamEvent.whole (.req i r) = .whole (wireEvent H (.req i r)) from rfl]
  iintro HC
  iapply A.event names H stream (.req i r) iprop(True) _ ?_ $$ HC []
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

/-- A response leaves: its handler had nothing else left to do. -/
theorem App.record_resp (H : List Event) (stream : List StreamEvent) (i : ReqId) (v : Response) :
    ⊢ A.record (GF := GF) names H stream -∗ A.remaining names i (.respond v) ={⊤ ∖ ↑httpN}=∗
      A.record names (H ++ [.resp i v])
        (stream ++ [.whole (.resp i (v.onWire (methodIn H i)))]) := by
  rw [show StreamEvent.whole (.resp i (v.onWire (methodIn H i))) =
    .whole (wireEvent H (.resp i v)) from rfl]
  iintro HC Hpost
  ihave Hdone : iprop(|={⊤ ∖ ↑httpN}=> A.record names (H ++ [.resp i v])
      (stream ++ [.whole (wireEvent H (.resp i v))]) ∗ True) $$ [HC Hpost]
  · iapply A.event names H stream (.resp i v) _ iprop(True) ?_ $$ HC Hpost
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

/-- Bytes that the framework refuses arrive. -/
theorem App.record_bad (H : List Event) (stream : List StreamEvent) (i : ReqId) (why : Refusal) :
    ⊢ A.record (GF := GF) names H stream ={⊤ ∖ ↑httpN}=∗
      A.record names (H ++ [.bad i why]) (stream ++ [.whole (.bad i why)]) := by
  rw [show StreamEvent.whole (.bad i why) = .whole (wireEvent H (.bad i why)) from rfl]
  iintro HC
  ihave Hdone : iprop(|={⊤ ∖ ↑httpN}=> A.record names (H ++ [.bad i why])
      (stream ++ [.whole (wireEvent H (.bad i why))]) ∗ True) $$ [HC]
  · iapply A.event names H stream (.bad i why) iprop(True) iprop(True) ?_ $$ HC []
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

/-- The framework's answer to them leaves. -/
theorem App.record_refuse (H : List Event) (stream : List StreamEvent) (i : ReqId) (why : Refusal)
    (wf : Wf H) (hb : .bad i why ∈ H) :
    ⊢ A.record (GF := GF) names H stream ={⊤ ∖ ↑httpN}=∗
      A.record names (H ++ [.resp i (.refusal why)])
        (stream ++ [.whole (.resp i (.refusal why))]) := by
  iintro HC
  ihave Hdone : iprop(|={⊤ ∖ ↑httpN}=> A.record names (H ++ [.resp i (.refusal why)])
      (stream ++ [.whole (wireEvent H (.resp i (.refusal why)))]) ∗ True) $$ [HC]
  · iapply A.event names H stream (.resp i (.refusal why)) iprop(True) iprop(True) ?_ $$ HC []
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
  rw [show wireEvent H (.resp i (.refusal why)) = .resp i (.refusal why) from
    List.singleton_inj.1 (List.append_cancel_left ((wire_snoc H _).symm.trans (wire_refuse wf hb)))]
  iexact HC

/-- The contract of an application whose specification is the model `A`. It does not use the order
of the requests of a connection, so it is one for every version of HTTP. Clients see whole messages.
What they see of their parts follows from the contract (`OrderedContract.toStream`). -/
def Contract.ofApp : Contract GF where
  inv history := A.record names history ((wire history).map StreamEvent.whole)
  pre requestId request := A.remaining names requestId (A.procedure request)
  post requestId _ response := A.remaining names requestId (.respond response)
  on_req H i r wf := by
    rw [wire_snoc, List.map_append]
    exact A.record_req names H _ i r wf
  on_resp H i r v wf hr := by
    rw [wire_snoc, List.map_append]
    exact A.record_resp names H _ i v
  on_bad H i why wf := by
    rw [wire_snoc, List.map_append]
    exact A.record_bad names H _ i why
  on_refuse H i why wf hb := by
    have wf := ((wf_snoc _ _).1 wf).1
    rw [wire_refuse wf hb, List.map_append]
    exact A.record_refuse names H _ i why wf hb

theorem ofApp_inv (H : List Event) : (Contract.ofApp (GF := GF) A names).inv H =
    iprop(ghostVar names.history (1 : Qp).half H ∗
      ghostVar names.stream (1 : Qp).half ((wire H).map StreamEvent.whole) ∗ A.isApp names) := rfl

/-- When the server starts, there are resources for the empty history and the model's initial
state. The caller keeps `isApp`, for the handlers' proofs and for `ofApp_good`. -/
theorem App.start :
    ⊢ |={⊤}=> ∃ names : AppNames,
      A.modelState (GF := GF) names A.initial ∗ A.isApp names ∗
      (Contract.ofApp A names).inv [] := by
  imod ghostVar_alloc (GF := GF) ([] : List Event) with ⟨%historyName, Hh⟩
  imod ghostVar_alloc (GF := GF) ([] : List StreamEvent) with ⟨%streamName, Hp⟩
  imod ghostVar_alloc (GF := GF) A.initial with ⟨%stateName, Hs⟩
  imod ghost_map_alloc_empty (GF := GF) (K := ReqId) (V := Request × List A.Result)
    with ⟨%logName, HM⟩
  icases (ghostVar_split_half historyName 1 ([] : List Event)).1 $$ Hh with ⟨Hh, Hh'⟩
  icases (ghostVar_split_half streamName 1 ([] : List StreamEvent)).1 $$ Hp with ⟨Hp, Hp'⟩
  icases (ghostVar_split_half stateName 1 A.initial).1 $$ Hs with ⟨Hs, Hs'⟩
  imod inv_alloc appN ⊤ (A.body (GF := GF) ⟨historyName, streamName, stateName, logName⟩)
    $$ [Hh' Hp' Hs' HM] with #Hinv
  · inext
    unfold App.body
    iexists [], [], A.initial, ∅
    iframe Hh' Hp' Hs' HM
    ipureintro
    exact ⟨⟨[], .start, rfl, .start⟩, fun _ h => absurd rfl h⟩
  imodintro
  iexists ⟨historyName, streamName, stateName, logName⟩
  rw [ofApp_inv]
  unfold App.modelState App.isApp
  rw [show (wire []).map StreamEvent.whole = [] from rfl]
  iframe Hs Hh Hp Hinv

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
  icases Hbody with ⟨%H, %stream, %state, %log, Hh', -, -, -, ⟨%trace, %Hrun, %HT, -⟩, -⟩
  icases ghostVar_agree _ _ _ _ _ $$ Hh Hh' with %Heq
  subst Heq
  iapply fupd_mask_intro_discard Std.LawfulSet.empty_subset
  ipureintro
  exact ⟨trace, state, _, Hrun, HT⟩

end app

end Wandler
