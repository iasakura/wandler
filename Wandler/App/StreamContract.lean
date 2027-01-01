/-
The contract of a model whose handlers may send their response in parts.

`PartsContract.ofApp` is `Contract.ofApp` for handlers that may call `Flush`. Its invariant is that
clients have seen `stream`, the history with the parts of responses, in one run of the model
(`App.ProducesStream`). `StreamContract.ofApp` is the same for `Serve`. A handler commits the
actions of its procedure as any other (`App.commit`). To send what it has written before the last
action, it shows that the rest can be done at once, with a response that begins with that
(`App.MayShow`).

The main theorems are `ofApp_stream_good`, for `Serve`, and `ofApp_stream_good_all`, for `ServeAll`.
-/
module

public import Wandler.App.Wire
public import Wandler.Framework.All

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Wandler

open Perennial Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

section app
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable (A : App) [Pos.Countable A.State] [Pos.Countable A.Result] (names : AppNames)

/-! ## The model says what is left to do -/

/-- Half of `A.remaining`. Who has this knows what is left to do for `requestId`, and nobody can go
on with it. -/
def App.remainingHalf (requestId : ReqId) (procedure : Procedure A.Action A.Result) : IProp GF :=
  iprop(∃ (request : Request) (results : List A.Result),
    requestId ↪[names.log]{#(1 : Qp).half} (request, results) ∗
    ⌜(A.procedure request).replay results = some procedure⌝)

theorem App.remaining_halves (requestId : ReqId) (procedure : Procedure A.Action A.Result) :
    A.remaining (GF := GF) names requestId procedure ⊢
      A.remainingHalf names requestId procedure ∗ A.remainingHalf names requestId procedure := by
  unfold App.remaining App.remainingHalf
  iintro ⟨%request, %results, Hi, %Hp⟩
  icases (ghostMapElem_halves _ _ _).1 $$ Hi with ⟨Hi, Hi'⟩
  isplitl [Hi]
  · iexists request, results
    iframe Hi
    ipureintro; exact Hp
  · iexists request, results
    iframe Hi'
    ipureintro; exact Hp

theorem App.remaining_of_halves (requestId : ReqId)
    (procedure procedure' : Procedure A.Action A.Result) :
    A.remainingHalf (GF := GF) names requestId procedure ∗
      A.remainingHalf names requestId procedure' ⊢ A.remaining names requestId procedure := by
  unfold App.remaining App.remainingHalf
  iintro ⟨⟨%request, %results, Hi, %Hp⟩, ⟨%request', %results', Hi', -⟩⟩
  icases ghostMapElem_agree _ _ _ _ _ _ $$ Hi Hi' with %same
  rw [← same]
  iexists request, results
  isplitl
  · iapply (ghostMapElem_halves _ _ _).2
    iframe Hi Hi'
  · ipureintro; exact Hp

/-! ## The contract -/

/-- A part leaves of a response that the model could give now. -/
theorem App.record_part (H : List Event) (stream : List StreamEvent) (i : ReqId)
    (part : StreamEvent) (P : IProp GF)
    (could : ∀ log : A.Log, ⊢ ghostMapAuth names.log 1 log -∗ P -∗
      ⌜∀ trace state, A.Run trace state log.pending → httpEvents trace = H →
        ∃ response, A.CouldAnswer trace i response ∧
          NextPart stream i (response.onWire (methodIn H i)) part⌝) :
    ⊢ A.record names H stream -∗ P ={⊤ ∖ ↑httpN}=∗ A.record names H (stream ++ [part]) ∗ P := by
  unfold App.record App.isApp
  iintro ⟨Hh, Hp, #Hinv⟩ HP
  imod inv_acc (E := ⊤ ∖ ↑httpN) (N := appN) appN_sub $$ Hinv with ⟨>Hbody, Hclose⟩
  unfold App.body
  icases Hbody with
    ⟨%H₁, %stream₁, %state, %log, Hh', Hp', Hs, HM, ⟨%trace, %Hrun, %HT, %Hshows⟩, %Hdom⟩
  icases ghostVar_agree _ _ _ _ _ $$ Hh Hh' with %Heq
  subst Heq
  icases ghostVar_agree _ _ _ _ _ $$ Hp Hp' with %Heq
  subst Heq
  icases could log $$ HM HP with %could
  imod ghostVar_update_halves (stream ++ [part]) _ _ _ $$ Hp Hp' with ⟨Hp, Hp'⟩
  imod Hclose $$ [Hh' Hp' Hs HM] with -
  · inext
    iexists H, stream ++ [part], state, log
    iframe Hh' Hp' Hs HM
    ipureintro
    obtain ⟨response, could, next⟩ := could trace state Hrun HT
    exact ⟨⟨trace, Hrun, HT, .partLeaves Hshows could (HT ▸ next)⟩, Hdom⟩
  imodintro
  iframe Hh Hp Hinv HP

/-- What the handler of `requestId` has that gives `answer`, as far as it is known. If `ended`, this
is the whole response, and nothing else is left to do. If not, the client may have what is in
`answer` already. -/
def App.answering (requestId : ReqId) (answer : Response) (ended : Bool) : IProp GF :=
  if ended then A.remaining names requestId (.respond answer)
  else iprop(∃ procedure, A.remainingHalf names requestId procedure ∗
    ⌜A.MayShow procedure answer⌝)

theorem App.answering_left (i : ReqId) (answer : Response) (ended : Bool) (log : A.Log) :
    ⊢ ghostMapAuth names.log 1 log -∗ A.answering (GF := GF) names i answer ended -∗
      ⌜∃ procedure, log.pending i = some procedure ∧ A.MayShow procedure answer⌝ := by
  unfold App.answering App.remaining App.remainingHalf
  iintro HM Hanswer
  cases ended with
  | true =>
    simp only [↓reduceIte]
    icases Hanswer with ⟨%request, %results, Hi, %Hp⟩
    icases Perennial.ghost_map_lookup $$ HM Hi with %HM
    ipureintro
    exact ⟨_, by unfold App.Log.pending; rw [HM]; exact Hp, App.mayShow_respond answer⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    icases Hanswer with ⟨%procedure, ⟨%request, %results, Hi, %Hp⟩, %shows⟩
    icases Perennial.ghost_map_lookup $$ HM Hi with %HM
    ipureintro
    exact ⟨_, by unfold App.Log.pending; rw [HM]; exact Hp, shows⟩

/-- The contract of an application whose specification is the model `A`, for handlers that may send
their response in parts. What clients have seen is what `A` shows in one run. It does not use the
order of HTTP/1.1. -/
def PartsContract.ofApp : PartsContract GF where
  inv stream := iprop(∃ history, A.record names history stream ∗ ⌜wire history = wholeOf stream⌝)
  pre requestId request := A.remaining names requestId (A.procedure request)
  progress requestId request response ended := iprop(∃ answer : Response,
    ⌜response = answer.onWire request.method⌝ ∗ A.answering names requestId answer ended)
  on_req stream i r wf := by
    iintro ⟨%H, HC, %onWire⟩
    have arrives : wire (H ++ [.req i r]) = wire H ++ [.req i r] := wire_snoc H (.req i r)
    rw [← onWire, ← arrives, wf_wire] at wf
    imod A.record_req names H stream i r wf $$ HC with ⟨HC, Hi⟩
    imodintro
    iframe Hi
    iexists H ++ [.req i r]
    iframe HC
    ipureintro
    rw [wholeOf_snoc_whole, ← onWire, arrives]
  on_part stream i r response ended part wf arrived next := by
    iintro ⟨%H, HC, %onWire⟩ ⟨%answer, %same, Hanswer⟩
    subst same
    rw [← onWire] at wf arrived
    have method : methodIn H i = r.method :=
      methodIn_req ((wf_wire H).1 ((wf_snoc _ _).1 wf).1) (mem_wire_req.1 arrived)
    imod A.record_part names H stream i part _ ?_ $$ HC Hanswer with ⟨HC, Hanswer⟩
    · intro log
      iintro HM Hanswer
      icases A.answering_left names i answer ended log $$ HM Hanswer with %left
      ipureintro
      obtain ⟨procedure, left, shows⟩ := left
      intro trace state run _
      obtain ⟨whole, completes, head, begins⟩ := shows state
      exact ⟨whole, completes.couldAnswer run left,
        by rw [method]; exact next.of_begins r.method head begins⟩
    imodintro
    isplitl [HC]
    · iexists H
      iframe HC
      ipureintro
      rw [onWire, next.wholeOf_snoc]
    · iexists answer
      iframe Hanswer
      ipureintro; rfl
  on_resp stream i r response wf arrived _ := by
    iintro ⟨%H, HC, %onWire⟩ ⟨%answer, %same, Hanswer⟩
    subst same
    rw [← onWire] at wf arrived
    have method : methodIn H i = r.method :=
      methodIn_req ((wf_wire H).1 ((wf_snoc _ _).1 wf).1) (mem_wire_req.1 arrived)
    unfold App.answering
    rw [ite_eq_left rfl]
    imod A.record_resp names H stream i answer $$ HC Hanswer with HC
    rw [method]
    imodintro
    iexists H ++ [.resp i answer]
    iframe HC
    ipureintro
    rw [wholeOf_snoc_whole, ← onWire, wire_snoc, wireEvent, method]
  on_bad stream i why _ := by
    iintro ⟨%H, HC, %onWire⟩
    imod A.record_bad names H stream i why $$ HC with HC
    imodintro
    iexists H ++ [.bad i why]
    iframe HC
    ipureintro
    rw [wholeOf_snoc_whole, ← onWire, wire_snoc]
    rfl
  on_refuse_part stream i why part wf arrived next := by
    iintro ⟨%H, HC, %onWire⟩
    rw [← onWire] at wf arrived
    have wfH : Wf H := (wf_wire H).1 ((wf_snoc _ _).1 wf).1
    have arrived := mem_wire_bad.1 arrived
    imod A.record_part names H stream i part iprop(True) ?_ $$ HC [] with ⟨HC, -⟩
    · intro log
      iintro - -
      ipureintro
      intro trace state run same
      refine ⟨.refusal why, ⟨[], _, _, by simp, by
        simpa using run.refusalLeaves (requestId := i) (why := why) (same ▸ arrived)⟩, ?_⟩
      rw [methodIn_bad wfH arrived,
        show (Response.refusal why).onWire [] = .refusal why by cases why <;> decide]
      exact next
    · itrivial
    imodintro
    iexists H
    iframe HC
    ipureintro
    rw [onWire, next.wholeOf_snoc]
  on_refuse stream i why wf arrived _ := by
    iintro ⟨%H, HC, %onWire⟩
    rw [← onWire] at wf arrived
    have wfH : Wf H := (wf_wire H).1 ((wf_snoc _ _).1 wf).1
    have arrived := mem_wire_bad.1 arrived
    imod A.record_refuse names H stream i why wfH arrived $$ HC with HC
    imodintro
    iexists H ++ [.resp i (.refusal why)]
    iframe HC
    ipureintro
    rw [wholeOf_snoc_whole, ← onWire, wire_refuse wfH arrived]

/-- The same contract for a server of HTTP/1.1. -/
def StreamContract.ofApp : StreamContract GF := (PartsContract.ofApp A names).toStream

theorem PartsContract.ofApp_inv (stream : List StreamEvent) :
    (PartsContract.ofApp (GF := GF) A names).inv stream =
      iprop(∃ history, A.record names history stream ∗ ⌜wire history = wholeOf stream⌝) := rfl

/-- At the start, there is nothing that clients have seen. -/
theorem PartsContract.ofApp_start :
    (Contract.ofApp (GF := GF) A names).inv [] ⊢ (PartsContract.ofApp A names).inv [] := by
  rw [PartsContract.ofApp_inv,
    show (Contract.ofApp (GF := GF) A names).inv [] = A.record names [] [] from rfl]
  iintro HC
  iexists []
  isplitl
  · iexact HC
  · ipureintro; rfl

theorem StreamContract.ofApp_start :
    (Contract.ofApp (GF := GF) A names).inv [] ⊢ (StreamContract.ofApp A names).inv [] :=
  PartsContract.ofApp_start A names

/-! ## The main theorem -/

/-- The history of whole messages is what clients may see of a server for `A`. -/
theorem App.ProducesStream.onWire (produces : A.ProducesStream stream) :
    A.ProducesOnWire (wholeOf stream) := by
  obtain ⟨trace, state, pending, run, shows⟩ := produces
  exact ⟨_, ⟨trace, state, pending, run, rfl⟩, shows.wholeOf_eq.symm⟩

/-- Each part is the beginning of a response that `A` could have given when it left. -/
theorem App.ProducesStream.partsFit (produces : A.ProducesStream stream) :
    PartsFit A.ProducesOnWire stream := by
  rintro before part after rfl
  rw [List.append_cons] at produces
  obtain ⟨trace, _, _, -, shows⟩ := produces.before
  cases part with
  | whole _ => trivial
  | head _ _ | data _ _ =>
    obtain ⟨traceBefore, -, requestId, response, -, shows, could, next⟩ :=
      shows.last_part (by rintro _ ⟨⟩)
    refine next.fits ?_
    rw [shows.wholeOf_eq]
    exact ⟨_, could.produces, by rw [wire_snoc]; rfl⟩

/-- What the contract of `A` holds of a history with parts: one run of the model `A` explains it.
Both versions of the framework's invariant hold this. -/
theorem ofApp_stream_produces (stream : List StreamEvent) :
    ⊢ A.isApp (GF := GF) names -∗
      ▷ (PartsContract.ofApp A names).inv stream ={⊤ ∖ ↑httpN, ∅}=∗ ⌜A.ProducesStream stream⌝ := by
  rw [PartsContract.ofApp_inv]
  unfold App.record App.isApp
  iintro #Happ ⟨%history, ⟨>Hh, >Hp, -⟩, -⟩
  imod inv_acc (E := ⊤ ∖ ↑httpN) (N := appN) appN_sub $$ Happ with ⟨>Hbody, -⟩
  unfold App.body
  icases Hbody with
    ⟨%H, %stream, %state, %log, -, Hp', -, -, ⟨%trace, %Hrun, -, %Hshows⟩, -⟩
  icases ghostVar_agree _ _ _ _ _ $$ Hp Hp' with %Heq
  subst Heq
  iapply fupd_mask_intro_discard Std.LawfulSet.empty_subset
  ipureintro
  exact ⟨trace, state, _, Hrun, Hshows⟩

/-- At any moment, the HTTP history computed from the network's record is well-formed, and one run
of the model `A` explains it with the parts of responses that have left. -/
theorem ofApp_stream_good (limits : Limits) (networkHistory : List NetEvent) :
    ⊢ streamInv (GF := GF) limits (StreamContract.ofApp A names) -∗
      A.isApp names -∗
      tcpHalf (extGlobalGS tcpExt) networkHistory ={⊤, ∅}=∗
      ⌜Wf (httpOf limits networkHistory) ∧ A.ProducesStream (streamOf limits networkHistory)⌝ := by
  iintro #Hinv #Happ Hnet
  iapply streamInv_good limits _ A.ProducesStream ∅ networkHistory $$ Hinv [] Hnet
  rw [show (StreamContract.ofApp A names).inv = (PartsContract.ofApp A names).inv from rfl]
  iapply ofApp_stream_produces A names $$ Happ

/-- `ofApp_stream_good`, for the invariant that `ServeAll` keeps. -/
theorem ofApp_stream_good_all (limits : Limits) (networkHistory : List NetEvent) :
    ⊢ streamInvAll (GF := GF) limits (PartsContract.ofApp A names) -∗
      A.isApp names -∗
      tcpHalf (extGlobalGS tcpExt) networkHistory ={⊤, ∅}=∗
      ⌜Wf (historyOf limits H2.hpack networkHistory) ∧
        A.ProducesStream (streamAllOf limits H2.hpack networkHistory)⌝ := by
  iintro #Hinv #Happ Hnet
  iapply streamInvAll_good limits _ A.ProducesStream ∅ networkHistory $$ Hinv [] Hnet
  iapply ofApp_stream_produces A names $$ Happ

end app

end Wandler
