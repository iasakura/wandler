/-
Models of applications that read the body of a request while it arrives (`ServeUploads`).

The model of such an application is an `App`, as that of any other. It says what a complete request
does, and does not know in which pieces the request arrived. What a handler may answer before it has
read all of the request follows from the model: an answer that the model gives whatever the rest of
the request is (`App.AnswersEarly`).

`HttpServer.uploads` is the kind of server of `ServeUploads`. So what is proved for every kind of
server (`HttpServer`, `Wandler/App/Server.lean`) holds for these applications too, also with their state
in a database.
-/
module

public import Wandler.App.Adequacy
public import Wandler.App.StreamContract
public import Wandler.App.Uploads

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Wandler

open Perennial Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

/-- `A` answers each request that begins with `seen` with `answer`, and does nothing else for it. So
this is the right answer when `seen` has arrived, whatever the rest of the request will be. -/
def App.AnswersEarly (A : App) (seen : Request) (answer : Response) : Prop :=
  ∀ r : Request, seen.Begins r → A.procedure r = .respond answer

/-- The responses to requests that are not complete are right: each part that has left, also the last
one, belongs to an answer that `A` gives to each request that begins with what had arrived. -/
def App.EarlyRight (A : App) (uploads : List UploadEvent) : Prop :=
  ∀ (i : ReqId) (left : Seen), .early i left ∈ uploads →
    ∃ (r : Request) (answer : Response), arrivedIn uploads i = some r ∧
      A.AnswersEarly r answer ∧ left.LeftOf (answer.onWire r.method)

/-- What clients see is what `A` produces: one run of `A` explains the complete requests and what has
left of the responses to them, and the responses to the other requests are right. -/
def App.ProducesUploads (A : App) (uploads : List UploadEvent) : Prop :=
  A.ProducesStream (streamIn uploads) ∧ A.EarlyRight uploads

theorem App.AnswersEarly.grows {A : App} {seen r : Request} {answer : Response}
    (h : A.AnswersEarly seen answer) (more : seen.Begins r) : A.AnswersEarly r answer :=
  fun whole begins => h whole (more.trans begins)

namespace App.EarlyRight
variable {A : App} {uploads : List UploadEvent}

theorem nil : A.EarlyRight [] := by intro i left h; cases h

theorem stream (h : A.EarlyRight uploads) (event : StreamEvent) :
    A.EarlyRight (uploads ++ [.stream event]) := by
  intro i left had
  obtain ⟨r, answer, arrived, right⟩ := h i left (by simpa using had)
  refine ⟨r, answer, ?_, right⟩
  rw [arrivedIn_append, show arrivedIn [.stream event] i = none from arrivedIn_stream [event] i]
  exact arrived

theorem arriving (h : A.EarlyRight uploads) (i : ReqId) (r : Request)
    (grows : ∀ before, arrivedIn uploads i = some before → before.Begins r) :
    A.EarlyRight (uploads ++ [.arriving i r]) := by
  intro j left had
  obtain ⟨r', answer, arrived, right, leftOf⟩ := h j left (by simpa using had)
  rw [arrivedIn_append]
  by_cases this : i = j
  · subst this
    have more := grows r' arrived
    refine ⟨r, answer, by simp [arrivedIn], right.grows more, ?_⟩
    rw [show r.method = r'.method by rw [← more.1]]
    exact leftOf
  · exact ⟨r', answer, by simpa [arrivedIn, this] using arrived, right, leftOf⟩

theorem answer_early (h : A.EarlyRight uploads) (i : ReqId) (r : Request) (answer : Response)
    (left : Seen) (arrived : arrivedIn uploads i = some r) (right : A.AnswersEarly r answer)
    (leftOf : left.LeftOf (answer.onWire r.method)) :
    A.EarlyRight (uploads ++ [.early i left]) := by
  intro j left' had
  rw [arrivedIn_append, show arrivedIn [.early i left] j = none by simp [arrivedIn]]
  rcases List.mem_append.1 had with had | had
  · exact h j left' had
  · obtain ⟨rfl, rfl⟩ : j = i ∧ left' = left := by simpa using had
    exact ⟨r, answer, arrived, right, leftOf⟩

end App.EarlyRight

section contract
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable (A : App) [Pos.Countable A.State] [Pos.Countable A.Result] (names : AppNames)

theorem streamIn_snoc_stream (uploads : List UploadEvent) (event : StreamEvent) :
    streamIn (uploads ++ [.stream event]) = streamIn uploads ++ [event] := by
  rw [streamIn_append]; simp [streamIn]

theorem streamIn_snoc_early (uploads : List UploadEvent) (i : ReqId) (left : Seen) :
    streamIn (uploads ++ [.early i left]) = streamIn uploads := by
  rw [streamIn_append]; simp [streamIn]

theorem streamIn_snoc_arriving (uploads : List UploadEvent) (i : ReqId) (r : Request) :
    streamIn (uploads ++ [.arriving i r]) = streamIn uploads := by
  rw [streamIn_append]; simp [streamIn]

/-- The contract of an application whose specification is the model `A`, for handlers that read the
body of a request while it arrives. For complete requests it is `StreamContract.ofApp`: the handler
gets what it has to do for the request when it has read all of it. Before that it has nothing to do,
and it may give an answer that is right whatever follows. -/
def UploadContract.ofApp : UploadContract GF where
  inv uploads := iprop((StreamContract.ofApp A names).inv (streamIn uploads) ∗
    ⌜A.EarlyRight uploads⌝)
  queued requestId request := A.remaining names requestId (A.procedure request)
  pre requestId request := A.remaining names requestId (A.procedure request)
  progress := (StreamContract.ofApp A names).progress
  early _ seen response := iprop(⌜∃ answer : Response,
    A.AnswersEarly seen answer ∧ response = answer.onWire seen.method⌝)
  on_req uploads i r wf order := by
    rw [show A.remaining names i (A.procedure r) = (StreamContract.ofApp A names).queued i r from rfl]
    iintro ⟨HC, %right⟩
    imod (StreamContract.ofApp A names).on_req _ i r wf order $$ HC with ⟨HC, Hi⟩
    imodintro
    rw [streamIn_snoc_stream]
    iframe HC
    isplitr
    · ipureintro; exact right.stream _
    · iexact Hi
  on_turn uploads i r _ _ _ _ := by
    iintro HC Hi
    imodintro
    iframe HC Hi
  on_part uploads i r response ended part wf order arrived next := by
    iintro ⟨HC, %right⟩ Hi
    imod (StreamContract.ofApp A names).on_part _ i r response ended part wf order arrived next
      $$ HC Hi with ⟨HC, Hi⟩
    imodintro
    rw [streamIn_snoc_stream]
    iframe HC Hi
    ipureintro; exact right.stream _
  on_resp uploads i r response wf order arrived left := by
    iintro ⟨HC, %right⟩ Hi
    imod (StreamContract.ofApp A names).on_resp _ i r response wf order arrived left
      $$ HC Hi with HC
    imodintro
    rw [streamIn_snoc_stream]
    iframe HC
    ipureintro; exact right.stream _
  on_bad uploads i why wf order := by
    iintro ⟨HC, %right⟩
    imod (StreamContract.ofApp A names).on_bad _ i why wf order $$ HC with HC
    imodintro
    rw [streamIn_snoc_stream]
    iframe HC
    ipureintro; exact right.stream _
  on_refuse_part uploads i why part wf order arrived next := by
    iintro ⟨HC, %right⟩
    imod (StreamContract.ofApp A names).on_refuse_part _ i why part wf order arrived next
      $$ HC with HC
    imodintro
    rw [streamIn_snoc_stream]
    iframe HC
    ipureintro; exact right.stream _
  on_refuse uploads i why wf order arrived left := by
    iintro ⟨HC, %right⟩
    imod (StreamContract.ofApp A names).on_refuse _ i why wf order arrived left $$ HC with HC
    imodintro
    rw [streamIn_snoc_stream]
    iframe HC
    ipureintro; exact right.stream _
  on_arriving uploads i r _ grows := by
    iintro ⟨HC, %right⟩
    imodintro
    rw [streamIn_snoc_arriving]
    iframe HC
    ipureintro; exact right.arriving i r grows
  on_early uploads i seen r response left _ arrived begins leftOf := by
    iintro ⟨HC, %right⟩ %answers
    imodintro
    rw [streamIn_snoc_early]
    iframe HC
    isplitl
    · ipureintro
      obtain ⟨answer, answers, rfl⟩ := answers
      refine right.answer_early i r answer left arrived (answers.grows begins) ?_
      rw [show r.method = seen.method by rw [← begins.1]]
      exact leftOf
    · iright; ipureintro; exact answers
  on_decided uploads i seen r response _ _ _ _ begins := by
    iintro HC Hi %answers
    obtain ⟨answer, answers, rfl⟩ := answers
    imodintro
    iframe HC
    rw [answers r begins,
      show (StreamContract.ofApp (GF := GF) A names).progress i r = fun response ended =>
        iprop(∃ answer : Response, ⌜response = answer.onWire r.method⌝ ∗
          A.answering names i answer ended) from rfl]
    iexists answer
    isplitr
    · ipureintro
      rw [show r.method = seen.method by rw [← begins.1]]
    · unfold App.answering
      rw [ite_eq_left rfl]
      iexact Hi

theorem UploadContract.ofApp_inv (uploads : List UploadEvent) :
    (UploadContract.ofApp (GF := GF) A names).inv uploads =
      iprop((StreamContract.ofApp A names).inv (streamIn uploads) ∗ ⌜A.EarlyRight uploads⌝) := rfl

/-- At the start, there is nothing that clients have seen. -/
theorem UploadContract.ofApp_start :
    (Contract.ofApp (GF := GF) A names).inv [] ⊢ (UploadContract.ofApp A names).inv [] := by
  rw [UploadContract.ofApp_inv, show streamIn [] = [] from rfl]
  iintro HC
  isplitl
  · iapply StreamContract.ofApp_start A names $$ HC
  · ipureintro; exact .nil

/-- At any moment, the history of complete requests is well-formed and in the order of HTTP/1.1, and
what clients see is what `A` produces. -/
theorem ofApp_uploads_good (limits : Limits) (networkHistory : List NetEvent) :
    ⊢ uploadInv (GF := GF) limits (UploadContract.ofApp A names) -∗
      A.isApp names -∗
      tcpHalf (extGlobalGS tcpExt) networkHistory ={⊤, ∅}=∗
      ⌜Wf (wholeOf (streamIn (uploadsOf limits networkHistory))) ∧
        InOrder (wholeOf (streamIn (uploadsOf limits networkHistory))) ∧
        A.ProducesUploads (uploadsOf limits networkHistory)⌝ := by
  iintro #Hinv #Happ Hnet
  iapply uploadInv_good limits _ A.ProducesUploads ∅ networkHistory $$ Hinv [] Hnet
  rw [UploadContract.ofApp_inv,
    show (StreamContract.ofApp A names).inv = (PartsContract.ofApp A names).inv from rfl]
  iintro ⟨HC, >%right⟩
  imod ofApp_stream_produces A names $$ Happ HC with %produces
  imodintro
  ipureintro; exact ⟨produces, right⟩

end contract

/-- The server of `ServeUploads`, whose connections speak HTTP/1.1. -/
def HttpServer.uploads [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
    [GoGlobalContext] {GF : BundledGFunctors} (A : App) [Pos.Countable A.State]
    [Pos.Countable A.Result] (limits : Limits) : HttpServer GF A where
  history h := wholeOf (streamIn (uploadsOf limits h))
  Parts h := A.ProducesUploads (uploadsOf limits h)
  invariant names := uploadInv limits (UploadContract.ofApp A names)
  persistent _ := inferInstance
  start names := by
    iintro Hh Hinv
    ihave Hinv := UploadContract.ofApp_start A names $$ Hinv
    iapply uploadInv_alloc limits $$ Hh Hinv
  good names networkHistory := by
    iintro #Hinv #Happ Hnet
    imod ofApp_uploads_good A names limits networkHistory $$ Hinv Happ Hnet with %good
    imodintro
    ipureintro
    exact ⟨⟨good.1, good.2.2.1.onWire⟩, good.2.2⟩
  next _ _ _ := .rfl

/-! ## Adequacy -/

attribute [local instance] netExts netExtsSemantics netExtsInterp netExts_hasTcp

/-- If `program` is proved with the resources of the application `A` and the invariant that
`ServeUploads` keeps, then in each of its executions clients see what `A` produces
(`App.ProducesUploads`). No thread has panicked, and none is stuck. -/
theorem App.adequacy_uploads [GoGlobalContext] [lctx : GoLocalContext] (A : App)
    [Pos.Countable A.State] [Pos.Countable A.Result] (limits : Limits) (program : Expr)
    (proof : ∀ [hG : HeapGS .hasLC serverGF] (names : AppNames),
      hG.goose_localGS.goose_go_local_context = lctx →
      ⊢@{IProp serverGF} uploadInv limits (UploadContract.ofApp A names) -∗
        A.isApp names -∗
        A.modelState names A.initial -∗
        ownGoState ∅ -∗ WP program @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }})
    {history : List NetEvent} {threads : List Expr} {machine : CfgState}
    (execution : Execution program history threads machine) :
    (Wf (wholeOf (streamIn (uploadsOf limits history))) ∧
        A.ProducesUploads (uploadsOf limits history)) ∧
      ∀ thread ∈ threads, RealNotStuck thread machine ∧ ¬ UnrecoveredPanic thread :=
  have all := (HttpServer.uploads A limits).adequacy program proof execution
  ⟨⟨all.1.1.1, all.1.2⟩, all.2⟩

end Wandler
