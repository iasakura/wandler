/-
Applications that read the body of a request while it arrives (`ServeUploads`), and whose answers
depend on nothing but the request.

Such an application is given by two rules (`UploadRules`): what it may answer to a request that it
has read, and what it may answer to one of which it has read only the beginning. `Follows` says that
the answers in a history are right by these rules. `uploads_adequacy` turns a proof in Iris about a program
into this statement about each of its executions.
-/
module

public import Wandler.App.Adequacy
public import Wandler.Framework.Uploads
public import Wandler.Spec.Uploads

@[expose] public section

noncomputable section

namespace Wandler

open Perennial Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

/-- What an application may answer. -/
structure UploadRules where
  /-- It may answer `answer` to `r` when it has read all of it. -/
  whole : (r : Request) → (answer : Response) → Prop
  /-- It may answer `answer` when it has read only `seen`: the head, and the beginning of the body.
  The rest of the body may be anything. -/
  early : (seen : Request) → (answer : Response) → Prop

namespace UploadRules

/-- `answer` is right when the application has read only a part of what has arrived: `r`. -/
def Early (rules : UploadRules) (r : Request) (answer : Response) : Prop :=
  ∃ seen : Request, seen.Begins r ∧ rules.early seen answer

/-- `answer` is right for the complete request `r`. -/
def Right (rules : UploadRules) (r : Request) (answer : Response) : Prop :=
  rules.whole r answer ∨ rules.Early r answer

/-- The answers in `uploads` are right.

`whole` is about the responses to complete messages. Each is what clients see of a right answer to a
request, or the framework's own refusal of bytes that are no request. `early` is about the responses
to requests that were not complete. Each part that left, also the last one, belongs to an answer
that is right for what had arrived. Nothing is said about a response to a complete request while it
is incomplete. -/
structure Follows (rules : UploadRules) (uploads : List UploadEvent) : Prop where
  whole : ∀ (i : ReqId) (response : Response), .resp i response ∈ wholeOf (streamIn uploads) →
    (∃ (r : Request) (answer : Response), .req i r ∈ wholeOf (streamIn uploads) ∧
      rules.Right r answer ∧ response = answer.onWire r.method) ∨
    ∃ why : Refusal, .bad i why ∈ wholeOf (streamIn uploads) ∧ response = .refusal why
  early : ∀ (i : ReqId) (left : Seen), .early i left ∈ uploads →
    ∃ (r : Request) (answer : Response), arrivedIn uploads i = some r ∧ rules.Early r answer ∧
      left.LeftOf (answer.onWire r.method)

end UploadRules

theorem Request.Begins.trans {first second third : Request} (h : first.Begins second)
    (h' : second.Begins third) : first.Begins third := by
  obtain ⟨same, more⟩ := h
  obtain ⟨same', more'⟩ := h'
  exact ⟨by rw [← same'] ; rw [← same], more.trans more'⟩

theorem UploadRules.Early.grows {rules : UploadRules} {r r' : Request} {answer : Response}
    (h : rules.Early r answer) (more : r.Begins r') : rules.Early r' answer := by
  obtain ⟨seen, begins, right⟩ := h
  exact ⟨seen, begins.trans more, right⟩

namespace UploadRules.Follows
variable {rules : UploadRules} {uploads : List UploadEvent}

theorem nil : rules.Follows [] := ⟨by simp [streamIn, wholeOf], by simp⟩

/-- An event changes nothing unless it is a complete response, which has to be right. -/
theorem stream (h : rules.Follows uploads) (event : StreamEvent)
    (new : ∀ i response, event = .whole (.resp i response) →
      (∃ (r : Request) (answer : Response), .req i r ∈ wholeOf (streamIn uploads) ∧
        rules.Right r answer ∧ response = answer.onWire r.method) ∨
      ∃ why : Refusal, .bad i why ∈ wholeOf (streamIn uploads) ∧ response = .refusal why) :
    rules.Follows (uploads ++ [.stream event]) := by
  have more : ∀ e ∈ wholeOf (streamIn uploads),
      e ∈ wholeOf (streamIn (uploads ++ [.stream event])) := fun e had => by
    rw [streamIn_append, wholeOf_append]; exact List.mem_append_left _ had
  refine ⟨fun i response sent => ?_, fun i left had => ?_⟩
  · have from' : (∃ (r : Request) (answer : Response), .req i r ∈ wholeOf (streamIn uploads) ∧
        rules.Right r answer ∧ response = answer.onWire r.method) ∨
        ∃ why : Refusal, .bad i why ∈ wholeOf (streamIn uploads) ∧ response = .refusal why := by
      rw [streamIn_append, wholeOf_append] at sent
      rcases List.mem_append.1 sent with sent | sent
      · exact h.whole i response sent
      · refine new i response ?_
        cases event with
        | whole event => simpa [streamIn, wholeOf, eq_comm] using sent
        | head _ _ => simp [streamIn, wholeOf] at sent
        | data _ _ => simp [streamIn, wholeOf] at sent
    rcases from' with ⟨r, answer, had, right⟩ | ⟨why, had, same⟩
    · exact .inl ⟨r, answer, more _ had, right⟩
    · exact .inr ⟨why, more _ had, same⟩
  · have had : .early i left ∈ uploads := by simpa using had
    obtain ⟨r, answer, arrived, right⟩ := h.early i left had
    refine ⟨r, answer, ?_, right⟩
    rw [arrivedIn_append, show arrivedIn [.stream event] i = none from
      arrivedIn_stream [event] i]
    exact arrived

theorem arriving (h : rules.Follows uploads) (i : ReqId) (r : Request)
    (grows : ∀ before, arrivedIn uploads i = some before → before.Begins r) :
    rules.Follows (uploads ++ [.arriving i r]) := by
  have same : streamIn (uploads ++ [.arriving i r]) = streamIn uploads := by
    rw [streamIn_append]; simp [streamIn]
  refine ⟨by rw [same]; exact h.whole, fun j left had => ?_⟩
  have had : .early j left ∈ uploads := by simpa using had
  obtain ⟨r', answer, arrived, right, leftOf⟩ := h.early j left had
  rw [arrivedIn_append]
  by_cases this : i = j
  · subst this
    have more := grows r' arrived
    refine ⟨r, answer, by simp [arrivedIn], right.grows more, ?_⟩
    rw [show r.method = r'.method by rw [← more.1]]
    exact leftOf
  · exact ⟨r', answer, by simpa [arrivedIn, this] using arrived, right, leftOf⟩

theorem answer_early (h : rules.Follows uploads) (i : ReqId) (r : Request) (answer : Response)
    (left : Seen) (arrived : arrivedIn uploads i = some r) (right : rules.Early r answer)
    (leftOf : left.LeftOf (answer.onWire r.method)) :
    rules.Follows (uploads ++ [.early i left]) := by
  have same : streamIn (uploads ++ [.early i left]) = streamIn uploads := by
    rw [streamIn_append]; simp [streamIn]
  refine ⟨by rw [same]; exact h.whole, fun j left' had => ?_⟩
  rw [arrivedIn_append, show arrivedIn [.early i left] j = none by simp [arrivedIn]]
  rcases List.mem_append.1 had with had | had
  · exact h.early j left' had
  · obtain ⟨rfl, rfl⟩ : j = i ∧ left' = left := by simpa using had
    exact ⟨r, answer, arrived, right, leftOf⟩

end UploadRules.Follows

section contract
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]

/-- The contract of an application that follows `rules`. There is no state, so the handler is given
nothing, and has to show that its answer is right. -/
def UploadContract.ofRules (rules : UploadRules) : UploadContract GF where
  inv uploads := iprop(⌜rules.Follows uploads⌝)
  queued _ _ := iprop(True)
  pre _ _ := iprop(True)
  progress _ r response ended := iprop(⌜ended = true → ∃ answer : Response,
    rules.Right r answer ∧ response = answer.onWire r.method⌝)
  early _ seen response := iprop(⌜∃ answer : Response,
    rules.early seen answer ∧ response = answer.onWire seen.method⌝)
  on_req uploads i r _ _ := by
    iintro %follows
    imodintro
    isplitl
    · ipureintro; exact follows.stream _ fun _ _ same => by cases same
    · ipureintro; trivial
  on_turn uploads i r _ _ _ _ := by
    iintro %follows -
    imodintro
    isplitl
    · ipureintro; exact follows
    · ipureintro; trivial
  on_part uploads i r response ended part _ _ _ next := by
    iintro %follows %right
    imodintro
    isplitl
    · ipureintro; exact follows.stream _ fun _ _ same => by subst same; cases next
    · ipureintro; exact right
  on_resp uploads i r response _ _ arrived _ := by
    iintro %follows %right
    imodintro
    ipureintro
    refine follows.stream _ fun _ _ same => ?_
    cases same
    obtain ⟨answer, right, same⟩ := right rfl
    exact .inl ⟨r, answer, arrived, right, same⟩
  on_bad uploads i why _ _ := by
    iintro %follows
    imodintro
    ipureintro; exact follows.stream _ fun _ _ same => by cases same
  on_refuse_part uploads i why part _ _ _ next := by
    iintro %follows
    imodintro
    ipureintro; exact follows.stream _ fun _ _ same => by subst same; cases next
  on_refuse uploads i why _ _ arrived _ := by
    iintro %follows
    imodintro
    ipureintro
    refine follows.stream _ fun _ _ same => ?_
    cases same
    exact .inr ⟨why, arrived, rfl⟩
  on_arriving uploads i r _ grows := by
    iintro %follows
    imodintro
    ipureintro; exact follows.arriving i r grows
  on_early uploads i seen r response left _ arrived begins leftOf := by
    iintro %follows %right
    imodintro
    isplitl
    · ipureintro
      obtain ⟨answer, right, rfl⟩ := right
      refine follows.answer_early i r answer left arrived ⟨seen, begins, right⟩ ?_
      rw [show r.method = seen.method by rw [← begins.1]]
      exact leftOf
    · iright; ipureintro; exact right
  on_decided uploads i seen r response _ _ _ _ begins := by
    iintro %follows - %right
    imodintro
    isplitl
    · ipureintro; exact follows
    · ipureintro
      intro _
      obtain ⟨answer, right, rfl⟩ := right
      exact ⟨answer, .inr ⟨seen, begins, right⟩, by
        rw [show r.method = seen.method by rw [← begins.1]]⟩

omit [HasExt tcpExt] in
theorem UploadContract.ofRules_inv (rules : UploadRules) (uploads : List UploadEvent) :
    (UploadContract.ofRules (GF := GF) rules).inv uploads = iprop(⌜rules.Follows uploads⌝) := rfl

section handler
variable [sem : go.Semantics] [package_sem : github_com.iasakura.wandler.Assumptions]

/-- What the handler must show when it has read all of the request `r`. -/
theorem UploadRules.mayGive {rules : UploadRules} {r : Request} {answer : Response}
    (right : rules.Right r answer) (i : ReqId) (ended : Bool) :
    ⊢ (UploadContract.ofRules (GF := GF) rules).mayGive i r answer ended := by
  show ⊢ iprop(⌜ended = true → ∃ answer' : Response,
    rules.Right r answer' ∧ answer.onWire r.method = answer'.onWire r.method⌝)
  ipureintro; exact fun _ => ⟨answer, right, rfl⟩

/-- What the handler must show when it has read only `seen`. -/
theorem UploadRules.mayGiveEarly {rules : UploadRules} {seen : Request} {answer : Response}
    (right : rules.early seen answer) (i : ReqId) :
    ⊢ (UploadContract.ofRules (GF := GF) rules).mayGiveEarly i seen answer := by
  show ⊢ iprop(⌜∃ answer' : Response,
    rules.early seen answer' ∧ answer.onWire seen.method = answer'.onWire seen.method⌝)
  ipureintro; exact ⟨answer, right, rfl⟩

end handler

end contract

section adequacy
attribute [local instance] netExts netExtsSemantics netExtsInterp netExts_hasTcp
variable [GoGlobalContext] [lctx : GoLocalContext]

/-- If `program` is proved with the invariant of a server that follows `rules`, then the following
holds in each of its executions. The history of complete requests is well-formed and in the order of
HTTP/1.1, all answers are right, no thread has panicked, and none is stuck. -/
theorem uploads_adequacy (rules : UploadRules) (limits : Limits) (program : Expr)
    (proof : ∀ [hG : HeapGS .hasLC serverGF],
      hG.goose_localGS.goose_go_local_context = lctx →
      ⊢@{IProp serverGF} uploadInv limits (.ofRules rules) -∗
        ownGoState ∅ -∗ WP program @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }})
    {history : List NetEvent} {threads : List Expr} {machine : CfgState}
    (execution : Execution program history threads machine) :
    (Wf (wholeOf (streamIn (uploadsOf limits history))) ∧
      InOrder (wholeOf (streamIn (uploadsOf limits history))) ∧
      rules.Follows (uploadsOf limits history)) ∧
      ∀ thread ∈ threads, RealNotStuck thread machine ∧ ¬ UnrecoveredPanic thread := by
  obtain ⟨σ, g, steps, observations, start, run, rfl⟩ := execution
  have resources [hG : HeapGS .hasLC serverGF] :
      ⊢@{IProp serverGF} extsGlobalStart (GF := serverGF) g.globalWorld ={⊤}=∗
        uploadInv limits (.ofRules rules) := by
    iintro Hg
    ihave Hh := netHistory_start g.globalWorld $$ Hg
    rw [show extGlobal tcpExt g.globalWorld = [] from start.history]
    iapply uploadInv_alloc limits (.ofRules rules) $$ Hh
    rw [UploadContract.ofRules_inv]
    ipureintro; exact UploadRules.Follows.nil
  have below : RealThreadsBelow (steps + 2) steps ([program], ((σ, g) : CfgState)) := by
    intro k κs ρ hk h
    have oneThread := start.threads
    have := real_nsteps_threads h
    simp only at *
    omega
  refine ⟨?_, ?_⟩
  · refine goose_invariance (GF := serverGF) (steps + 1) (steps + 2) program σ g
      (fun w => Wf (wholeOf (streamIn (uploadsOf limits (extGlobal tcpExt w)))) ∧
        InOrder (wholeOf (streamIn (uploadsOf limits (extGlobal tcpExt w)))) ∧
        rules.Follows (uploadsOf limits (extGlobal tcpExt w)))
      ⟨trivial, trivial⟩ ⟨trivial, trivial⟩ ?_ run (by omega) start.threads below
    intro hG _ _ Hlctx
    iintro Hg Hl Hgs _
    rw [start.packageState]
    imod resources $$ Hg with #Hinv
    imodintro
    isplitl [Hgs]
    · iapply wp_wand $$ [Hgs]
      · iapply proof (Hlctx.trans start.goLctx) $$ Hinv Hgs
      · iintro %v _; itrivial
    · iintro %w Hw
      ihave Hw := netHistory_ctx w $$ Hw
      iapply uploadInv_good limits (.ofRules rules) rules.Follows ∅ _ $$ Hinv [] Hw
      rw [UploadContract.ofRules_inv]
      iintro >%follows
      iapply fupd_mask_intro_discard Std.LawfulSet.empty_subset
      ipureintro; exact follows
  · have := goose_adequacy (GF := serverGF) (steps + 1) (steps + 2) program σ g (fun v => v = #())
      (fun p h => intoVal_ne_PanicV () p h.symm)
      ⟨trivial, trivial⟩ ⟨trivial, trivial⟩ ?_ steps observations threads machine run (by omega)
      start.threads below
    · exact fun thread h => ⟨this.2.1 thread h, this.2.2 thread h⟩
    intro hG _ _ Hlctx
    iintro Hg Hl Hgs _
    rw [start.packageState]
    imod resources $$ Hg with #Hinv
    imodintro
    iapply proof (Hlctx.trans start.goLctx) $$ Hinv Hgs

end adequacy

end Wandler
