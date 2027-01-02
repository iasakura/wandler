/-
The requests of a connection of HTTP/2 that handlers are answering (`h2Link.jobs` in `h2conn.go`).

The connection has a share `R total` of what the handlers use. Each handler gets a part of it when
its goroutine starts, and gives it back when it has returned. `ownJobs` has the rest, so when no
handler is left, the connection has all of `R total` again.

* `isJob`: an `h2Job`, which does not change.
* `ownJobs`: the map of the jobs whose handlers have not returned, and the rest of `R total`.
* `ownJobs_hand`: a handler gets a request, and a part of `R total`.
* `ownJobs_return`: a handler has returned, and gives its part back.
* `isHandle`: what the goroutine of a handler is given. `answer` starts it
  (`Wandler/Proof/H2Conn/Send.lean`), and `handle` is proved to take no more
  (`Wandler/Proof/H2Conn/Link.lean`).
-/
module

public import Wandler.Proof.H2Conn.Keep
public import Wandler.Proof.Serve

@[expose] public section

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

/-! ## Parts of a share -/

section shares
variable {GF : BundledGFunctors} (R : Qp → IProp GF)

/-- A part of `R total` that is all of it, together with `shares`: `sharesRest` of
`Wandler/Proof/Server.lean`, for a share in place of all of `R`. -/
def lentRest (total : Qp) (shares : GMap Loc Qp) : IProp GF :=
  iprop(∃ rest, R rest ∗ (R rest ∗ ([∗map] _job ↦ share ∈ shares, R share) -∗ R total))

theorem lentRest_all (total : Qp) : R total ⊢ lentRest R total ∅ := by
  unfold lentRest
  iintro HR
  iexists total
  iframe HR
  iintro ⟨HR, -⟩
  iexact HR

theorem lentRest_empty (total : Qp) : lentRest R total ∅ ⊢ R total := by
  unfold lentRest
  iintro ⟨%rest, HR, Hall⟩
  iapply Hall
  iframe HR
  iapply BigSepM.bigSepM_empty.2
  iempintro

theorem lentRest_lend [Fractional R] (total : Qp) {shares : GMap Loc Qp} {job : Loc}
    (new : shares !! job = none) :
    lentRest R total shares ⊢ ∃ share, R share ∗ lentRest R total (<[job := share]> shares) := by
  unfold lentRest
  iintro ⟨%rest, HR, Hall⟩
  rw [← Qp.half_add_half rest]
  icases (Fractional.fractional (Φ := R) rest.half rest.half).1 $$ HR with ⟨Hlent, Hrest⟩
  iexists rest.half
  iframe Hlent
  iexists rest.half
  iframe Hrest
  iintro ⟨Hrest, Hshares⟩
  icases (BigSepM.bigSepM_insert new).1 $$ Hshares with ⟨Hlent, Hshares⟩
  iapply Hall
  iframe Hshares
  iapply (Fractional.fractional (Φ := R) rest.half rest.half).2
  iframe

theorem lentRest_return (total : Qp) {shares : GMap Loc Qp} {job : Loc} {share : Qp}
    (lent : shares !! job = some share) :
    R share ∗ lentRest R total shares ⊢ lentRest R total (GMap.delete job shares) := by
  unfold lentRest
  iintro ⟨Hlent, ⟨%rest, HR, Hall⟩⟩
  iexists rest
  iframe HR
  iintro ⟨HR, Hshares⟩
  iapply Hall
  iframe HR
  iapply (BigSepM.bigSepM_delete lent).2
  iframe

end shares

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.Assumptions]
variable [names : LinkNames]

namespace github_com.iasakura.wandler

/-! ## The jobs -/

/-- `job` is an `h2Job`: a request on the stream `stream` that a handler is answering. It does not
change. -/
def isJob (job : Loc) (stream : w64) (headOnly : Bool) : IProp GF :=
  iprop(structFieldRef h2Job go!"stream" job ↦□ stream ∗
    structFieldRef h2Job go!"headOnly" job ↦□ headOnly ∗
    ∃ entry : LogEntry, structFieldRef h2Job go!"entry" job ↦□ entry)

instance isJob_persistent (job : Loc) (stream : w64) (headOnly : Bool) :
    Persistent (isJob (GF := GF) job stream headOnly) := by
  unfold isJob; infer_instance

-- What is known of the field `body` of an `h2Job`, by the request that its handler answers.
variable (body : Wandler.Request → Loc → IProp GF) [∀ request at', Persistent (body request at')]

/-- `job` is an `h2Job` for the request `request`. -/
def isJobOf (job : Loc) (request : Wandler.Request) : IProp GF :=
  iprop((∃ stream headOnly, isJob job stream headOnly) ∗
    ∃ at' : Loc, structFieldRef h2Job go!"body" job ↦□ at' ∗ body request at')

instance isJobOf_persistent (job : Loc) (request : Wandler.Request) :
    Persistent (isJobOf body job request) := by
  unfold isJobOf; infer_instance

variable (R : Qp → IProp GF) (total : Qp)

/-- The jobs whose handlers have not returned are the keys of the map `jobs`. Their handlers have
parts of `R total`, and this has the rest. `handed` are all the jobs that the connection has ever
had. -/
def ownJobs (jobs : Loc) : IProp GF :=
  iprop(∃ (running : GMap Loc Bool) (shares : GMap Loc Qp)
      (handed : GMap Loc (Qp × Wandler.Request × GName)),
    "Hrunning" ∷ jobs ↦$ running ∗
    "Hhanded" ∷ ghostMapAuth names.jobs 1 handed ∗
    "#Hknown" ∷ □ ([∗map] job ↦ x ∈ handed, isJobOf body job x.2.1) ∗
    "HR" ∷ lentRest R total shares ∗
    "%Hsame" ∷ ⌜(∀ job, (running !! job).isSome = (shares !! job).isSome) ∧
      ∀ job share, shares !! job = some share → ∃ rest, handed !! job = some (share, rest)⌝)

/-- A connection starts without jobs, and with all of its share. -/
theorem ownJobs_start (jobs : Loc) :
    jobs ↦$ (∅ : GMap Loc Bool) ∗
        ghostMapAuth names.jobs 1 (∅ : GMap Loc (Qp × Wandler.Request × GName)) ∗ R total ⊢
      ownJobs body R total jobs := by
  unfold ownJobs
  iintro ⟨Hrunning, Hhanded, HR⟩
  iexists ∅, ∅, ∅
  iframe Hrunning Hhanded
  isplitr
  · iintro !>; iapply BigSepM.bigSepM_empty.2; iempintro
  isplitl
  · iapply lentRest_all R total $$ HR
  ipureintro
  exact ⟨fun _ => rfl, fun _ _ lent => by simp at lent⟩

/-- The map of the jobs, to look at. -/
theorem ownJobs_running (jobs : Loc) :
    ownJobs body R total jobs ⊢ ∃ running : GMap Loc Bool, jobs ↦$ running ∗
      (jobs ↦$ running -∗ ownJobs body R total jobs) := by
  unfold ownJobs
  iintro H
  iNamed H
  iexists running
  iframe Hrunning
  iintro Hrunning
  iexists running, shares, handed
  iframe # ∗
  ipureintro; exact Hsame

/-- When no handler is left, the connection has all of its share again. -/
theorem ownJobs_done (jobs : Loc) :
    ownJobs body R total jobs ⊢ ∃ running : GMap Loc Bool, jobs ↦$ running ∗
      (⌜running = ∅⌝ -∗ R total) := by
  unfold ownJobs
  iintro H
  iNamed H
  iexists running
  iframe Hrunning
  iintro %none
  have empty : shares = ∅ := by
    refine (GMap.lookup_empty_iff _).1 fun job => ?_
    exact Option.not_isSome_iff_eq_none.1 (by rw [← Hsame.1 job, none]; simp)
  rw [empty]
  iapply lentRest_empty R total $$ HR

theorem known_insert (handed : GMap Loc (Qp × Wandler.Request × GName)) (job : Loc)
    (entry : Qp × Wandler.Request × GName) :
    □ (isJobOf body job entry.2.1 ∗ [∗map] job ↦ x ∈ handed, isJobOf body job x.2.1) ⊢
      [∗map] job ↦ x ∈ (<[job := entry]> handed : GMap Loc (Qp × Wandler.Request × GName)),
        isJobOf body job x.2.1 := by
  refine BigSepM.bigSepM_intro fun {job' x} isNew => ?_
  iintro #⟨Hnew, Hold⟩
  by_cases same : job = job'
  · subst same
    obtain rfl : entry = x := by
      have isNew : (<[job := entry]> handed : GMap Loc _) !! job = some x := isNew
      rw [GMap.lookup_insert_eq_iff, ite_eq_left rfl] at isNew
      exact Option.some.inj isNew
    iexact Hnew
  · iapply BigSepM.bigSepM_lookup ((GMap.lookup_insert_ne handed entry same).symm.trans isNew)
      $$ Hold

/-- The map of the jobs. The caller gives it back, or, when no handler is left, takes the share of the
connection instead. -/
theorem ownJobs_wait (jobs : Loc) :
    ownJobs body R total jobs ⊢ ∃ running : GMap Loc Bool, jobs ↦$ running ∗
      ((jobs ↦$ running -∗ ownJobs body R total jobs) ∧ (⌜running = ∅⌝ -∗ R total)) := by
  unfold ownJobs
  iintro H
  iNamed H
  iexists running
  iframe Hrunning
  isplit
  · iintro Hrunning
    iexists running, shares, handed
    iframe # ∗
    ipureintro; exact Hsame
  · iintro %none
    have empty : shares = ∅ := by
      refine (GMap.lookup_empty_iff _).1 fun job => ?_
      exact Option.not_isSome_iff_eq_none.1 (by rw [← Hsame.1 job, none]; simp)
    rw [empty]
    iapply lentRest_empty R total $$ HR

/-- A handler gets the request `request`, with a new job: memory that is no job yet. The caller
puts the job into the map. The handler has not given anything of the response: it gets a half of its
`Turn`, and the stream the other. -/
theorem ownJobs_hand [Fractional R] (jobs job : Loc) (stream : w64) (headOnly : Bool)
    (request : Wandler.Request) :
    ⊢ ownJobs body R total jobs -∗ structFieldRef h2Job go!"stream" job ↦ stream -∗
      structFieldRef h2Job go!"headOnly" job ↦ headOnly -∗
      (∃ entry : LogEntry, structFieldRef h2Job go!"entry" job ↦ entry) -∗
      (∃ at' : Loc, structFieldRef h2Job go!"body" job ↦□ at' ∗ body request at') ={⊤}=∗
      ∃ (share : Qp) (running : GMap Loc Bool), isJob job stream headOnly ∗
        isHanded job share request ∗ ownTurn job .whole ∗ ownTurn job .whole ∗ R share ∗
        jobs ↦$ running ∗
        (jobs ↦$ (<[job := true]> running) -∗ ownJobs body R total jobs) := by
  unfold ownJobs
  iintro H Hstream HheadOnly ⟨%entry, Hentry⟩ ⟨%at', #Hat, #Hbody⟩
  iNamed H
  -- `job` is new memory, so it is not one of the jobs in `handed`
  ihave %new : ⌜handed !! job = none⌝ $$ [Hstream]
  · cases found : handed !! job with
    | none => ipureintro; rfl
    | some x =>
      ihave Hother := BigSepM.bigSepM_lookup found $$ Hknown
      iunfold isJobOf at Hother
      icases Hother with ⟨⟨%other, %otherHead, Hother⟩, -⟩
      iunfold isJob at Hother
      icases Hother with ⟨#Hother, -⟩
      iexfalso
      iapply typedPointsto_own_discard_false (by decide : 0 < 8) $$ [$Hstream $Hother]
  have notLent : shares !! job = none := by
    cases lent : shares !! job with
    | none => rfl
    | some share =>
      obtain ⟨_, isHanded⟩ := Hsame.2 job share lent
      rw [new] at isHanded; cases isHanded
  have notRunning : running !! job = none :=
    Option.not_isSome_iff_eq_none.1 (by rw [Hsame.1 job, notLent]; simp)
  icases lentRest_lend R total notLent $$ HR with ⟨%share, Hlent, HR⟩
  ipersist Hstream
  ipersist HheadOnly
  ipersist Hentry
  imod ghostVar_alloc (GF := GF) Turn.whole with ⟨%turns, Hturn⟩
  icases (ghostVar_split_half turns 1 Turn.whole).1 $$ Hturn with ⟨Hhandler, Hstream⟩
  imod ghost_map_insert_persist job (share, request, turns) new $$ Hhanded with ⟨Hhanded, #Hjob⟩
  imodintro
  ihave #HisJob : (isJob job stream headOnly : IProp GF) $$ []
  · unfold isJob
    iframe #
  iexists share, running
  iframe HisJob Hlent Hrunning
  isplitr
  · unfold isHanded; iexists turns; iexact Hjob
  isplitl [Hhandler]
  · unfold ownTurn
    iexists share, request, turns
    iframe Hhandler Hjob
  isplitl [Hstream]
  · unfold ownTurn
    iexists share, request, turns
    iframe Hstream Hjob
  iintro Hrunning
  iexists <[job := true]> running, <[job := share]> shares, <[job := (share, request, turns)]> handed
  iframe Hrunning Hhanded HR
  isplitr
  · iintro !>
    iapply known_insert body handed job (share, request, turns)
    iintro !>
    iframe Hknown
    unfold isJobOf
    isplitl
    · iexists stream, headOnly; iexact HisJob
    · iexists at'; iframe #
  ipureintro
  refine ⟨fun job' => ?_, fun job' share' lent => ?_⟩
  · simp only [GMap.lookup_insert_eq_iff]
    split
    · rfl
    · exact Hsame.1 job'
  · rw [GMap.lookup_insert_eq_iff] at lent ⊢
    split at lent
    · next same =>
      cases lent
      rw [ite_eq_left same]
      exact ⟨_, rfl⟩
    · next other =>
      rw [ite_eq_right other]
      exact Hsame.2 job' share' lent

/-- The handler of `job` has returned, and gives its part back. The caller deletes the job from the
map. -/
theorem ownJobs_return (jobs job : Loc) (share : Qp) (request : Wandler.Request) :
    ⊢ ownJobs body R total jobs -∗ isHanded job share request -∗ R share -∗
      ∃ running : GMap Loc Bool, jobs ↦$ running ∗
        (jobs ↦$ (GMap.delete job running) -∗ ownJobs body R total jobs) := by
  unfold ownJobs isHanded
  iintro H ⟨%turns, #Hjob⟩ Hlent
  iNamed H
  icases ghost_map_lookup $$ Hhanded Hjob with %isHanded
  replace isHanded : handed !! job = some (share, request, turns) := isHanded
  iexists running
  iframe Hrunning
  iintro Hrunning
  cases lent : shares !! job with
  | none =>
    -- It is not in the map: nothing changes.
    have notRunning : running !! job = none :=
      Option.not_isSome_iff_eq_none.1 (by rw [Hsame.1 job, lent]; simp)
    have same : GMap.delete job running = running := by
      refine GMap.ext fun job' => ?_
      rw [GMap.lookup_delete_iff]
      split
      · next isJob => subst isJob; exact notRunning.symm
      · rfl
    rw [same]
    iexists running, shares, handed
    iframe # ∗
    ipureintro; exact Hsame
  | some share' =>
    obtain ⟨request', isHanded'⟩ := Hsame.2 job share' lent
    obtain rfl : share' = share := by
      rw [isHanded] at isHanded'; cases isHanded'; rfl
    ihave HR := lentRest_return R total lent $$ [$Hlent $HR]
    iexists GMap.delete job running, GMap.delete job shares, handed
    iframe # ∗
    ipureintro
    refine ⟨fun job' => ?_, fun job' share' lent' => ?_⟩
    · simp only [GMap.lookup_delete_iff]
      split
      · rfl
      · exact Hsame.1 job'
    · rw [GMap.lookup_delete_iff] at lent'
      split at lent'
      · cases lent'
      · exact Hsame.2 job' share' lent'

/-! ## The goroutine of a handler -/

variable (C : PartsContract GF)

/-- What `handle` is given: the job, which has given nothing of its response, the request of the job,
what the application gives the handler of that request, and a part of what the handlers use. `parts`
says that the handler may send parts of its response. `handle` is called on the link `l` with the
handler `h`. -/
def isHandle (parts : ReqId → Wandler.Request → IProp GF) (c : w64) (h : GoInterfaceOk) (l : Loc) :
    IProp GF :=
  iprop(□ ∀ (job rp : Loc) (stream : w64) (request : Wandler.Request) (share : Qp),
    {{ isJob job stream (decide (request.method = ascii "HEAD")) ∗
        structFieldRef h2Job go!"body" job ↦□ null ∗ isHanded job share request ∗
        parts ⟨tcpConn GF c, uint.nat stream⟩ request ∗
        ownTurn job .whole ∗ ownRequest rp request ∗
        C.pre ⟨tcpConn GF c, uint.nat stream⟩ request ∗ R share }}
      (App (App (App (Val (l @!! go.GoType.PointerType h2Link.ty @!! go!"handle")) (Val #job))
        (Val #(interface.ok h))) (Val #rp))
    {{ RET #(); (True : IProp GF) }})

instance isHandle_persistent (h : GoInterfaceOk) (l : Loc) :
    Persistent (isHandle R C parts c h l) := by
  unfold isHandle; infer_instance

end github_com.iasakura.wandler

end proof

end Perennial
