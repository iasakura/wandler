/-
The handlers of examples/tickets/tickets.go follow the model of `Wandler/Examples/Tickets.lean`, for
any lifetime and source of tickets.
-/
module

public import Perennial.Proof.sync.Link
public import Wandler.Examples.Tickets
public import Wandler.Proof.Clock
public import Wandler.Proof.Request
public import Wandler.Proof.Writer
public import Wandler.GeneratedProof.github_com.iasakura.wandler.examples.tickets

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.iasakura.wandler.examples.tickets

instance ticketResult_countable : Pos.Countable Tickets.TicketResult :=
  .ofInjective (fun
    | .issued ticket => Pos.Countable.encode (Sum.inl ticket : Tickets.Ticket ⊕ Bool)
    | .welcome => Pos.Countable.encode (Sum.inr true : Tickets.Ticket ⊕ Bool)
    | .refused => Pos.Countable.encode (Sum.inr false : Tickets.Ticket ⊕ Bool)) fun s t h => by
      cases s <;> cases t <;> have h := Pos.encode_inj h <;> simp_all

/-! ## The map of the tickets -/

/-- The map of an `Office` is what the model's state says, and no ticket is from the future. -/
structure Represents (issuedAt : GMap GoString w64) (state : Timed Tickets.TicketState) : Prop where
  value (ticket : GoString) :
    state.value.lookup ticket = (issuedAt !! ticket).map fun since => sint.nat since
  past {ticket : GoString} {since : w64} :
    issuedAt !! ticket = some since → 0 ≤ sint.Z since ∧ sint.nat since ≤ state.time

variable {issuedAt : GMap GoString w64} {state : Timed Tickets.TicketState}

theorem Represents.later (rep : Represents issuedAt state) {now : Wandler.Time}
    (ordered : state.time ≤ now) : Represents issuedAt ⟨now, state.value⟩ where
  value := rep.value
  past h := ⟨(rep.past h).1, Nat.le_trans (rep.past h).2 ordered⟩

theorem Represents.issue (rep : Represents issuedAt state) {now : w64} (ticket : GoString)
    (ordered : state.time ≤ sint.nat now) (positive : 0 ≤ sint.Z now) :
    Represents (<[ticket := now]> issuedAt)
      ⟨sint.nat now, state.value.insert ticket (sint.nat now)⟩ := by
  have h (other : GoString) : (<[ticket := now]> issuedAt : GMap GoString w64) !! other =
      if ticket = other then some now else issuedAt !! other :=
    GMap.lookup_insert_eq_iff issuedAt ticket other now
  refine ⟨fun other => ?_, fun {other since} same => ?_⟩
  · rw [GMap.lookup_insert_eq_iff, h]
    split
    · rfl
    · exact rep.value other
  · rw [h] at same
    split at same
    · cases same; exact ⟨positive, Nat.le_refl _⟩
    · exact (rep.later ordered).past same

/-- What `enter` computes is what the model asks. -/
theorem Represents.isGood (rep : Represents issuedAt state) {now lifetime : w64} (ticket : GoString)
    (ordered : state.time ≤ sint.nat now) (positive : 0 ≤ sint.Z now) :
    Tickets.IsGood (sint.nat lifetime) (sint.nat now) state.value ticket ↔
      ∃ since : w64, issuedAt !! ticket = some since ∧ sint.Z (now - since) < sint.Z lifetime := by
  unfold Tickets.IsGood
  rw [rep.value ticket]
  cases h : issuedAt !! ticket with
  | none => simp
  | some since =>
    have := rep.past h
    have difference : sint.Z (now - since) = sint.Z now - sint.Z since := by word
    simp only [Option.map_some, Option.some.injEq, exists_eq_left', difference]
    unfold Wandler.Time at *
    constructor <;> intro <;> word

theorem isFieldValue_of_isToken : ∀ b : Byte, Byte.isToken b → Byte.isFieldValue b := by
  decide +kernel

theorem trim_ends {first last : Byte} {middle : Bytes} (hfirst : Byte.isBlank first = false)
    (hlast : Byte.isBlank last = false) :
    Bytes.trim (first :: (middle ++ [last])) = first :: (middle ++ [last]) := by
  simp [Bytes.trim, hfirst, hlast]

theorem issuedResponse_valid (ticket : GoString) (h : ticket.all Byte.isToken) :
    (Tickets.issuedResponse ticket).Valid := by
  refine ⟨by simp [Tickets.issuedResponse, Response.noBody], fun field hfield => ?_⟩
  obtain rfl := List.mem_singleton.1 hfield
  refine ⟨⟨⟨List.cons_ne_nil _ _, rfl, ?_, ?_⟩, rfl⟩, rfl⟩
  · simp only [List.all_append, Bool.and_eq_true]
    exact ⟨⟨rfl, List.all_eq_true.2 fun b hb =>
      isFieldValue_of_isToken b (List.all_eq_true.1 h b hb)⟩, rfl⟩
  · have ends : ascii "ticket=" ++ ticket ++ ascii "; Path=/; HttpOnly; SameSite=Strict" =
        116 :: ((ascii "icket=" ++ ticket ++ ascii "; Path=/; HttpOnly; SameSite=Stric") ++
          [116]) := by
      rw [show ascii "; Path=/; HttpOnly; SameSite=Strict" =
        ascii "; Path=/; HttpOnly; SameSite=Stric" ++ [116] from rfl, ← List.append_assoc]; rfl
    dsimp only
    rw [ends]
    exact trim_ends rfl rfl

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.examples.tickets.Assumptions]

instance isPkgInit_inst :
    IsPkgInit (IProp GF) pkg_id.github_com.iasakura.wandler.examples.tickets :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.github_com.iasakura.wandler.examples.tickets :=
  build_get_is_pkg_init_wf

/-! ## What an `Office` is -/

variable (lifetime : w64) (names : AppNames)

/-- The application that the office follows: tickets are good for `lifetime` nanoseconds. A negative
lifetime is none. -/
abbrev app : Wandler.App := Tickets.ticketApp (sint.nat lifetime)

/-- What `mu` protects: the map, and the state of the model, which it represents. The clock has
reached the time of the latest action, so the next one cannot be earlier. -/
def officeInv (office : Office) (γ : clock.ClockNames) : IProp GF :=
  iprop(∃ (issuedAt : GMap GoString w64) (state : Timed Tickets.TicketState),
    "HissuedAt" ∷ office.issuedAt' ↦$ issuedAt ∗
    "Hstate" ∷ (app lifetime).modelState names state ∗
    "#Hreached" ∷ clock.clockReached γ state.time ∗
    "%Hrep" ∷ ⌜Represents issuedAt state⌝)

/-- `f()` returns a string of bytes that a cookie may have: no `;`, no blanks. -/
def isTicketSource (f : GoFunc) : IProp GF :=
  iprop(□ {{ True }} (App (Val #f) (Val #()))
    {{ (ticket : GoString), RET #ticket; ⌜ticket.all Byte.isToken⌝ }})

instance isTicketSource_persistent (f : GoFunc) : Persistent (isTicketSource (GF := GF) f) := by
  unfold isTicketSource; infer_instance

def isOffice (o : Loc) : IProp GF :=
  iprop(∃ (office : Office) (lock : internal.sync.LockNames) (γ : clock.ClockNames),
    "#Ho" ∷ o ↦□ office ∗
    "%Hlifetime" ∷ ⌜office.lifetime' = lifetime⌝ ∗
    "#Hmu" ∷ sync.isMutex lock office.mu' (officeInv lifetime names office γ) ∗
    "#Hclock" ∷ clock.isClock office.clock' γ ∗
    "#HnewTicket" ∷ isTicketSource office.newTicket' ∗
    "#Happ" ∷ (app lifetime).isApp names)

instance isOffice_persistent (o : Loc) : Persistent (isOffice (GF := GF) lifetime names o) := by
  unfold isOffice named; infer_instance

/-- `App.commit` for an action at the time `now`, after which the procedure responds. -/
theorem commit {requestId : ReqId} {action : Tickets.TicketAction} (now : Wandler.Time)
    (result : Tickets.TicketResult)
    {stateBefore : Timed Tickets.TicketState} (stateAfter : Tickets.TicketState) :
    ⊢ (app lifetime).isApp (GF := GF) names -∗
      (app lifetime).modelState names stateBefore -∗
      (app lifetime).remaining names requestId (Tickets.answer action) -∗
      ⌜stateBefore.time ≤ now ∧
        Tickets.TicketStep (sint.nat lifetime) now stateBefore.value action result
          stateAfter⌝ ={⊤}=∗
      (app lifetime).modelState names (⟨now, stateAfter⟩ : Timed Tickets.TicketState) ∗
      (app lifetime).remaining names requestId (.respond (Tickets.responseTo result)) := by
  iintro Happ Hstate Hleft ⟨%ordered, %step⟩
  unfold Tickets.answer
  iapply (app lifetime).commit names (fun _ _ => CoPset.mem_full) requestId action
    (fun result : Timed Tickets.TicketResult => .respond (Tickets.responseTo result.value))
    stateBefore ⟨now, stateAfter⟩ ⟨now, result⟩ ⟨ordered, rfl, step⟩ $$ Happ Hstate Hleft

theorem wp_unusedTicket (o : Loc) (office : Office) (issuedAt : GMap GoString w64) :
    {{ (o ↦□ office ∗ isTicketSource office.newTicket' ∗ office.issuedAt' ↦$ issuedAt : IProp GF) }}
      (App (Val (o @!! go.GoType.PointerType Office.ty @!! go!"unusedTicket")) (Val #()))
    {{ (ticket : GoString), RET #ticket; office.issuedAt' ↦$ issuedAt ∗
        ⌜ticket.all Byte.isToken ∧ issuedAt !! ticket = none⌝ }} := by
  wp_start as ⟨#Ho, #HnewTicket, HissuedAt⟩
  iStructNamed Ho
  wp_auto
  unfold isTicketSource
  ihave HI : iprop(True) $$ []
  · itrivial
  wp_for HI
  wp_apply HnewTicket as %ticket %Hticket
  wp_apply wp_map_lookup2 $$ [$HissuedAt] as HissuedAt
  cases Hused : issuedAt !! ticket with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, _root_.decide_false]
    wp_auto
    wp_for_post
    iapply HΦ
    iframe
    ipureintro; exact ⟨Hticket, Hused⟩
  | some _ =>
    simp only [Option.isSome_some, _root_.decide_true]
    wp_auto
    wp_for_post
    iframe

/-- `call` answers the request `requestId` on `w` as `procedure` says. -/
abbrev Answers (o w : Loc) (procedure : Procedure Tickets.TicketAction (Timed Tickets.TicketResult))
    (call : Expr) : Prop :=
  ∀ requestId : ReqId,
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.tickets ∗
        isOffice lifetime names o ∗ ownWriter w .initial ∗
        (app lifetime).remaining names requestId procedure }}
      call
    {{ (response : Response), RET #(); ownWriter w response ∗ ⌜response.Valid⌝ ∗
        (app lifetime).remaining names requestId (.respond response) }}

theorem wp_issue (o w : Loc) :
    Answers (GF := GF) lifetime names o w
      (Tickets.answer .issue)
      (App (Val (o @!! go.GoType.PointerType Office.ty @!! go!"issue")) (Val #w)) := by
  intro requestId
  wp_start as ⟨#Hoffice, Hw, Hleft⟩
  unfold isOffice
  iNamed Hoffice
  ihave #Hfields := Ho
  iStructNamed Hfields
  wp_auto
  wp_apply sync.Mutex.wp_Lock $$ [$Hmu] as ⟨Hlocked, Hinv⟩
  unfold officeInv
  iNamed Hinv
  wp_apply wp_unusedTicket $$ [$Ho $HnewTicket $HissuedAt]
    as %ticket ⟨HissuedAt, %Hticket, %Hunused⟩
  wp_apply clock.wp_Clock_Now _ γ state.time $$ [$Hclock $Hreached]
    as %now ⟨#Hnow, ⟨%Hpos, %Hordered⟩, -⟩
  imod commit lifetime names (sint.nat now) (.issued ticket) _
    $$ Happ Hstate Hleft %(⟨Hordered, .issue (by rw [Hrep.value ticket, Hunused]; rfl)⟩)
    with ⟨Hstate, Hleft⟩
  wp_apply wp_mapInsert $$ [$HissuedAt] as HissuedAt
  wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlocked HissuedAt Hstate]
  · inext
    iexists _, (⟨sint.nat now, _⟩ : Timed Tickets.TicketState)
    iframe # ∗
    ipureintro; exact Hrep.issue ticket Hordered Hpos
  have Hvalid := issuedResponse_valid ticket Hticket
  have Hname : Bytes.toLower go!"Set-Cookie" = ascii "set-cookie" := by decide
  wp_apply wp_ResponseWriter_AddHeader w .initial ⟨go!"Set-Cookie",
    go!"ticket=" ++ ticket ++ go!"; Path=/; HttpOnly; SameSite=Strict"⟩
    ((Wandler.Field.addable_lower _).1 (by
      rw [Hname]; exact (Hvalid.2 _ (List.mem_singleton.2 rfl)).1)) $$ [$Hw] as Hw
  rw [Hname]
  wp_apply wp_ResponseWriter_Write $$ [$Hw] as Hw
  iapply HΦ $$ %(Tickets.issuedResponse ticket)
  iframe
  ipureintro; exact Hvalid

theorem wp_enter (o w : Loc) (ticket : GoString) :
    Answers (GF := GF) lifetime names o w
      (Tickets.answer (.enter ticket))
      (App (App (Val (o @!! go.GoType.PointerType Office.ty @!! go!"enter")) (Val #w))
        (Val #ticket)) := by
  intro requestId
  wp_start as ⟨#Hoffice, Hw, Hleft⟩
  unfold isOffice
  iNamed Hoffice
  ihave #Hfields := Ho
  iStructNamed Hfields
  wp_auto
  wp_apply sync.Mutex.wp_Lock $$ [$Hmu] as ⟨Hlocked, Hinv⟩
  unfold officeInv
  iNamed Hinv
  wp_apply wp_map_lookup2 $$ [$HissuedAt] as HissuedAt
  wp_apply clock.wp_Clock_Now _ γ state.time $$ [$Hclock $Hreached]
    as %now ⟨#Hnow, ⟨%Hpos, %Hordered⟩, -⟩
  have Hgood := Hrep.isGood (lifetime := lifetime) ticket Hordered Hpos
  -- the action, with the result that the code is about to compute
  obtain ⟨result, Hresult, Hstep⟩ : ∃ result : Tickets.TicketResult,
      result = (if ∃ since : w64, issuedAt !! ticket = some since ∧
        sint.Z (now - since) < sint.Z lifetime then .welcome else .refused) ∧
      Tickets.TicketStep (sint.nat lifetime) (sint.nat now) state.value (.enter ticket) result
        state.value := by
    refine ⟨_, rfl, ?_⟩
    split
    · next good => exact .enter (Hgood.2 good)
    · next bad => exact .refuse fun good => bad (Hgood.1 good)
  imod commit lifetime names (sint.nat now) result _
    $$ Happ Hstate Hleft %(⟨Hordered, Hstep⟩) with ⟨Hstate, Hleft⟩
  wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlocked HissuedAt Hstate]
  · inext
    iexists _, (⟨sint.nat now, _⟩ : Timed Tickets.TicketState)
    iframe # ∗
    ipureintro; exact Hrep.later Hordered
  subst Hlifetime
  cases Hissued : issuedAt !! ticket with
  | none =>
    obtain rfl : result = .refused := Hresult.trans
      (ite_eq_right fun ⟨_, h, _⟩ => by rw [Hissued] at h; cases h)
    simp only [Option.isSome_none, Bool.false_eq_true, _root_.decide_false]
    wp_auto
    wp_apply wp_ResponseWriter_WriteHeader w _ 403 (by omega) $$ [$Hw] as Hw
    wp_apply wp_ResponseWriter_Write $$ [$Hw] as Hw
    iapply HΦ $$ %Tickets.forbidden
    iframe
    ipureintro; decide
  | some since =>
    simp only [Option.isSome_some, _root_.decide_true, Option.getD_some]
    wp_auto
    wp_if_destruct
    · obtain rfl : result = .refused := Hresult.trans
        (ite_eq_right fun ⟨_, h, early⟩ => by rw [Hissued] at h; cases h; omega)
      wp_apply wp_ResponseWriter_WriteHeader w _ 403 (by omega) $$ [$Hw] as Hw
      wp_apply wp_ResponseWriter_Write $$ [$Hw] as Hw
      iapply HΦ $$ %Tickets.forbidden
      iframe
      ipureintro; decide
    · obtain rfl : result = .welcome := Hresult.trans
        (ite_eq_left ⟨since, Hissued, by omega⟩)
      wp_apply wp_ResponseWriter_Write $$ [$Hw] as Hw
      iapply HΦ $$ %Tickets.welcome
      iframe
      ipureintro; decide

/-! ## The server -/

theorem wp_ServeHTTP (o w r : Loc) (request : Wandler.Request) :
    ∀ requestId : ReqId,
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.tickets ∗
        isOffice lifetime names o ∗ ownRequest r request ∗ ownWriter w .initial ∗
        (app lifetime).remaining names requestId (Tickets.ticketProcedure request) }}
      (App (App (Val (o @!! go.GoType.PointerType Office.ty @!! go!"ServeHTTP")) (Val #w)) (Val #r))
    {{ (response : Response), RET #(); ownWriter w response ∗ ⌜response.Valid⌝ ∗
        (app lifetime).remaining names requestId (.respond response) }} := by
  intro requestId
  wp_start as ⟨#Hoffice, Hr, Hw, Hleft⟩
  wp_auto
  wp_apply wp_Request_Match $$ [$Hr] as %rest %isMatch ⟨Hr, %Hmatch⟩
  have Hissue : Tickets.IsIssue request ↔ isMatch = true ∧ rest = [] := by
    unfold Tickets.IsIssue
    rw [show request.match? (ascii "POST") (ascii "/ticket") = _ from Hmatch]
    cases isMatch <;> simp
  unfold Tickets.ticketProcedure
  wp_join (v := #(decide (isMatch = true ∧ rest = []))) at
    (if: _ then _ else #false) with [afterTicket]
  · cases isMatch <;> wp_auto <;> iframe <;> ipureintro <;> simp
  by_cases Hthis : isMatch = true ∧ rest = []
  · rw [decide_true_of Hthis, ite_eq_left (Hissue.2 Hthis)]
    wp_auto
    wp_apply wp_issue $$ [$Hpkg $Hoffice $Hw $Hleft] as %response Hanswer
    iapply HΦ $$ Hanswer
  rw [decide_false_of Hthis, ite_eq_right fun h => Hthis (Hissue.1 h)]
  clear Hthis Hissue Hmatch
  wp_auto
  wp_apply wp_Request_Match $$ [$Hr] as %rest' %isMatch' ⟨Hr, %Hmatch⟩
  have Hentry : Tickets.IsEntry request ↔ isMatch' = true ∧ rest' = [] := by
    unfold Tickets.IsEntry
    rw [show request.match? (ascii "GET") (ascii "/show") = _ from Hmatch]
    cases isMatch' <;> simp
  wp_join (v := #(decide (isMatch' = true ∧ rest' = []))) at
    (if: _ then _ else #false) with [afterShow]
  · cases isMatch' <;> wp_auto <;> iframe <;> ipureintro <;> simp
  by_cases Hthis : isMatch' = true ∧ rest' = []
  · rw [decide_true_of Hthis, ite_eq_left (Hentry.2 Hthis)]
    wp_auto
    wp_apply wp_Request_Cookie $$ [$Hr] as Hr
    rw [show request.cookie go!"ticket" = Tickets.ticketOf request from rfl]
    wp_apply wp_enter $$ [$Hpkg $Hoffice $Hw $Hleft] as %response Hanswer
    iapply HΦ $$ Hanswer
  rw [decide_false_of Hthis, ite_eq_right fun h => Hthis (Hentry.1 h)]
  wp_auto
  wp_apply wp_ResponseWriter_WriteHeader w _ 404 (by omega) $$ [$Hw] as Hw
  wp_apply wp_ResponseWriter_Write $$ [$Hw] as Hw
  iapply HΦ $$ %Tickets.notFound
  iframe
  ipureintro; decide

/-- `New` makes an office. It needs a clock that the machine can read, and nothing else. -/
theorem wp_New (newTicket : GoFunc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.tickets ∗
        isTicketSource newTicket ∗ (app lifetime).isApp names ∗
        (app lifetime).modelState names (app lifetime).initial }}
      (App (App (Val (@! New)) (Val #newTicket)) (Val #lifetime))
    {{ (o : Loc), RET #o; isOffice lifetime names o }} := by
  wp_start as ⟨#HnewTicket, #Happ, Hstate⟩
  wp_auto
  iapply wp_fupd
  wp_apply clock.wp_New as %c %γ ⟨#Hclock, #Hreached⟩
  wp_apply (wp_map_make1 (K := GoString) (V := w64)) with %issuedAt HissuedAt
  irename «$r0» => Ho
  irename «$v3» => Hmu
  generalize «$v3_ptr» = mu at *
  ipersist Ho
  have Hrep : Represents ∅ (app lifetime).initial :=
    ⟨fun ticket => by simp, fun h => by simp at h⟩
  imod sync.init_Mutex (officeInv lifetime names ⟨newTicket, lifetime, c, mu, issuedAt⟩ γ) ⊤ mu
    $$ Hmu [HissuedAt Hstate] with ⟨%lock, #Hmu⟩
  · inext
    unfold officeInv
    iexists ∅, (app lifetime).initial
    iframe # ∗
    ipureintro; exact Hrep
  imodintro
  iapply HΦ
  unfold isOffice
  iexists _, lock, γ
  iframe # ∗
  isplitr
  · ipureintro; rfl
  iexact Hmu

/-- The office is a handler for the contract of the model. -/
theorem isOffice_isHandler (o : Loc) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.examples.tickets -∗
      isOffice lifetime names o -∗
      isHandler (Contract.ofApp (app lifetime) names).pre (Contract.ofApp (app lifetime) names).post
        (interface.mk (go.PointerType Office.ty) #o) := by
  iintro #Hpkg #Hoffice
  unfold isHandler
  rw [show (Contract.ofApp (app lifetime) names : Contract GF).pre = fun requestId request =>
      (app lifetime).remaining names requestId (Tickets.ticketProcedure request) from rfl,
    show (Contract.ofApp (app lifetime) names : Contract GF).post = fun requestId _ response =>
      (app lifetime).remaining names requestId (.respond response) from rfl]
  iintro !> %w %r %requestId %request %Φ !> ⟨Hr, Hw, Hleft⟩ HΦ
  wp_apply wp_ServeHTTP lifetime names o w r request requestId $$ [$Hpkg $Hoffice $Hr $Hw $Hleft]
    as %response Hanswer
  iapply HΦ $$ Hanswer

end proof

end github_com.iasakura.wandler.examples.tickets

end Perennial
