/-
`h2Link` (`h2conn.go`): what the goroutines of a connection of HTTP/2 share, under its lock `mu`.

The goroutine that reads the connection and the goroutines of its handlers all send on it. Whoever
sends or receives holds `mu`, so that everything that happens on the connection happens in the order
in which the lock is taken. So `mu` protects what the program keeps of the connection (`ownKeeping`,
which has `ownHttp2`), exactly as the one goroutine of a connection had it before there were
handlers in goroutines of their own.

* `linkInv`: what `mu` protects (`Wandler/Proof/H2Conn/LinkInv.lean`).
* `wp_h2Conn_deliver`: the response of a handler leaves, if its stream still waits for it.
* `wp_h2Link_handle`: the goroutine of a handler takes no more than `isHandle` gives it.
* `wp_h2Link_read`: the goroutine that reads gives up `mu` while it waits for octets.

The goroutine that reads has `ownReading` until it ends. Then the handlers have all returned, and it
takes back the share of the connection in what the handlers use.
-/
module

public import Wandler.Proof.H2Conn.Flush

@[expose] public section

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.Assumptions]
variable [names : LinkNames]
variable (config : Config) (C : PartsContract GF)

namespace github_com.iasakura.wandler

variable (W : Http2Conn config.words H2.hpack C) (c : w64)

variable (R : Qp → IProp GF) (total : Qp)

/-! ## The response of a handler -/

/-- What the server has for the writer `w` when the handler of `job` has returned. Of the response,
`before` has left, and `w` holds the rest. Or the response does not become complete. -/
def ownReturned (job w : Loc) (i : ReqId) (request : Wandler.Request) : IProp GF :=
  iprop((∃ (response : Response) (flushed begun : Bool) (before rest : Bytes),
      ⌜response.Valid ∧ response.body = before ++ rest ∧ (begun = false → before = []) ∧
        (begun = true → request.method ≠ ascii "HEAD")⌝ ∗
      ownWriterAfter flushed w { response with body := rest } ∗
      structFieldRef ResponseWriter go!"begun" w ↦ begun ∗
      structFieldRef ResponseWriter go!"lost" w ↦ false ∗
      ownTurn job (turnOf request.method response before begun) ∗
      C.progress i request (response.onWire request.method) true) ∨
    partsLost w)

omit [HasExt tcpExt] package_sem in
/-- What `wp_callHandler_stream` gives. -/
theorem ownReturned_intro (job w : Loc) (i : ReqId) (request : Wandler.Request) :
    ((∃ (response : Response) (flushed : Bool),
        ownStreamWriter (partsTaken job w request) flushed w response ∗ ⌜response.Valid⌝ ∗
        C.toStream.mayGive i request response true) ∨ partsLost w) ⊢
      (ownReturned C job w i request : IProp GF) := by
  unfold ownReturned StreamContract.mayGive PartsContract.toStream
  dsimp only
  iintro H
  icases H with (⟨%response, %flushed, Hw, %valid, Howed⟩ | Hlost)
  rotate_left
  · iright; iexact Hlost
  ileft
  unfold ownStreamWriter
  icases Hw with ⟨%before, %rest, %whole, Hw, Htaken⟩
  unfold partsTaken
  cases flushed with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    icases Htaken with ⟨%none, Hbegun, Hlost, Hturn⟩
    iexists response, false, false, before, rest
    unfold turnOf
    simp only [Bool.false_eq_true, ↓reduceIte]
    iframe
    ipureintro; exact ⟨valid, whole, fun _ => none, nofun⟩
  | true =>
    simp only [↓reduceIte]
    icases Htaken with ⟨%none, Hbegun, Hlost, Hturn⟩
    iexists response, true, sentInParts request response, before, rest
    iframe
    ipureintro
    exact ⟨valid, whole, none, fun parts => by
      rw [sentInParts, Bool.and_eq_true] at parts; exact of_decide_eq_true parts.1⟩

omit [HasExt tcpExt] package_sem in
/-- The fields of the writer that `conclude` reads. -/
theorem ownReturned_fields (job w : Loc) (i : ReqId) (request : Wandler.Request) :
    ownReturned C job w i request ⊢
      (∃ begun : Bool, structFieldRef ResponseWriter go!"begun" w ↦ begun ∗
        ((⌜begun = true⌝ ∗ (structFieldRef ResponseWriter go!"begun" w ↦ begun -∗
            ownReturned C job w i request)) ∨
          ∃ status : w64, structFieldRef ResponseWriter go!"status" w ↦ status ∗
            (structFieldRef ResponseWriter go!"status" w ↦ status -∗
              structFieldRef ResponseWriter go!"begun" w ↦ begun -∗
              ownReturned C job w i request)) : IProp GF) := by
  unfold ownReturned partsLost
  iintro H
  icases H with (⟨%response, %flushed, %begun, %before, %rest, %right, Hw, Hbegun, Hlost, Hturn,
    Howed⟩ | ⟨%begun, Hbegun, Hlost, Hstatus⟩)
  · unfold ownWriterAfter
    iNamed Hw
    iexists begun
    iframe Hbegun
    iright
    iexists _
    iframe Hstatus
    iintro Hstatus Hbegun
    ileft
    iexists response, flushed, begun, before, rest
    iframe Hbegun Hlost Hturn Howed
    isplitr
    · ipureintro; exact right
    iexists fields
    iframe
  · iexists begun
    iframe Hbegun
    icases Hstatus with (%isBegun | ⟨%status, Hstatus⟩)
    · ileft
      isplitr
      · ipureintro; exact isBegun
      iintro Hbegun
      iright
      iexists begun
      iframe
      ileft; ipureintro; exact isBegun
    · iright
      iexists status
      iframe Hstatus
      iintro Hstatus Hbegun
      iright
      iexists begun
      iframe Hbegun Hlost
      iright
      iexists status
      iexact Hstatus

/-- `deliver` sends the response of a handler that has returned, or what is left of it, if its stream
still waits for it. The server keeps the request of the stream as the one that the handler has got
(`isHanded`), so what the handler returns is the response to it. -/
theorem wp_h2Conn_deliver (p job w : Loc) (stream : w64) (request : Wandler.Request) (share : Qp)
    (receiving : Option H2.Unfinished) (octets : Bytes) (calm : (H2.rawFrames octets).1 = []) :
    {{ W.inv ∗
        ownKeeping config C W c receiving p octets ∗
        isJob job stream (decide (request.method = ascii "HEAD")) ∗ isHanded job share request ∗
        ownReturned C job w ⟨tcpConn GF c, uint.nat stream⟩ request }}
      (App (App (App (Val (p @!! go.GoType.PointerType h2Conn.ty @!! go!"deliver")) (Val #job))
        (Val #w)) (Val #true))
    {{ (ok : Bool), RET #ok;
        if ok then ownKeeping config C W c receiving p octets else True }} := by
  wp_start as ⟨#Hinv, Hkeeping, #HisJob, #Hhanded, Hw⟩
  ihave #Hjob : (isJob job stream (decide (request.method = ascii "HEAD")) : IProp GF) $$ []
  · iexact HisJob
  iunfold isJob at Hjob
  icases Hjob with ⟨#Hstream, #HheadOnly, -⟩
  iunfold ownKeeping at Hkeeping
  icases Hkeeping with ⟨%streams, %heard, %all, Hserial, Hstreams⟩
  iunfold ownSerial at Hserial
  icases Hserial with ⟨%seen, %serial, Hc, Hp, %agrees, %isReceiving, %isAll⟩
  iunfold ownConn at Hp
  icases Hp with ⟨%pv, Hp, %same, Hdecoder, Hdates⟩
  obtain rfl := same.streams
  ihave #Hlog := ownNotes_log $$ Hdates
  wp_auto
  wp_apply wp_h2Conn_answering config C W c p job pv stream _ all heard $$ [$Hp $Hstreams $HisJob]
    as %st ⟨Hp, Hfound⟩
  icases Hfound with (⟨%isNull, Hstreams⟩ | ⟨%front, %kept, %back, %v, %found, Hst, Hmessage, Hothers⟩)
  · subst isNull
    wp_auto
    wp_apply wp_h2Log_end $$ Hlog
    iapply HΦ $$ %true
    simp only [↓reduceIte]
    unfold ownKeeping
    iexists pv.streams', heard, all
    iframe Hstreams
    iapply ownSerial_intro config C W c same agrees isReceiving isAll
    iframe
  obtain ⟨notNull, rfl, isStream, keeps, isActive, mine⟩ := found
  rw [decide_false_of notNull]
  iunfold ownReturned at Hw
  icases Hw with (⟨%response, %flushed, %begun, %before, %rest, %right, Hw, Hbegun, Hlost, Hturn,
    Howed⟩ | Hgone)
  rotate_left
  · -- The response does not become complete.
    iunfold partsLost at Hgone
    icases Hgone with ⟨%begun, Hbegun, Hlost, -⟩
    wp_auto
    wp_apply wp_h2Log_end $$ Hlog
    iapply HΦ $$ %true
    simp only [↓reduceIte]
    iapply ownKeeping_put config C W c receiving p st octets pv.streams' heard front back kept
    iframe Hothers
    isplitl [Hc Hp Hdecoder Hdates]
    · iapply ownSerial_intro config C W c same agrees isReceiving isAll
      iframe
    iapply ownKept_intro config C W c keeps
    iframe
  obtain ⟨valid, whole, isNone, notHead⟩ := right
  icases ownProgress_turn config C W c heard v kept isActive job mine share request response before
    begun isNone $$ [$Hmessage $Hturn $Hhanded] with ⟨%known, -, -⟩
  obtain ⟨mem, isProgress⟩ := known
  cases begun with
  | true =>
    simp only [↓reduceIte] at isProgress
    wp_auto
    ihave Hserial : (ownSerial config C W c p pv.streams' receiving octets heard
        (front ++ kept :: back) : IProp GF) $$ [Hc Hp Hdecoder Hdates]
    · iapply ownSerial_intro config C W c same agrees isReceiving isAll
      iframe
    rw [← isStream]
    wp_apply wp_h2Conn_end config C W c p st w v kept keeps pv.streams' receiving octets heard front
      back request mem response (notHead rfl) flushed before rest whole isProgress
      calm $$ [$Hinv $Hserial $Hst $Hw $Howed] as %ok Hafter
    cases ok with
    | false =>
      wp_auto
      iapply HΦ $$ %false
      simp only [Bool.false_eq_true, ↓reduceIte]
      itrivial
    | true =>
      simp only [↓reduceIte]
      icases Hafter with ⟨%after, Hserial, Hst⟩
      wp_auto
      wp_apply wp_h2Conn_advance config C W c p receiving octets $$ [$Hinv Hserial Hst Hothers]
        as %ok Hafter
      · iapply ownKeeping_put config C W c receiving p st octets pv.streams' heard front back
          after
        iframe
      iapply HΦ $$ Hafter
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte] at isProgress
  obtain rfl := isNone rfl
  rw [show ({ response with body := rest } : Response) = response by
    rw [← List.nil_append rest, ← whole]]
  ihave Hserial : (ownSerial config C W c p pv.streams' receiving octets heard
      (front ++ { kept with progress := .arrived (.ok request) } :: back) : IProp GF)
    $$ [Hc Hp Hdecoder Hdates]
  · iapply ownSerial_intro config C W c (same.keep config c _)
      (agrees.handled isAll isProgress.1) isReceiving rfl
    iframe
  unfold ownWriterAfter
  icases Hw with
    ⟨%responseFields, Hstatus, HfieldsAt, Hbody, -, HresponseFields, -⟩
  wp_auto
  wp_apply wp_ResponseWriter_content $$ Hbody as -
  wp_apply wp_h2Conn_respond config C W c p st v
    { kept with progress := .arrived (.ok request) } { keeps with early := nofun } pv.streams'
    receiving octets heard front back (.ok request) rfl isProgress.2 response valid responseFields _
    (decide (request.method = ascii "HEAD")) rfl (.inl calm) nofun
    $$ [$Hinv $Hserial $Hst $HresponseFields Howed] as %ok Hafter
  · unfold owesAnswer
    iexists .ok request
    isplitr
    · ipureintro; exact mem
    unfold StreamContract.owed PartsContract.toStream
    dsimp only
    rw [show H2.RequestState.method (.arrived (.ok request)) = request.method from rfl, isStream]
    iexact Howed
  cases ok with
  | false =>
    wp_auto
    iapply HΦ $$ %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    itrivial
  | true =>
    simp only [↓reduceIte]
    icases Hafter with ⟨%after, Hserial, Hst⟩
    wp_auto
    wp_apply wp_h2Conn_advance config C W c p receiving octets $$ [$Hinv Hserial Hst Hothers]
      as %ok Hafter
    · iapply ownKeeping_put config C W c receiving p st octets pv.streams' heard front back
        after
      iframe
    iapply HΦ $$ Hafter

/-! ## Whether the connection has nothing to do -/

/-- `isIdle` counts streams and jobs. The proofs do not need the answer. -/
theorem wp_h2Link_isIdle (mu : internal.sync.LockNames) (l s conn p reader jobs ended : Loc)
    (maxBlock : Nat) (receiving : Option H2.Unfinished) (octets : Bytes) :
    {{ isLink config C W c R total mu l s conn p reader jobs ended maxBlock ∗
        ownKeeping config C W c receiving p octets ∗ ownJobs W.body R total jobs }}
      (App (Val (l @!! go.GoType.PointerType h2Link.ty @!! go!"isIdle")) (Val #()))
    {{ (idle : Bool), RET #idle;
        ownKeeping config C W c receiving p octets ∗ ownJobs W.body R total jobs }} := by
  wp_start as ⟨#Hlink, Hkeeping, Hjobs⟩
  iunfold isLink at Hlink
  iNamed Hlink
  iunfold ownKeeping at Hkeeping
  icases Hkeeping with ⟨%streams, %heard, %all, Hserial, Hstreams⟩
  iunfold ownSerial at Hserial
  icases Hserial with ⟨%seen, %serial, Hc, Hp, %agrees, %isReceiving, %isAll⟩
  iunfold ownConn at Hp
  icases Hp with ⟨%pv, Hp, %same, Hdecoder, Hdates⟩
  obtain rfl := same.streams
  wp_auto
  wp_apply wp_h2Conn_active config C W c p pv all heard $$ [$Hp $Hstreams] as %count ⟨Hp, Hstreams⟩
  ihave Hkeeping : (ownKeeping config C W c receiving p octets : IProp GF)
    $$ [Hc Hp Hdecoder Hdates Hstreams]
  · unfold ownKeeping
    iexists pv.streams', heard, all
    iframe Hstreams
    iapply ownSerial_intro config C W c same agrees isReceiving isAll
    iframe
  by_cases none : count = W64 0
  · rw [decide_true_of none]
    wp_auto
    icases ownJobs_running W.body R total jobs $$ Hjobs with ⟨%running, Hrunning, Hclose⟩
    wp_apply wp_map_len $$ Hrunning as Hrunning
    ihave Hjobs := Hclose $$ Hrunning
    iapply HΦ
    iframe
  · rw [decide_false_of none]
    wp_auto
    iapply HΦ
    iframe

/-! ## The goroutine of a handler -/

/-- `w` has the fields that `conclude` reads, and `P`. It reads the status only if `begun` is false. -/
def HasFields (w : Loc) (P : IProp GF) : Prop :=
  P ⊢ (∃ begun : Bool, structFieldRef ResponseWriter go!"begun" w ↦ begun ∗
      ((⌜begun = true⌝ ∗ (structFieldRef ResponseWriter go!"begun" w ↦ begun -∗ P)) ∨
        ∃ status : w64, structFieldRef ResponseWriter go!"status" w ↦ status ∗
          (structFieldRef ResponseWriter go!"status" w ↦ status -∗
            structFieldRef ResponseWriter go!"begun" w ↦ begun -∗ P)) : IProp GF)

/-- `deliver` takes the response of the handler of `job`, for which the server has `P`. -/
def Delivers (p job w : Loc) (P : IProp GF) : Prop :=
  ∀ (receiving : Option H2.Unfinished) (octets : Bytes), (H2.rawFrames octets).1 = [] →
    {{ W.inv ∗ ownKeeping config C W c receiving p octets ∗ P }}
      (App (App (App (Val (p @!! go.GoType.PointerType h2Conn.ty @!! go!"deliver")) (Val #job))
        (Val #w)) (Val #true))
    {{ (ok : Bool), RET #ok;
        if ok then ownKeeping config C W c receiving p octets else True }}

/-- `conclude` sends nothing on a connection that is dead. -/
theorem wp_h2Link_conclude_dead (mu : internal.sync.LockNames)
    (l s conn p reader jobs ended : Loc) (maxBlock : Nat) (job w : Loc) (stream : w64)
    (headOnly : Bool) (P : IProp GF)
    (fields : HasFields w P) :
    {{ isLink config C W c R total mu l s conn p reader jobs ended maxBlock ∗
        isJob job stream headOnly ∗ P ∗
        structFieldRef h2Link go!"dead" l ↦ true }}
      (App (App (App (Val (l @!! go.GoType.PointerType h2Link.ty @!! go!"conclude"))
        (Val #job)) (Val #w)) (Val #true))
    {{ RET #(); structFieldRef h2Link go!"dead" l ↦ true }} := by
  wp_start as ⟨#Hlink, #HisJob, Hw, Hdead⟩
  iunfold isLink at Hlink
  iNamed Hlink
  icases Hrecord with ⟨%log, #log, #Hlog⟩
  iunfold isJob at HisJob
  icases HisJob with ⟨#Hstream, -, %entry, #Hentry⟩
  icases show P ⊢ _ from fields $$ Hw with ⟨%begun, Hbegun, Hstatus⟩
  wp_auto
  cases begun with
  | false =>
    icases Hstatus with (⟨%no, -⟩ | ⟨%status, Hstatus, -⟩)
    · cases no
    wp_auto
    wp_apply wp_h2Log_begin $$ Hlog
    wp_apply wp_h2Log_end $$ Hlog
    iapply HΦ $$ Hdead
  | true =>
    wp_auto
    wp_apply wp_h2Log_end $$ Hlog
    iapply HΦ $$ Hdead

/-- `conclude` sends the response of a handler that has returned. If that fails, the connection is
dead. -/
theorem wp_h2Link_conclude_alive (mu : internal.sync.LockNames)
    (l s conn p reader jobs ended : Loc) (maxBlock : Nat) (job w : Loc) (stream : w64)
    (headOnly : Bool) (P : IProp GF) (fields : HasFields w P)
    (delivers : Delivers config C W c p job w P) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler ∗
        W.inv ∗
        isLink config C W c R total mu l s conn p reader jobs ended maxBlock ∗
        structFieldRef h2Link go!"dead" l ↦ false ∗ ownJobs W.body R total jobs ∗
        ownAlive config C W c p reader maxBlock ∗
        isJob job stream headOnly ∗
        P }}
      (App (App (App (Val (l @!! go.GoType.PointerType h2Link.ty @!! go!"conclude"))
        (Val #job)) (Val #w)) (Val #true))
    {{ RET #(); ∃ dead : Bool, structFieldRef h2Link go!"dead" l ↦ dead ∗ ownJobs W.body R total jobs ∗
        if dead then True else ownAlive config C W c p reader maxBlock }} := by
  wp_start as ⟨#Hinv, #Hlink, Hdead, Hjobs, Halive, #HisJob, Hw⟩
  ihave #Hfields : (isLink config C W c R total mu l s conn p reader jobs ended maxBlock :
      IProp GF) $$ []
  · iexact Hlink
  iunfold isLink at Hfields
  iNamed Hfields
  iunfold ownAlive at Halive
  icases Halive with ⟨%receiving, %octets, Hkeeping, Hreader, %calm⟩
  icases Hrecord with ⟨%log, #log, #Hlog⟩
  ihave #Hjob : (isJob job stream headOnly : IProp GF) $$ []
  · iexact HisJob
  iunfold isJob at Hjob
  icases Hjob with ⟨#Hstream, -, %entry, #Hentry⟩
  icases show P ⊢ _ from fields $$ Hw with ⟨%begun, Hbegun, Hstatus⟩
  wp_auto
  generalize isFirst : (!begun) = first
  wp_join iprop("l" ∷ l_ptr ↦ l ∗ "w" ∷ w_ptr ↦ w ∗ "job" ∷ job_ptr ↦ job ∗
      "returned" ∷ returned_ptr ↦ true ∗ "Hw" ∷ P)
    at (if: _ then _ else _) with [l w job returned Hstatus Hbegun] as Hnext
  · cases begun with
    | false =>
      obtain rfl := isFirst
      rw [Bool.not_false]
      icases Hstatus with (⟨%no, -⟩ | ⟨%status, Hstatus, Hback⟩)
      · cases no
      wp_auto
      wp_apply wp_h2Log_begin $$ Hlog
      ihave Hw := Hback $$ Hstatus Hbegun
      iframe
      ipureintro; rfl
    | true =>
      obtain rfl := isFirst
      rw [Bool.not_true]
      wp_auto
      iframe l w job returned
      isplitr
      · ipureintro; rfl
      icases Hstatus with (⟨-, Hback⟩ | ⟨%status, Hstatus, Hback⟩)
      · iapply Hback $$ Hbegun
      · iapply Hback $$ Hstatus Hbegun
  iNamed Hnext
  wp_auto
  wp_apply delivers receiving octets calm $$ [$Hinv $Hkeeping $Hw] as %ok Hafter
  cases ok with
  | false =>
    wp_auto
    wp_apply wp_h2Link_fail config C W c R total mu l s conn p reader jobs ended maxBlock
      $$ [$Hlink $Hdead] as Hdead
    iapply HΦ
    iexists true
    iframe Hdead Hjobs
    simp only [↓reduceIte]
    itrivial
  | true =>
    simp only [↓reduceIte]
    wp_auto
    iapply HΦ
    iexists false
    iframe Hdead Hjobs
    simp only [Bool.false_eq_true, ↓reduceIte]
    iapply ownAlive_intro config C W c calm receiving
    iframe

/-- `conclude` sends the response of a handler that has returned, if the connection is not dead. -/
theorem wp_h2Link_conclude_with (mu : internal.sync.LockNames)
    (l s conn p reader jobs ended : Loc) (maxBlock : Nat) (job w : Loc) (stream : w64)
    (headOnly : Bool) (P : IProp GF) (fields : HasFields w P)
    (delivers : Delivers config C W c p job w P) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler ∗
        W.inv ∗
        isLink config C W c R total mu l s conn p reader jobs ended maxBlock ∗
        linkInv config C W c R total l p reader jobs maxBlock ∗
        isJob job stream headOnly ∗
        P }}
      (App (App (App (Val (l @!! go.GoType.PointerType h2Link.ty @!! go!"conclude"))
        (Val #job)) (Val #w)) (Val #true))
    {{ RET #(); linkInv config C W c R total l p reader jobs maxBlock }} := by
  iintro %Φ ⟨#Hinit, #Hinv, #Hlink, Hinside, #HisJob, Hw⟩ HΦ
  iunfold linkInv at Hinside
  iNamed Hinside
  icases Hstate with (⟨Hjobs, Halive⟩ | ⟨%isDead, Hrunning, Hreading⟩)
  rotate_left
  · subst isDead
    wp_apply wp_h2Link_conclude_dead config C W c R total mu l s conn p reader jobs ended
      maxBlock job _ stream _ P fields $$ [$Hlink $HisJob $Hw $Hdead] as Hdead
    iapply HΦ
    unfold linkInv
    iexists true
    iframe Hdead Hwaits
    iright
    iframe
    ipureintro; rfl
  cases dead with
  | true =>
    wp_apply wp_h2Link_conclude_dead config C W c R total mu l s conn p reader jobs ended
      maxBlock job _ stream _ P fields $$ [$Hlink $HisJob $Hw $Hdead] as Hdead
    iapply HΦ
    unfold linkInv
    iexists true
    iframe Hdead Hwaits
    ileft
    iframe
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    wp_apply wp_h2Link_conclude_alive config C W c R total mu l s conn p reader jobs ended maxBlock
      job _ stream headOnly P fields delivers
      $$ [$Hinit $Hinv $Hlink $Hdead $Hjobs $Halive $HisJob $Hw]
      as ⟨%dead, Hdead, Hjobs, Halive⟩
    iapply HΦ
    unfold linkInv
    iexists dead
    iframe Hdead Hwaits
    ileft
    iframe

/-- `conclude`, for a handler that had the whole request. -/
theorem wp_h2Link_conclude (mu : internal.sync.LockNames)
    (l s conn p reader jobs ended : Loc) (maxBlock : Nat) (job w : Loc) (stream : w64)
    (request : Wandler.Request) (share : Qp) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler ∗
        W.inv ∗
        isLink config C W c R total mu l s conn p reader jobs ended maxBlock ∗
        linkInv config C W c R total l p reader jobs maxBlock ∗
        isJob job stream (decide (request.method = ascii "HEAD")) ∗ isHanded job share request ∗
        ownReturned C job w ⟨tcpConn GF c, uint.nat stream⟩ request }}
      (App (App (App (Val (l @!! go.GoType.PointerType h2Link.ty @!! go!"conclude"))
        (Val #job)) (Val #w)) (Val #true))
    {{ RET #(); linkInv config C W c R total l p reader jobs maxBlock }} := by
  iintro %Φ ⟨#Hinit, #Hinv, #Hlink, Hinside, #HisJob, #Hhanded, Hw⟩ HΦ
  wp_apply wp_h2Link_conclude_with config C W c R total mu l s conn p reader jobs ended maxBlock job
    w stream _ iprop(isJob job stream (decide (request.method = ascii "HEAD")) ∗
      isHanded job share request ∗ ownReturned C job w ⟨tcpConn GF c, uint.nat stream⟩ request)
    (by
      unfold HasFields
      iintro ⟨#HisJob, #Hhanded, Hw⟩
      icases ownReturned_fields C job w _ request $$ Hw with ⟨%begun, Hbegun, Hstatus⟩
      iexists begun
      iframe Hbegun HisJob Hhanded
      iexact Hstatus)
    (fun receiving octets calm =>
      wp_h2Conn_deliver config C W c p job w stream request share receiving octets calm)
    $$ [$Hinit $Hinv $Hlink $Hinside $HisJob $Hhanded $Hw] as Hinside
  iapply HΦ $$ Hinside

/-- `leave` takes the job of a handler that has returned out of the map, and gives back the part of
what the handlers use that it had. -/
theorem wp_h2Link_leave (γs : ServerNames) (mu : internal.sync.LockNames)
    (l s conn p reader jobs ended : Loc) (maxBlock : Nat) (job : Loc)
    (request : Wandler.Request) (share : Qp) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler ∗ isServer γs R s ∗
        isLink config C W c R total mu l s conn p reader jobs ended maxBlock ∗
        linkInv config C W c R total l p reader jobs maxBlock ∗
        isHanded job share request ∗ R share }}
      (App (Val (l @!! go.GoType.PointerType h2Link.ty @!! go!"leave")) (Val #job))
    {{ RET #(); linkInv config C W c R total l p reader jobs maxBlock }} := by
  wp_start as ⟨#Hserver, #Hlink, Hinside, #Hhanded, HR⟩
  ihave #Hfields : (isLink config C W c R total mu l s conn p reader jobs ended maxBlock :
      IProp GF) $$ []
  · iexact Hlink
  iunfold isLink at Hfields
  iNamed Hfields
  iunfold linkInv at Hinside
  iNamed Hinside
  wp_auto
  icases Hstate with (⟨Hjobs, Halive⟩ | ⟨%isDead, Hrunning, Hreading⟩)
  rotate_left
  · -- The goroutine that reads has ended. It does not, while a job is in the map.
    subst isDead
    wp_apply wp_mapDelete $$ Hrunning with Hrunning
    have empty : GMap.delete job (∅ : GMap Loc Bool) = ∅ :=
      (GMap.lookup_empty_iff _).1 fun job' => by
        rw [GMap.lookup_delete_iff]; split <;> rfl
    rw [empty]
    wp_apply wp_map_len $$ Hrunning as Hrunning
    rw [show GMap.size (∅ : GMap Loc Bool) = 0 from (GMap.map_size_empty_iff _).2 rfl]
    wp_auto
    wp_apply sync.Cond.wp_Signal $$ Hended
    iapply HΦ
    unfold linkInv
    iexists true
    iframe Hdead Hwaits
    iright
    iframe
    ipureintro; rfl
  icases ownJobs_return W.body R total jobs job share request $$ Hjobs Hhanded HR
    with ⟨%running, Hrunning, Hclose⟩
  wp_apply wp_mapDelete $$ Hrunning with Hrunning
  ihave Hjobs := Hclose $$ Hrunning
  icases ownJobs_running W.body R total jobs $$ Hjobs with ⟨%left, Hrunning, Hclose⟩
  wp_apply wp_map_len $$ Hrunning as Hrunning
  ihave Hjobs := Hclose $$ Hrunning
  generalize isLast : decide (W64 ((GMap.size left : Nat) : Int) = W64 0) = last
  wp_join iprop("l" ∷ l_ptr ↦ l) with [l]
  · wp_apply sync.Cond.wp_Signal $$ Hended
    iframe
    ipureintro; rfl
  iintro l
  wp_auto
  cases dead with
  | true =>
    wp_auto
    iapply HΦ
    unfold linkInv
    iexists true
    iframe Hdead Hwaits
    ileft
    iframe
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    iunfold ownAlive at Halive
    icases Halive with ⟨%receiving, %octets, Hkeeping, Hreader, %calm⟩
    wp_auto
    wp_apply wp_h2Link_isIdle config C W c R total mu l s conn p reader jobs ended maxBlock
      receiving octets $$ [$Hlink $Hkeeping $Hjobs] as %idle ⟨Hkeeping, Hjobs⟩
    ihave Hinside : (linkInv config C W c R total l p reader jobs maxBlock : IProp GF)
      $$ [Hdead Hwaits Hjobs Hkeeping Hreader]
    · unfold linkInv
      iexists false
      iframe Hdead Hwaits
      ileft
      iframe Hjobs
      simp only [Bool.false_eq_true, ↓reduceIte]
      iapply ownAlive_intro config C W c calm receiving
      iframe
    cases idle with
    | false =>
      wp_auto
      iapply HΦ $$ Hinside
    | true =>
      wp_auto
      wp_apply wp_server_settle γs R s conn $$ [$Hserver] as %running -
      cases running with
      | true =>
        wp_auto
        iapply HΦ $$ Hinside
      | false =>
        wp_auto
        wp_apply wp_SetReadDeadline
        iapply HΦ $$ Hinside

/-- The writer that a handler gets. `sends` says that it may send parts of the response. Otherwise
the writer does not say where it sends to. -/
def newWriter (l job : Loc) (sends : Bool) : ResponseWriter :=
  { status' := W64 200, fields' := slice.nil, first' := go!"", body' := slice.nil,
    flushed' := false, stream' := null, link' := if sends then l else null,
    job' := if sends then job else null, begun' := false, lost' := false }

/-- One call of `h.ServeHTTP`, with the writer at `w` and the request at `rp`, returns and gives `Q`. -/
def answers (h : GoInterfaceOk) (w rp : Loc) (Q : IProp GF) : IProp GF :=
  iprop(∀ Ψ : val → IProp GF, (Q -∗ Ψ #()) -∗
    WP (App (App (Val #(methods h.ty go!"ServeHTTP" h.v)) (Val #w)) (Val #rp)) {{ Ψ }})

omit [HasExt tcpExt] in
/-- `callHandler` returns what the handler does. -/
theorem wp_callHandler_once (h : GoInterfaceOk) (w rp : Loc) (Q : IProp GF) :
    {{ answers h w rp Q }}
      (App (App (App (Val (@! callHandler)) (Val #(interface.ok h))) (Val #w)) (Val #rp))
    {{ RET #true; Q }} := by
  wp_start as Hcall
  unfold answers
  wp_auto
  wp_apply wp_with_defer_recover as %defer %pnc defer pnc
  wp_apply Hcall as HQ
  wp_apply wp_recoverPanic $$ [$pnc] as pnc
  iapply HΦ $$ HQ

/-- `handle` is the goroutine of a handler. It calls the handler, which gives `P`, and its part of
what the handlers use. Then `handle` sends the response. If the body of the request is arriving,
`body` is not null, and then the handler gets a writer that sends no parts of a response, as with a
request `HEAD`. -/
theorem wp_h2Link_handle_with (γs : ServerNames) (h : GoInterfaceOk) (mu : internal.sync.LockNames)
    (l s conn p reader jobs ended : Loc) (maxBlock : Nat) (job rp body : Loc) (stream : w64)
    (headOnly : Bool) (request : Wandler.Request) (share : Qp) (P : Loc → IProp GF)
    (fields : ∀ w, HasFields w (P w)) (delivers : ∀ w, Delivers config C W c p job w (P w)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler ∗
        W.inv ∗ isServer γs R s ∗
        isLink config C W c R total mu l s conn p reader jobs ended maxBlock ∗
        isJob job stream headOnly ∗ structFieldRef h2Job go!"body" job ↦□ body ∗
        isHanded job share request ∗
        (∀ w : Loc, w ↦ newWriter l job (!headOnly && decide (body = null)) -∗
          answers h w rp iprop(P w ∗ R share)) }}
      (App (App (App (Val (l @!! go.GoType.PointerType h2Link.ty @!! go!"handle")) (Val #job))
        (Val #(interface.ok h))) (Val #rp))
    {{ RET #(); (True : IProp GF) }} := by
  wp_start as ⟨#Hinv, #Hserver, #Hlink, #HisJob, #Hbody, #Hhanded, Hcall⟩
  ihave #Hfields : (isLink config C W c R total mu l s conn p reader jobs ended maxBlock :
      IProp GF) $$ []
  · iexact Hlink
  iunfold isLink at Hfields
  iNamed Hfields
  ihave #Hjob : (isJob job stream headOnly : IProp GF) $$ []
  · iexact HisJob
  iunfold isJob at Hjob
  icases Hjob with ⟨#Hstream, #HheadOnly, -⟩
  icases Hrecord with ⟨%log, #log, #Hlog⟩
  wp_auto
  irename «$r0» => Hw
  generalize «$r0_ptr» = w at *
  wp_join (v := #(!headOnly && decide (body = null))) at (if: _ then _ else #false)
    with [job] as job
  · cases headOnly
    · wp_auto
      iframe
      ipureintro; rfl
    · wp_auto
      iframe
      ipureintro; rfl
  generalize isSent : (!headOnly && decide (body = null)) = sends
  wp_join iprop("l" ∷ l_ptr ↦ l ∗ "job" ∷ job_ptr ↦ job ∗ "w" ∷ w_ptr ↦ w ∗
      "Hw" ∷ w ↦ newWriter l job sends)
    with [l job w Hw] as Hnext
  iNamed Hnext
  wp_auto
  wp_apply wp_callHandler_once h w rp iprop(P w ∗ R share) $$ [Hcall Hw] as ⟨Hw, HR⟩
  · iapply Hcall $$ %w Hw
  wp_apply sync.Mutex.wp_Lock $$ [$Hmu] as ⟨Hlocked, Hinside⟩
  wp_apply wp_h2Link_conclude_with config C W c R total mu l s conn p reader jobs ended maxBlock job
    _ stream headOnly (P w) (fields w) (delivers w) $$ [$Hinv $Hlink $Hinside $HisJob $Hw]
    as Hinside
  wp_apply wp_h2Log_take $$ Hlog as %over Hover
  wp_join iprop("l" ∷ l_ptr ↦ l ∗ "job" ∷ job_ptr ↦ job ∗
      "Hlocked" ∷ sync.ownMutex mu (structFieldRef h2Link go!"mu" l) ∗
      "Hinside" ∷ linkInv config C W c R total l p reader jobs maxBlock)
    with [l job over Hlocked Hinside Hover] as Hnext
  · wp_apply wp_h2Log_enter $$ Hlog as %letsGo -
    cases letsGo with
    | false =>
      wp_auto
      wp_apply wp_h2Log_tell $$ [$Hlog $Hover]
      iframe
      ipureintro; rfl
    | true =>
      wp_auto
      wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlocked $Hinside]
      wp_apply wp_h2Log_tell $$ [$Hlog $Hover]
      wp_apply sync.Mutex.wp_Lock $$ [$Hmu] as ⟨Hlocked, Hinside⟩
      wp_apply wp_h2Log_leave $$ Hlog
      iframe
      ipureintro; rfl
  iNamed Hnext
  wp_auto
  wp_apply wp_h2Link_leave config C W c R total γs mu l s conn p reader jobs ended maxBlock job
    request share $$ [$Hserver $Hlink $Hinside $Hhanded $HR] as Hinside
  wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlocked $Hinside]
  iapply HΦ
  itrivial

/-- What `handle` sends of a handler that had the whole request. -/
def ownAnswered (job : Loc) (stream : w64) (share : Qp) (request : Wandler.Request) (w : Loc) :
    IProp GF :=
  iprop(isJob job stream (decide (request.method = ascii "HEAD")) ∗ isHanded job share request ∗
    ownReturned C job w ⟨tcpConn GF c, uint.nat stream⟩ request)

omit package_sem in
theorem ownAnswered_fields (job : Loc) (stream : w64) (share : Qp) (request : Wandler.Request)
    (w : Loc) : HasFields w (ownAnswered C c job stream share request w : IProp GF) := by
  unfold HasFields ownAnswered
  iintro ⟨#HisJob, #Hhanded, Hw⟩
  icases ownReturned_fields C job w _ request $$ Hw with ⟨%begun, Hbegun, Hstatus⟩
  iexists begun
  iframe Hbegun HisJob Hhanded
  iexact Hstatus

/-- A writer that a handler gets, if it may send parts of the response: it can be given to a handler
that `isStreamHandler` speaks of. -/
theorem newWriter_start (mu : internal.sync.LockNames)
    (l s conn p reader jobs ended : Loc) (maxBlock : Nat) (job w : Loc) (stream : w64)
    (request : Wandler.Request) (share : Qp) (notNull : l ≠ null) :
    isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler ∗
        W.inv ∗ isLink config C W c R total mu l s conn p reader jobs ended maxBlock ∗
        isJob job stream (decide (request.method = ascii "HEAD")) ∗ isHanded job share request ∗
        W.parts ⟨tcpConn GF c, uint.nat stream⟩ request ∗ ownTurn job .whole ∗
        w ↦ newWriter l job (!decide (request.method = ascii "HEAD")) ⊢
      |==> (ownStreamWriter (partsTaken job w request) false w .initial ∗
        canFlush C.toStream.mayGive ⟨tcpConn GF c, uint.nat stream⟩ request
          (partsTaken job w request) (partsLost w) w : IProp GF) := by
  iintro ⟨#Hpkg, #Hinv, #Hlink, #HisJob, #Hhanded, #Hparts, Hturn, Hw⟩
  unfold newWriter
  iStructNamed Hw
  ipersist stream
  ipersist link
  ipersist job
  rename_i isStream isLink isJob
  imodintro
  ihave #Hflush := wp_ResponseWriter_Flush_http2 config C W c R total mu l s conn p reader jobs ended
    maxBlock job w _ _ stream _ request share notNull (by
      by_cases isHead : request.method = ascii "HEAD" <;> simp [isHead]) (fun notHead => by
      simp [notHead])
    $$ Hpkg Hinv Hlink HisJob Hhanded Hparts stream link job
  iframe Hflush
  unfold ownStreamWriter ownWriterAfter Response.initial
  iexists [], []
  isplitr
  · ipureintro; rfl
  isplitl [status fields first body flushed]
  · iexists slice.nil
    iframe
    rw [List.map_nil]
    isplitl [first body]
    · iapply ownBody_nil $$ first body
    isplitl []
    · iapply ownSlice_nil
    · iapply ownSliceCap_nil
  · simp only [Bool.false_eq_true, ↓reduceIte]
    unfold partsTaken
    dsimp only
    iframe

/-- `handle`, for a handler that gets the whole request. It is given what `isHandle` says, calls the
handler, and gives back the part of what the handlers use that it had. -/
theorem wp_h2Link_handle (pre : ReqId → Wandler.Request → IProp GF)
    (progress : ReqId → Wandler.Request → Response → Bool → IProp GF) (shown : Wandler.Request)
    (γs : ServerNames) (h : GoInterfaceOk) (mu : internal.sync.LockNames)
    (l s conn p reader jobs ended : Loc) (maxBlock : Nat) (job rp : Loc) (stream : w64)
    (request : Wandler.Request) (share : Qp) (notNull : l ≠ null)
    (same : progress ⟨tcpConn GF c, uint.nat stream⟩ shown =
      C.toStream.mayGive ⟨tcpConn GF c, uint.nat stream⟩ request) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler ∗
        W.inv ∗ isStreamHandler R pre progress h ∗
        isServer γs R s ∗
        isLink config C W c R total mu l s conn p reader jobs ended maxBlock ∗
        isJob job stream (decide (request.method = ascii "HEAD")) ∗
        structFieldRef h2Job go!"body" job ↦□ null ∗ isHanded job share request ∗
        W.parts ⟨tcpConn GF c, uint.nat stream⟩ request ∗
        ownTurn job .whole ∗ ownRequest rp shown ∗
        pre ⟨tcpConn GF c, uint.nat stream⟩ shown ∗ R share }}
      (App (App (App (Val (l @!! go.GoType.PointerType h2Link.ty @!! go!"handle")) (Val #job))
        (Val #(interface.ok h))) (Val #rp))
    {{ RET #(); (True : IProp GF) }} := by
  iintro %Φ ⟨#Hpkg, #Hinv, #Hhandler, #Hserver, #Hlink, #HisJob, #Hbody, #Hhanded, #Hparts, Hturn, Hr,
    Hpre, HR⟩ HΦ
  wp_apply wp_h2Link_handle_with config C W c R total γs h mu l s conn p reader jobs ended maxBlock
    job rp null stream _ request share (ownAnswered C c job stream share request)
    (ownAnswered_fields C c job stream share request)
    (fun w receiving octets calm =>
      wp_h2Conn_deliver config C W c p job w stream request share receiving octets calm)
    $$ [$Hpkg $Hinv $Hserver $Hlink $HisJob $Hbody $Hhanded Hturn Hr Hpre HR]
  · iintro %w Hw
    unfold answers
    iintro %Ψ HΨ
    rw [decide_true_of rfl, Bool.and_true]
    imod newWriter_start config C W c R total mu l s conn p reader jobs ended maxBlock job w stream
      request share notNull $$ [$Hpkg $Hinv $Hlink $HisJob $Hhanded $Hparts $Hturn $Hw]
      with ⟨Hw, #Hcan⟩
    iunfold isStreamHandler at Hhandler
    ihave #Hcan' : (canFlush progress ⟨tcpConn GF c, uint.nat stream⟩ shown
        (partsTaken job w request) (partsLost w) w : IProp GF) $$ []
    · unfold canFlush
      rw [same]
      iexact Hcan
    wp_apply Hhandler $$ [$Hr $Hw $Hcan' $Hpre $HR] as ⟨Hw, HR⟩
    rw [same]
    iapply HΨ
    iframe HR
    unfold ownAnswered
    iframe HisJob Hhanded
    iapply ownReturned_intro C job w ⟨tcpConn GF c, uint.nat stream⟩ request $$ Hw
  iapply HΦ
  itrivial

/-! ## The goroutine that reads -/

omit names in
/-- `noteStop` changes nothing that the proofs speak of. -/
theorem wp_h2Conn_noteStop (p : Loc) (v : h2Conn) :
    {{ (p ↦ v : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType h2Conn.ty @!! go!"noteStop")) (Val #()))
    {{ (stopping : Bool), RET #(); p ↦ { v with stopping' := stopping } }} := by
  wp_start as Hp
  wp_auto
  cases already : v.stopping' with
  | true =>
    wp_auto
    iapply HΦ $$ %v.stopping' Hp
  | false =>
    wp_auto
    wp_apply wp_h2Conn_limit $$ Hp as Hp
    iapply HΦ $$ %true Hp

/-- `take` gives the reader of the frames the octets that `tcp.Read` returns. Whether it returns any
or not, the connection is as the program keeps it. If it returns some, there may be whole frames. -/
theorem wp_h2Link_take (mu : internal.sync.LockNames) (l s conn p reader jobs ended : Loc)
    (maxBlock : Nat) (receiving : Option H2.Unfinished) (octets : Bytes)
    (calm : (H2.rawFrames octets).1 = []) :
    {{ W.inv ∗
        isLink config C W c R total mu l s conn p reader jobs ended maxBlock ∗
        ownKeeping config C W c receiving p octets ∗
        h2.ownReader reader maxBlock receiving octets }}
      (App (Val (l @!! go.GoType.PointerType h2Link.ty @!! go!"take")) (Val #reader))
    {{ (ok : Bool), RET #ok;
        if ok then ownFrames config C W c p reader maxBlock
        else ownAlive config C W c p reader maxBlock }} := by
  wp_start as ⟨#Hinv, #Hlink, Hkeeping, Hreader⟩
  iunfold isLink at Hlink
  iNamed Hlink
  iunfold ownKeeping at Hkeeping
  icases Hkeeping with ⟨%streams, %heard, %all, Hserial, Hstreams⟩
  iunfold ownSerial at Hserial
  icases Hserial with ⟨%seen, %serial, Hc, Hp, %agrees, %isReceiving, %isAll⟩
  unfold h2ReadSize
  wp_auto
  wp_apply wp_Read_http2 config.words H2.hpack C W c _ seen octets heard $$ [$Hinv $Hc]
    as %d %ok Hc
  cases ok with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    wp_auto
    iapply HΦ $$ %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    iapply ownAlive_intro config C W c calm receiving
    unfold ownKeeping ownSerial
    iframe Hreader
    iexists streams, heard, all
    iframe Hstreams
    iexists seen, serial
    iframe
    ipureintro; exact ⟨agrees, isReceiving, isAll⟩
  | true =>
    simp only [↓reduceIte]
    wp_auto
    wp_apply h2.wp_Reader_Add $$ Hreader as Hreader
    iapply HΦ $$ %true
    simp only [↓reduceIte]
    unfold ownFrames ownKeeping ownSerial
    iexists receiving, octets ++ d
    iframe Hreader
    iexists streams, heard, all
    iframe Hstreams
    iexists seen, serial
    iframe
    ipureintro; exact ⟨agrees, isReceiving, isAll⟩

/-- `read` waits for octets of the client without `mu`, and takes them with it. Meanwhile handlers
may have sent their responses, and the connection may be dead. If `read` returns true, it is not. -/
theorem wp_h2Link_read (γs : ServerNames) (q : Qp) (mu : internal.sync.LockNames)
    (l s conn p reader jobs ended : Loc) (maxBlock : Nat) (receiving : Option H2.Unfinished)
    (octets : Bytes) (calm : (H2.rawFrames octets).1 = []) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler ∗
        W.inv ∗ isServer γs R s ∗
        isLink config C W c R total mu l s conn p reader jobs ended maxBlock ∗
        ownStarted γs conn c q ∗ ownReading ∗
        sync.ownMutex mu (structFieldRef h2Link go!"mu" l) ∗
        structFieldRef h2Link go!"dead" l ↦ false ∗ ownWaits W.held l ∗
        ownJobs W.body R total jobs ∗
        ownKeeping config C W c receiving p octets ∗
        h2.ownReader reader maxBlock receiving octets }}
      (App (Val (l @!! go.GoType.PointerType h2Link.ty @!! go!"read")) (Val #reader))
    {{ (ok : Bool), RET #ok; ownStarted γs conn c q ∗ ownReading ∗
        sync.ownMutex mu (structFieldRef h2Link go!"mu" l) ∗ ownWaits W.held l ∗
        ownJobs W.body R total jobs ∗
        ∃ dead : Bool, structFieldRef h2Link go!"dead" l ↦ dead ∗ ⌜ok = true → dead = false⌝ ∗
          if dead then True
          else if ok then ownFrames config C W c p reader maxBlock
          else ownAlive config C W c p reader maxBlock }} := by
  wp_start as ⟨#Hinv, #Hserver, #Hlink, Hstarted, Hreading, Hlocked, Hdead, Hwaits, Hjobs,
    Hkeeping, Hreader⟩
  ihave #Hfields : (isLink config C W c R total mu l s conn p reader jobs ended maxBlock :
      IProp GF) $$ []
  · iexact Hlink
  iunfold isLink at Hfields
  iNamed Hfields
  icases Hrecord with ⟨%log, #log, #Hlog⟩
  unfold h2ReadSize
  wp_auto
  wp_apply wp_h2Link_isIdle config C W c R total mu l s conn p reader jobs ended maxBlock receiving
    octets $$ [$Hlink $Hkeeping $Hjobs] as %idle ⟨Hkeeping, Hjobs⟩
  wp_bind (If (Val _) _ (Val #false))
  iapply wp_wand (Φ := fun answer => iprop(∃ stops : Bool, ⌜answer = #stops⌝ ∗ l_ptr ↦ l ∗
    ownStarted γs conn c q)) $$ [l Hstarted]
  · cases idle with
    | false =>
      wp_auto
      iexists false
      iframe
      itrivial
    | true =>
      wp_auto
      wp_apply wp_server_setIdle γs R s conn c q true $$ [$Hserver $Hstarted] as %running Hstarted
      iexists !running
      iframe
      itrivial
  iintro %answer ⟨%stops, %isAnswer, l, Hstarted⟩
  subst isAnswer
  cases stops with
  | true =>
    wp_auto
    iapply HΦ $$ %false
    iframe Hstarted Hreading Hlocked Hwaits Hjobs
    iexists false
    iframe Hdead
    isplitr
    · ipureintro; intro no; cases no
    simp only [Bool.false_eq_true, ↓reduceIte]
    iapply ownAlive_intro config C W c calm receiving
    iframe
  | false =>
  wp_auto
  wp_apply wp_h2Log_take $$ Hlog as %over Hover
  wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlocked Hdead Hwaits Hjobs Hkeeping Hreader]
  · inext
    unfold linkInv
    iexists false
    iframe Hdead Hwaits
    ileft
    iframe Hjobs
    simp only [Bool.false_eq_true, ↓reduceIte]
    iapply ownAlive_intro config C W c calm receiving
    iframe
  wp_apply wp_h2Log_tell $$ [$Hlog $Hover]
  wp_apply wp_Wait
  wp_apply sync.Mutex.wp_Lock $$ [$Hmu] as ⟨Hlocked, Hinside⟩
  iunfold linkInv at Hinside
  iNamed Hinside
  icases Hstate with (⟨Hjobs, Halive⟩ | ⟨-, -, Hended⟩)
  rotate_left
  · iexfalso
    iapply ownReading_exclusive $$ Hreading Hended
  wp_apply wp_server_setIdle γs R s conn c q false $$ [$Hserver $Hstarted] as %running Hstarted
  cases dead with
  | true =>
    wp_auto
    iapply HΦ $$ %false
    iframe Hstarted Hreading Hlocked Hwaits Hjobs
    iexists true
    iframe Hdead
    isplitr
    · ipureintro; intro no; cases no
    simp only [↓reduceIte]
    itrivial
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte]
  iunfold ownAlive at Halive
  icases Halive with ⟨%receiving', %octets', Hkeeping, Hreader, %calm'⟩
  wp_auto
  cases running with
  | true =>
    wp_auto
    wp_apply wp_h2Link_take config C W c R total mu l s conn p reader jobs ended maxBlock receiving'
      octets' calm' $$ [$Hinv $Hlink $Hkeeping $Hreader] as %ok Halive
    iapply HΦ
    iframe Hstarted Hreading Hlocked Hwaits Hjobs
    iexists false
    iframe Hdead
    isplitr
    · ipureintro; intro _; rfl
    simp only [Bool.false_eq_true, ↓reduceIte]
    iexact Halive
  | false =>
    wp_auto
    wp_apply wp_h2Link_isIdle config C W c R total mu l s conn p reader jobs ended maxBlock
      receiving' octets' $$ [$Hlink $Hkeeping $Hjobs] as %idle' ⟨Hkeeping, Hjobs⟩
    cases idle' with
    | true =>
      wp_auto
      iapply HΦ $$ %false
      iframe Hstarted Hreading Hlocked Hwaits Hjobs
      iexists false
      iframe Hdead
      isplitr
      · ipureintro; intro no; cases no
      simp only [Bool.false_eq_true, ↓reduceIte]
      iapply ownAlive_intro config C W c calm' receiving'
      iframe
    | false =>
      wp_auto
      iunfold ownKeeping at Hkeeping
      icases Hkeeping with ⟨%streams, %heard, %all, Hserial, Hstreams⟩
      iunfold ownSerial at Hserial
      icases Hserial with ⟨%seen, %serial, Hc, Hp, %agrees, %isReceiving, %isAll⟩
      iunfold ownConn at Hp
      icases Hp with ⟨%pv, Hp, %same, Hdecoder, Hdates⟩
      wp_apply wp_h2Conn_noteStop p pv $$ Hp as %stopping Hp
      wp_apply wp_h2Link_take config C W c R total mu l s conn p reader jobs ended maxBlock
        receiving' octets' calm' $$ [$Hinv $Hlink Hc Hp Hdecoder Hdates Hstreams $Hreader] as %ok Halive
      · unfold ownKeeping
        iexists streams, heard, all
        iframe Hstreams
        iapply ownSerial_intro config C W c (v := { pv with stopping' := stopping }) { same with }
          agrees isReceiving isAll
        iframe
      iapply HΦ
      iframe Hstarted Hreading Hlocked Hwaits Hjobs
      iexists false
      iframe Hdead
      isplitr
      · ipureintro; intro _; rfl
      simp only [Bool.false_eq_true, ↓reduceIte]
      iexact Halive

end github_com.iasakura.wandler

end proof

end Perennial
