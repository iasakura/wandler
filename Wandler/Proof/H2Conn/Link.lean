/-
`h2Link` (`h2conn.go`): what the goroutines of a connection of HTTP/2 share, under its lock `mu`.

The goroutine that reads the connection and the goroutines of its handlers all send on it. Whoever
sends or receives holds `mu`, so that everything that happens on the connection happens in the order
in which the lock is taken. So `mu` protects what the program keeps of the connection (`ownKeeping`,
which has `ownHttp2`), exactly as the one goroutine of a connection had it before there were
handlers in goroutines of their own.

* `linkInv`: what `mu` protects. While the connection is not dead, that is `ownAlive`.
* `wp_h2Conn_deliver`: the response of a handler leaves, if its stream still waits for it.
* `wp_h2Link_handle`: the goroutine of a handler takes no more than `isHandle` gives it.
* `wp_h2Link_read`: the goroutine that reads gives up `mu` while it waits for octets.

The goroutine that reads has `ownReading` until it ends. Then the handlers have all returned, and it
takes back the share of the connection in what the handlers use.
-/
module

public import Wandler.Proof.H2Conn.Advance
public import Wandler.Proof.H2Conn.Handler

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
variable (config : Config) (C : PartsContract GF) (γ : GName) (c : w64)

namespace github_com.iasakura.wandler

/-! ## What the lock protects -/

/-- The goroutine that reads the connection has not ended. -/
def ownReading : IProp GF := ghostVar names.reading 1 ()

theorem ownReading_exclusive : ⊢ ownReading (GF := GF) -∗ ownReading -∗ False := by
  unfold ownReading
  iintro H H'
  icases ghostVar_valid_2 $$ H H' with %Hq
  have : (1 + 1 : Rat) ≤ 1 := Hq.1
  grind

/-- What the program keeps of a connection on which it may still send: the connection, and the
reader of its frames at `reader`, which has the octets that the program has not read yet. -/
def ownAlive (p reader : Loc) (maxBlock : Nat) : IProp GF :=
  iprop(∃ (receiving : Option H2.Unfinished) (octets : Bytes),
    ownKeeping config C γ c receiving p octets ∗ h2.ownReader reader maxBlock receiving octets)

variable (R : Qp → IProp GF) (total : Qp)

/-- What `mu` protects: whether the connection is dead, the jobs, and the connection if it is not
dead. When the goroutine that reads has ended, it has left `ownReading`, and no job. -/
def linkInv (l p reader jobs : Loc) (maxBlock : Nat) : IProp GF :=
  iprop(∃ dead : Bool,
    "Hdead" ∷ structFieldRef h2Link go!"dead" l ↦ dead ∗
    "Hstate" ∷ ((ownJobs R total jobs ∗
        if dead then True else ownAlive config C γ c p reader maxBlock) ∨
      (⌜dead = true⌝ ∗ jobs ↦$ (∅ : GMap Loc Bool) ∗ ownReading)))

/-- `l` is the link of the connection `c`, which the server at `s` knows as `conn`. -/
def isLink (mu : internal.sync.LockNames) (l s conn p reader jobs ended : Loc) (maxBlock : Nat) :
    IProp GF :=
  iprop("#server" ∷ structFieldRef h2Link go!"server" l ↦□ s ∗
    "#c" ∷ structFieldRef h2Link go!"c" l ↦□ conn ∗
    "#number" ∷ structFieldRef h2Link go!"number" l ↦□ c ∗
    "#conn" ∷ structFieldRef h2Link go!"conn" l ↦□ p ∗
    "#Hrecord" ∷ (∃ log : Loc, structFieldRef h2Link go!"log" l ↦□ log ∗ isH2Log log) ∗
    "#jobs" ∷ structFieldRef h2Link go!"jobs" l ↦□ jobs ∗
    "#ended" ∷ structFieldRef h2Link go!"ended" l ↦□ ended ∗
    "#Hmu" ∷ sync.isMutex mu (structFieldRef h2Link go!"mu" l)
      (linkInv config C γ c R total l p reader jobs maxBlock) ∗
    "#Hended" ∷ sync.isCond ended
      (interface.mk (go.GoType.PointerType sync.Mutex.ty) #(structFieldRef h2Link go!"mu" l)))

instance isLink_persistent (mu : internal.sync.LockNames) (l s conn p reader jobs ended : Loc)
    (maxBlock : Nat) :
    Persistent (isLink config C γ c R total mu l s conn p reader jobs ended maxBlock) := by
  unfold isLink named; infer_instance

/-! ## The response of a handler -/

/-- `deliver` sends the response of a handler that has returned, if its stream still waits for it.
The server keeps the request of the stream as the one that the handler has got (`isHanded`), so what
the handler returns is the response to it. -/
theorem wp_h2Conn_deliver (p job w : Loc) (stream : w64) (request : Wandler.Request) (share : Qp)
    (response : Response) (valid : response.Valid) (flushed : Bool)
    (receiving : Option H2.Unfinished)
    (octets : Bytes) :
    {{ httpInvAllAt config.words H2.hpack γ C ∗
        ownKeeping config C γ c receiving p octets ∗
        isJob job stream (decide (request.method = ascii "HEAD")) ∗ isHanded job share request ∗
        ownWriterAfter flushed w response ∗
        C.toStream.mayGive ⟨tcpConn GF c, uint.nat stream⟩ request response true }}
      (App (App (App (Val (p @!! go.GoType.PointerType h2Conn.ty @!! go!"deliver")) (Val #job))
        (Val #w)) (Val #true))
    {{ (ok : Bool), RET #ok;
        if ok then ownKeeping config C γ c receiving p octets else True }} := by
  wp_start as ⟨#Hinv, Hkeeping, #HisJob, #Hhanded, Hw, Hpost⟩
  iunfold isJob at HisJob
  icases HisJob with ⟨#Hstream, #HheadOnly⟩
  unfold handling
  iunfold ownKeeping at Hkeeping
  icases Hkeeping with ⟨%streams, %heard, %all, Hserial, Hstreams⟩
  iunfold ownSerial at Hserial
  icases Hserial with ⟨%seen, %serial, Hc, Hp, %agrees, %isReceiving, %isAll⟩
  iunfold ownConn at Hp
  icases Hp with ⟨%pv, Hp, %same, Hdecoder, Hdates⟩
  obtain rfl := same.streams
  ihave #Hlog := ownNotes_log $$ Hdates
  wp_auto
  wp_apply wp_h2Conn_find config C c p pv stream all heard $$ [$Hp $Hstreams]
    as %st ⟨Hp, Hfound⟩
  icases Hfound with (⟨%absent, Hstreams⟩ | ⟨%front, %kept, %back, %found, Hst, Hothers⟩)
  · obtain ⟨rfl, -⟩ := absent
    wp_auto
    wp_apply wp_h2Log_end $$ Hlog
    iapply HΦ $$ %true
    simp only [↓reduceIte]
    unfold ownKeeping
    iexists pv.streams', heard, all
    iframe Hstreams
    iapply ownSerial_intro config C γ c same agrees isReceiving isAll
    iframe
  obtain ⟨notNull, rfl, isStream⟩ := found
  iunfold ownKept at Hst
  icases Hst with ⟨%v, Hst, %keeps, Hmessage⟩
  rw [decide_false_of notNull]
  wp_auto
  -- The stream waits for another handler, or for none: nothing is sent.
  have leave : ∀ v' : h2Stream, v' = v →
      (ownHttp2 config.words H2.hpack C γ (tcpConn GF c) seen octets heard ∗ p ↦ pv ∗
          hpack.ownDecoder pv.decoder' serial.decoder ∗ ownNotes pv.dates' pv.log') ∗
        st ↦ v' ∗ ownProgress config C c heard v kept kept.progress ∗
        ownOthers config C c heard pv.streams' st front back ⊢
      ownKeeping config C γ c receiving p octets := fun v' isV => by
    subst isV
    iintro ⟨Hserial, Hst, Hmessage, Hothers⟩
    iapply ownKeeping_put config C γ c receiving p st octets pv.streams' heard front back kept
    iframe Hothers
    isplitl [Hserial]
    · iapply ownSerial_intro config C γ c same agrees isReceiving isAll
      iexact Hserial
    iapply ownKept_intro config C c keeps
    iframe
  by_cases isHandling : v.progress' = W64 4
  rotate_left
  · rw [decide_false_of isHandling]
    wp_auto
    wp_apply wp_h2Log_end $$ Hlog
    iapply HΦ $$ %true
    simp only [↓reduceIte]
    iapply leave v rfl
    iframe
  rw [decide_true_of isHandling]
  wp_auto
  by_cases mine : v.job' = job
  rotate_left
  · rw [decide_false_of mine]
    wp_auto
    wp_apply wp_h2Log_end $$ Hlog
    iapply HΦ $$ %true
    simp only [↓reduceIte]
    iapply leave v rfl
    iframe
  rw [decide_true_of mine]
  wp_auto
  -- The request of the stream is the one that this handler has got.
  ihave %handled := ownProgress_handling config C c heard v kept isHandling $$ Hmessage
  obtain ⟨request', isRequest⟩ := handled
  rw [isRequest]
  iunfold ownProgress at Hmessage
  icases Hmessage with ⟨%right, %share', Hjob⟩
  rw [mine]
  ihave %agree : ⌜share' = share ∧ request' = request⌝ $$ [Hjob]
  · iapply isHanded_agree job share' share request' request $$ [Hjob] Hhanded
    unfold isHanded
    iexact Hjob
  obtain ⟨-, rfl⟩ := agree
  have isStream' : uint.nat stream = kept.stream := isStream.symm
  ihave Hserial : (ownSerial config C γ c p pv.streams' receiving octets heard
      (front ++ { kept with progress := .arrived (.ok request') } :: back) : IProp GF)
    $$ [Hc Hp Hdecoder Hdates]
  · iapply ownSerial_intro config C γ c (same.keep config c _)
      (agrees.handled isAll isRequest) isReceiving rfl
    iframe
  unfold ownWriterAfter
  icases Hw with
    ⟨%responseFields, %body, Hstatus, HfieldsAt, HbodyAt, -, HresponseFields, -, Hbody, -⟩
  wp_auto
  wp_apply wp_h2Conn_respond config C γ c p st v
    { kept with progress := .arrived (.ok request') } { keeps with } pv.streams' receiving octets
    heard front back (.ok request') rfl right.2.1 response valid responseFields body _ _
    (decide (request'.method = ascii "HEAD")) rfl
    $$ [$Hinv $Hserial $Hst $HresponseFields $Hbody Hpost] as %ok Hafter
  · unfold owesAnswer
    iexists .ok request'
    isplitr
    · ipureintro; exact right.2.2
    unfold StreamContract.owed StreamContract.mayGive
    rw [show H2.RequestState.method (.arrived (.ok request')) = request'.method from rfl,
      ← isStream']
    iexact Hpost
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
    wp_apply wp_h2Conn_advance config C γ c p receiving octets $$ [$Hinv Hserial Hst Hothers]
      as %ok Hafter
    · iapply ownKeeping_put config C γ c receiving p st octets pv.streams' heard front back
        after
      iframe
    iapply HΦ $$ Hafter

/-! ## Whether the connection has nothing to do -/

/-- `isIdle` counts streams and jobs. The proofs do not need the answer. -/
theorem wp_h2Link_isIdle (mu : internal.sync.LockNames) (l s conn p reader jobs ended : Loc)
    (maxBlock : Nat) (receiving : Option H2.Unfinished) (octets : Bytes) :
    {{ isLink config C γ c R total mu l s conn p reader jobs ended maxBlock ∗
        ownKeeping config C γ c receiving p octets ∗ ownJobs R total jobs }}
      (App (Val (l @!! go.GoType.PointerType h2Link.ty @!! go!"isIdle")) (Val #()))
    {{ (idle : Bool), RET #idle;
        ownKeeping config C γ c receiving p octets ∗ ownJobs R total jobs }} := by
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
  wp_apply wp_h2Conn_active config C c p pv all heard $$ [$Hp $Hstreams] as %count ⟨Hp, Hstreams⟩
  ihave Hkeeping : (ownKeeping config C γ c receiving p octets : IProp GF)
    $$ [Hc Hp Hdecoder Hdates Hstreams]
  · unfold ownKeeping
    iexists pv.streams', heard, all
    iframe Hstreams
    iapply ownSerial_intro config C γ c same agrees isReceiving isAll
    iframe
  by_cases none : count = W64 0
  · rw [decide_true_of none]
    wp_auto
    icases ownJobs_running R total jobs $$ Hjobs with ⟨%running, Hrunning, Hclose⟩
    wp_apply wp_map_len $$ Hrunning as Hrunning
    ihave Hjobs := Hclose $$ Hrunning
    iapply HΦ
    iframe
  · rw [decide_false_of none]
    wp_auto
    iapply HΦ
    iframe

/-! ## The goroutine of a handler -/

/-- `conclude` does nothing on a connection that is dead. -/
theorem wp_h2Link_conclude_dead (mu : internal.sync.LockNames)
    (l s conn p reader jobs ended : Loc) (maxBlock : Nat) (job w : Loc) (stream : w64)
    (headOnly : Bool) (response : Response) (flushed : Bool) (e : LogEntry) :
    {{ isLink config C γ c R total mu l s conn p reader jobs ended maxBlock ∗
        isJob job stream headOnly ∗ ownWriterAfter flushed w response ∗
        structFieldRef h2Link go!"dead" l ↦ true }}
      (App (App (App (App (Val (l @!! go.GoType.PointerType h2Link.ty @!! go!"conclude"))
        (Val #job)) (Val #w)) (Val #true)) (Val #e))
    {{ RET #(); structFieldRef h2Link go!"dead" l ↦ true }} := by
  wp_start as ⟨#Hlink, #HisJob, Hw, Hdead⟩
  iunfold isLink at Hlink
  iNamed Hlink
  icases Hrecord with ⟨%log, #log, #Hlog⟩
  iunfold isJob at HisJob
  icases HisJob with ⟨#Hstream, -⟩
  iunfold ownWriterAfter at Hw
  iNamed Hw
  wp_auto
  wp_apply wp_h2Log_begin $$ Hlog
  wp_apply wp_h2Log_end $$ Hlog
  iapply HΦ $$ Hdead

/-- `conclude` sends the response of a handler that has returned. If that fails, the connection is
dead. -/
theorem wp_h2Link_conclude (γs : ServerNames) (mu : internal.sync.LockNames)
    (l s conn p reader jobs ended : Loc) (maxBlock : Nat) (job w : Loc) (stream : w64)
    (request : Wandler.Request) (share : Qp) (response : Response) (valid : response.Valid)
    (flushed : Bool) (e : LogEntry) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler ∗
        httpInvAllAt config.words H2.hpack γ C ∗ isServer γs R s ∗
        isLink config C γ c R total mu l s conn p reader jobs ended maxBlock ∗
        structFieldRef h2Link go!"dead" l ↦ false ∗ ownJobs R total jobs ∗
        ownAlive config C γ c p reader maxBlock ∗
        isJob job stream (decide (request.method = ascii "HEAD")) ∗ isHanded job share request ∗
        ownWriterAfter flushed w response ∗
        C.toStream.mayGive ⟨tcpConn GF c, uint.nat stream⟩ request response true }}
      (App (App (App (App (Val (l @!! go.GoType.PointerType h2Link.ty @!! go!"conclude"))
        (Val #job)) (Val #w)) (Val #true)) (Val #e))
    {{ RET #(); ∃ dead : Bool, structFieldRef h2Link go!"dead" l ↦ dead ∗ ownJobs R total jobs ∗
        if dead then True else ownAlive config C γ c p reader maxBlock }} := by
  wp_start as ⟨#Hinv, #Hserver, #Hlink, Hdead, Hjobs, Halive, #HisJob, #Hhanded, Hw, Hpost⟩
  ihave #Hfields : (isLink config C γ c R total mu l s conn p reader jobs ended maxBlock :
      IProp GF) $$ []
  · iexact Hlink
  iunfold isLink at Hfields
  iNamed Hfields
  iunfold ownAlive at Halive
  icases Halive with ⟨%receiving, %octets, Hkeeping, Hreader⟩
  icases Hrecord with ⟨%log, #log, #Hlog⟩
  ihave #Hjob : (isJob job stream (decide (request.method = ascii "HEAD")) : IProp GF) $$ []
  · iexact HisJob
  iunfold isJob at Hjob
  icases Hjob with ⟨#Hstream, -⟩
  iunfold ownWriterAfter at Hw
  iNamed Hw
  wp_auto
  wp_apply wp_h2Log_begin $$ Hlog
  ihave Hw : (ownWriterAfter flushed w response : IProp GF)
    $$ [Hstatus HfieldsAt HbodyAt Hflushed Hfields HfieldsCap Hbody HbodyCap]
  · unfold ownWriterAfter
    iexists fields, body
    iframe
  wp_apply wp_h2Conn_deliver config C γ c p job w stream request share response valid flushed
    receiving octets $$ [$Hinv $Hkeeping $HisJob $Hhanded $Hw $Hpost] as %ok Hafter
  cases ok with
  | false =>
    wp_auto
    wp_apply wp_SetReadDeadline
    iapply HΦ
    iexists true
    iframe Hdead Hjobs
    simp only [↓reduceIte]
    itrivial
  | true =>
    simp only [↓reduceIte]
    wp_auto
    wp_apply wp_h2Link_isIdle config C γ c R total mu l s conn p reader jobs ended maxBlock
      receiving octets $$ [$Hlink $Hafter $Hjobs] as %idle ⟨Hkeeping, Hjobs⟩
    cases idle with
    | false =>
      wp_auto
      iapply HΦ
      iexists false
      iframe Hdead Hjobs
      simp only [Bool.false_eq_true, ↓reduceIte]
      unfold ownAlive
      iexists receiving, octets
      iframe
    | true =>
      wp_auto
      wp_apply wp_server_settle γs R s conn $$ [$Hserver] as %running -
      cases running with
      | true =>
        wp_auto
        iapply HΦ
        iexists false
        iframe Hdead Hjobs
        simp only [Bool.false_eq_true, ↓reduceIte]
        unfold ownAlive
        iexists receiving, octets
        iframe
      | false =>
        wp_auto
        wp_apply wp_SetReadDeadline
        iapply HΦ
        iexists false
        iframe Hdead Hjobs
        simp only [Bool.false_eq_true, ↓reduceIte]
        unfold ownAlive
        iexists receiving, octets
        iframe

/-- `handle` is the goroutine of a handler. It is given what `isHandle` says, calls the handler,
and gives back the part of what the handlers use that it had. -/
theorem wp_h2Link_handle (γs : ServerNames) (h : GoInterfaceOk) (mu : internal.sync.LockNames)
    (l s conn p reader jobs ended : Loc) (maxBlock : Nat) (job rp : Loc) (stream : w64)
    (request : Wandler.Request) (share : Qp) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler ∗
        httpInvAllAt config.words H2.hpack γ C ∗ isStreamHandler R C.pre C.toStream.mayGive h ∗
        isServer γs R s ∗
        isLink config C γ c R total mu l s conn p reader jobs ended maxBlock ∗
        isJob job stream (decide (request.method = ascii "HEAD")) ∗ isHanded job share request ∗
        ownRequest rp request ∗ C.pre ⟨tcpConn GF c, uint.nat stream⟩ request ∗ R share }}
      (App (App (App (Val (l @!! go.GoType.PointerType h2Link.ty @!! go!"handle")) (Val #job))
        (Val #(interface.ok h))) (Val #rp))
    {{ RET #(); (True : IProp GF) }} := by
  wp_start as ⟨#Hinv, #Hhandler, #Hserver, #Hlink, #HisJob, #Hhanded, Hr, Hpre, HR⟩
  ihave #Hfields : (isLink config C γ c R total mu l s conn p reader jobs ended maxBlock :
      IProp GF) $$ []
  · iexact Hlink
  iunfold isLink at Hfields
  iNamed Hfields
  icases Hrecord with ⟨%log, #log, #Hlog⟩
  iunfold isH2Log at Hlog
  icases Hlog with ⟨%function, %lock, -, -, #Hfunction, -⟩
  iunfold ownRequest at Hr
  icases Hr with ⟨%reqFields, %capacity, Hr, HreqFields⟩
  wp_auto
  wp_apply wp_startEntry as %e -
  ihave Hr : (ownRequest rp request : IProp GF) $$ [Hr HreqFields]
  · unfold ownRequest
    iexists reqFields, capacity
    iframe
  irename «$r0» => Hw
  generalize «$r0_ptr» = w at *
  iStructNamed Hw
  ipersist stream
  ihave #Hflush := wp_ResponseWriter_Flush_nothing C.toStream.mayGive
    ⟨tcpConn GF c, uint.nat stream⟩ request w $$ stream
  wp_apply wp_callHandler_stream R C.pre C.toStream.mayGive h w _ ⟨tcpConn GF c, uint.nat stream⟩
    request share nothingTaken iprop(False)
    $$ [$Hhandler $Hr status fields body flushed $Hflush $Hpre $HR] as ⟨Hafter, HR⟩
  · unfold ownStreamWriter ownWriterAfter Response.initial
    iexists [], []
    isplitr
    · ipureintro; rfl
    isplitl
    · iexists slice.nil, slice.nil
      iframe
      rw [List.map_nil]
      isplitl []
      · iapply ownSlice_nil
      isplitl []
      · iapply ownSliceCap_nil
      isplitl []
      · iapply ownSlice_nil
      · iapply ownSliceCap_nil
    · simp only [Bool.false_eq_true, ↓reduceIte]
      unfold nothingTaken
      isplitl
      · ipureintro; trivial
      · itrivial
  icases Hafter with (⟨%response, %flushed, Hw, %valid, Hpost⟩ | Hlost)
  rotate_left
  · iexfalso; iexact Hlost
  ihave Hw := ownStreamWriter_whole flushed w response $$ Hw
  wp_apply sync.Mutex.wp_Lock $$ [$Hmu] as ⟨Hlocked, Hinside⟩
  iunfold linkInv at Hinside
  iNamed Hinside
  icases Hstate with (⟨Hjobs, Halive⟩ | ⟨%isDead, Hrunning, Hreading⟩)
  rotate_left
  · -- The goroutine that reads has ended. It does not, while a job is in the map.
    subst isDead
    wp_apply wp_mapDelete $$ Hrunning with Hrunning
    have empty : GMap.delete job (∅ : GMap Loc Bool) = ∅ :=
      (GMap.lookup_empty_iff _).1 fun job' => by
        rw [GMap.lookup_delete_iff]; split <;> rfl
    rw [empty]
    wp_apply wp_h2Link_conclude_dead config C γ c R total mu l s conn p reader jobs ended
      maxBlock job _ stream _ response flushed e $$ [$Hlink $HisJob $Hw $Hdead] as Hdead
    wp_apply wp_map_len $$ Hrunning as Hrunning
    rw [show GMap.size (∅ : GMap Loc Bool) = 0 from (GMap.map_size_empty_iff _).2 rfl]
    wp_auto
    wp_apply sync.Cond.wp_Signal $$ Hended
    wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlocked Hdead Hrunning Hreading]
    · inext
      unfold linkInv
      iexists true
      iframe Hdead
      iright
      iframe
      ipureintro; rfl
    iapply HΦ
    itrivial
  icases ownJobs_return R total jobs job share request $$ Hjobs Hhanded HR
    with ⟨%running, Hrunning, Hclose⟩
  wp_apply wp_mapDelete $$ Hrunning with Hrunning
  ihave Hjobs := Hclose $$ Hrunning
  cases dead with
  | true =>
    wp_apply wp_h2Link_conclude_dead config C γ c R total mu l s conn p reader jobs ended
      maxBlock job _ stream _ response flushed e $$ [$Hlink $HisJob $Hw $Hdead] as Hdead
    icases ownJobs_running R total jobs $$ Hjobs with ⟨%left, Hrunning, Hclose⟩
    wp_apply wp_map_len $$ Hrunning as Hrunning
    ihave Hjobs := Hclose $$ Hrunning
    by_cases none : W64 ((GMap.size left : Nat) : Int) = W64 0
    · rw [decide_true_of none]
      wp_auto
      wp_apply sync.Cond.wp_Signal $$ Hended
      wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlocked Hdead Hjobs]
      · inext
        unfold linkInv
        iexists true
        iframe Hdead
        ileft
        iframe Hjobs
        simp only [↓reduceIte]
        itrivial
      iapply HΦ
      itrivial
    · rw [decide_false_of none]
      wp_auto
      wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlocked Hdead Hjobs]
      · inext
        unfold linkInv
        iexists true
        iframe Hdead
        ileft
        iframe Hjobs
        simp only [↓reduceIte]
        itrivial
      iapply HΦ
      itrivial
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    wp_apply wp_h2Link_conclude config C γ c R total γs mu l s conn p reader jobs ended maxBlock job
      w stream request share response valid flushed e
      $$ [$Hinv $Hserver $Hlink $Hdead $Hjobs $Halive $HisJob $Hhanded $Hw $Hpost]
      as ⟨%dead, Hdead, Hjobs, Halive⟩
    icases ownJobs_running R total jobs $$ Hjobs with ⟨%left, Hrunning, Hclose⟩
    wp_apply wp_map_len $$ Hrunning as Hrunning
    ihave Hjobs := Hclose $$ Hrunning
    by_cases none : W64 ((GMap.size left : Nat) : Int) = W64 0
    · rw [decide_true_of none]
      wp_auto
      wp_apply sync.Cond.wp_Signal $$ Hended
      wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlocked Hdead Hjobs Halive]
      · inext
        unfold linkInv
        iexists dead
        iframe Hdead
        ileft
        iframe
      iapply HΦ
      itrivial
    · rw [decide_false_of none]
      wp_auto
      wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlocked Hdead Hjobs Halive]
      · inext
        unfold linkInv
        iexists dead
        iframe Hdead
        ileft
        iframe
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
or not, the connection is as the program keeps it. -/
theorem wp_h2Link_take (mu : internal.sync.LockNames) (l s conn p reader jobs ended : Loc)
    (maxBlock : Nat) (receiving : Option H2.Unfinished) (octets : Bytes) :
    {{ httpInvAllAt config.words H2.hpack γ C ∗
        isLink config C γ c R total mu l s conn p reader jobs ended maxBlock ∗
        ownKeeping config C γ c receiving p octets ∗
        h2.ownReader reader maxBlock receiving octets }}
      (App (Val (l @!! go.GoType.PointerType h2Link.ty @!! go!"take")) (Val #reader))
    {{ (ok : Bool), RET #ok; ownAlive config C γ c p reader maxBlock }} := by
  wp_start as ⟨#Hinv, #Hlink, Hkeeping, Hreader⟩
  iunfold isLink at Hlink
  iNamed Hlink
  iunfold ownKeeping at Hkeeping
  icases Hkeeping with ⟨%streams, %heard, %all, Hserial, Hstreams⟩
  iunfold ownSerial at Hserial
  icases Hserial with ⟨%seen, %serial, Hc, Hp, %agrees, %isReceiving, %isAll⟩
  unfold readSize
  wp_auto
  wp_apply wp_Read_http2 config.words H2.hpack C γ c _ seen octets heard $$ [$Hinv $Hc]
    as %d %ok Hc
  cases ok with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    wp_auto
    iapply HΦ $$ %false
    unfold ownAlive ownKeeping ownSerial
    iexists receiving, octets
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
    unfold ownAlive ownKeeping ownSerial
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
    (octets : Bytes) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler ∗
        httpInvAllAt config.words H2.hpack γ C ∗ isServer γs R s ∗
        isLink config C γ c R total mu l s conn p reader jobs ended maxBlock ∗
        ownStarted γs conn c q ∗ ownReading ∗
        sync.ownMutex mu (structFieldRef h2Link go!"mu" l) ∗
        structFieldRef h2Link go!"dead" l ↦ false ∗ ownJobs R total jobs ∗
        ownKeeping config C γ c receiving p octets ∗
        h2.ownReader reader maxBlock receiving octets }}
      (App (Val (l @!! go.GoType.PointerType h2Link.ty @!! go!"read")) (Val #reader))
    {{ (ok : Bool), RET #ok; ownStarted γs conn c q ∗ ownReading ∗
        sync.ownMutex mu (structFieldRef h2Link go!"mu" l) ∗ ownJobs R total jobs ∗
        ∃ dead : Bool, structFieldRef h2Link go!"dead" l ↦ dead ∗ ⌜ok = true → dead = false⌝ ∗
          if dead then True else ownAlive config C γ c p reader maxBlock }} := by
  wp_start as ⟨#Hinv, #Hserver, #Hlink, Hstarted, Hreading, Hlocked, Hdead, Hjobs, Hkeeping,
    Hreader⟩
  ihave #Hfields : (isLink config C γ c R total mu l s conn p reader jobs ended maxBlock :
      IProp GF) $$ []
  · iexact Hlink
  iunfold isLink at Hfields
  iNamed Hfields
  unfold readSize
  wp_auto
  wp_apply wp_h2Link_isIdle config C γ c R total mu l s conn p reader jobs ended maxBlock receiving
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
    iframe Hstarted Hreading Hlocked Hjobs
    iexists false
    iframe Hdead
    isplitr
    · ipureintro; intro no; cases no
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold ownAlive
    iexists receiving, octets
    iframe
  | false =>
  wp_auto
  wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlocked Hdead Hjobs Hkeeping Hreader]
  · inext
    unfold linkInv
    iexists false
    iframe Hdead
    ileft
    iframe Hjobs
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold ownAlive
    iexists receiving, octets
    iframe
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
    iframe Hstarted Hreading Hlocked Hjobs
    iexists true
    iframe Hdead
    isplitr
    · ipureintro; intro no; cases no
    simp only [↓reduceIte]
    itrivial
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte]
  iunfold ownAlive at Halive
  icases Halive with ⟨%receiving', %octets', Hkeeping, Hreader⟩
  wp_auto
  cases running with
  | true =>
    wp_auto
    wp_apply wp_h2Link_take config C γ c R total mu l s conn p reader jobs ended maxBlock receiving'
      octets' $$ [$Hinv $Hlink $Hkeeping $Hreader] as %ok Halive
    iapply HΦ
    iframe Hstarted Hreading Hlocked Hjobs
    iexists false
    iframe Hdead
    isplitr
    · ipureintro; intro _; rfl
    simp only [Bool.false_eq_true, ↓reduceIte]
    iexact Halive
  | false =>
    wp_auto
    wp_apply wp_h2Link_isIdle config C γ c R total mu l s conn p reader jobs ended maxBlock
      receiving' octets' $$ [$Hlink $Hkeeping $Hjobs] as %idle' ⟨Hkeeping, Hjobs⟩
    cases idle' with
    | true =>
      wp_auto
      iapply HΦ $$ %false
      iframe Hstarted Hreading Hlocked Hjobs
      iexists false
      iframe Hdead
      isplitr
      · ipureintro; intro no; cases no
      simp only [Bool.false_eq_true, ↓reduceIte]
      unfold ownAlive
      iexists receiving', octets'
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
      wp_apply wp_h2Link_take config C γ c R total mu l s conn p reader jobs ended maxBlock
        receiving' octets' $$ [$Hinv $Hlink Hc Hp Hdecoder Hdates Hstreams $Hreader] as %ok Halive
      · unfold ownKeeping
        iexists streams, heard, all
        iframe Hstreams
        iapply ownSerial_intro config C γ c (v := { pv with stopping' := stopping }) { same with }
          agrees isReceiving isAll
        iframe
      iapply HΦ
      iframe Hstarted Hreading Hlocked Hjobs
      iexists false
      iframe Hdead
      isplitr
      · ipureintro; intro _; rfl
      simp only [Bool.false_eq_true, ↓reduceIte]
      iexact Halive

end github_com.iasakura.wandler

end proof

end Perennial
