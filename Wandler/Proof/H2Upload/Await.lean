/-
How a handler waits for the body of its request over HTTP/2, and takes it (`await` and `takeBody` in
`h2upload.go`).

* `arriving_open`: the stream of a handler whose body is still arriving.
* `wp_h2Link_await`: `await`.
* `wp_h2Link_takeBody`: `takeBody`.
-/
module

public import Wandler.Proof.H2Upload.Receive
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
variable (config : Config) (C : UploadAllContract GF) (γ : UploadNames) (bodies : GName) (c : w64)
variable (R : Qp → IProp GF) (total : Qp)

namespace github_com.iasakura.wandler

/-- While the body of a request is arriving, its handler has sent nothing. -/
theorem arriving_open {heard : List (Nat × Except Refusal Wandler.Request)} {v : h2Stream}
    {kept : H2.Kept} {at' : Loc} {e : UploadEntry} {share : Qp} {arrived : Bytes}
    (isActive : v.progress' = W64 4) :
    ownProgress config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c heard v kept
          kept.progress ∗
        isHanded v.job' share (e.standIn at') ∗ isUploadBody bodies at' e ∗ uploadHalf e false arrived ⊢
      ⌜kept.progress = .handling (e.standIn at') ∧ kept.sent = 0 ∧
        (kept.stream, .ok (e.standIn at')) ∈ heard ∧ v.rest' = []⌝ ∗
      ownTurn v.job' .whole ∗ uploadHalf e false arrived := by
  iintro ⟨Hprogress, #Hhanded, #Hentry, Hhalf⟩
  ihave %which := ownProgress_handling config (uploadParts C γ bodies) (uploadsConn config C γ bodies c)
    c heard v kept isActive $$ Hprogress
  rcases which with ⟨request, is⟩ | ⟨request, soFar, rest, is⟩
  · rw [is]
    iunfold ownProgress at Hprogress
    icases Hprogress with ⟨%known, ⟨%share', #Hhanded'⟩, Hturn⟩
    icases isHanded_agree v.job' share' share request (e.standIn at') $$ Hhanded' Hhanded with %same
    obtain ⟨-, rfl⟩ := same
    iframe Hturn Hhalf
    ipureintro; exact ⟨rfl, known.2⟩
  · -- A handler sends no part of its response before it has read the whole body.
    rw [is]
    iunfold ownProgress at Hprogress
    icases Hprogress with ⟨-, ⟨%share', #Hhanded'⟩, #Hparts, -⟩
    icases isHanded_agree v.job' share' share request (e.standIn at') $$ Hhanded' Hhanded with %same
    obtain ⟨-, rfl⟩ := same
    iexfalso
    rw [show (uploadsConn config C γ bodies c).parts ⟨tcpConn GF c, kept.stream⟩ (e.standIn at') =
      maySendParts bodies (e.standIn at') from rfl]
    iunfold maySendParts at Hparts
    icases Hparts with (%isReal | ⟨%loc, %e', %same, #Hentry', #Hended⟩)
    · exact absurd (H2.standIn_isStandIn _ _ _) isReal
    · obtain ⟨-, -, tag⟩ := H2.standIn_inj same
      obtain rfl := locTag_inj tag
      icases isUploadBody_agree bodies at' e e' $$ Hentry Hentry' with %same
      subst same
      iapply uploadHalf_ended e arrived $$ Hhalf Hended

/-- `await` returns when there is something to take out of the body, or nothing more will come. It
  gives up
the lock while it waits. -/
theorem wp_h2Link_await (mu : internal.sync.LockNames) (l s conn p reader jobs ended : Loc)
    (maxBlock : Nat) (job at' : Loc) (stream : w64) (headOnly : Bool) (share : Qp) (e : UploadEntry)
    (patience : w64) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler ∗
        (uploadsConn config C γ bodies c).inv ∗
        isLink config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c R total mu l s conn p
          reader jobs ended maxBlock ∗
        isJob job stream headOnly ∗ isHanded job share (e.standIn at') ∗ isUploadBody bodies at' e ∗
        sync.ownMutex mu (structFieldRef h2Link go!"mu" l) ∗
        linkInv config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c R total l p
          reader jobs
          maxBlock }}
      (App (App (App (Val (l @!! go.GoType.PointerType h2Link.ty @!! go!"await")) (Val #job))
        (Val #at')) (Val #patience))
    {{ RET #(); sync.ownMutex mu (structFieldRef h2Link go!"mu" l) ∗
        linkInv config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c R total l p
          reader jobs
          maxBlock }} := by
  wp_start as ⟨#Hinv, #Hlink, #HisJob, #Hhanded, #Hentry, Hlocked, Hinside⟩
  ihave #Hfields :
    (isLink config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c R total mu l s conn p
      reader jobs ended maxBlock : IProp GF) $$ []
  · iexact Hlink
  iunfold isLink at Hfields
  iNamed Hfields
  have isHeld : (uploadsConn config C γ bodies c).held =
    ownBodies config.words C γ bodies (tcpConn GF c) := rfl
  iunfold linkInv at Hinside
  icases Hinside with ⟨%dead₀, Hdead, Hwaits, Hstate⟩
  iunfold ownWaits at Hwaits
  icases Hwaits with ⟨%deaf, %ticking, %waiting, %ticks, Hdeaf, Hwaiting, Hticking, Hticks, Hheld⟩
  wp_auto
  ihave HI : (
      "Hlocked" ∷ sync.ownMutex mu (structFieldRef h2Link go!"mu" l) ∗
      "Hinside" ∷ linkInv config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c R total
        l p
        reader jobs maxBlock : IProp GF)
      $$ [Hlocked Hdead Hstate Hdeaf Hwaiting Hticking Hticks Hheld]
  · iframe Hlocked
    unfold linkInv
    iexists dead₀
    iframe Hdead Hstate
    unfold ownWaits
    iexists deaf, ticking, waiting, ticks
    iframe
  generalize ticks = since
  clear dead₀ deaf ticking waiting ticks
  wp_for HI
  iunfold linkInv at Hinside
  icases Hinside with ⟨%dead, Hdead, Hwaits, Hstate⟩
  iunfold ownWaits at Hwaits
  icases Hwaits with ⟨%deaf, %ticking, %waiting, %ticks, Hdeaf, Hwaiting, Hticking, Hticks, Hheld⟩
  rw [isHeld]
  icases ownBodies_open config.words C γ bodies (tcpConn GF c) at' e $$ Hheld Hentry
    with ⟨Hbody, Hclose⟩
  iunfold ownBody at Hbody
  icases Hbody with ⟨%b, %whole, %arrived, %got, %content, Hbody⟩
  iNamed Hbody
  wp_auto
  wp_bind (If (Val _) _ (Val #false))
  iapply wp_wand (Φ := fun answer => iprop(∃ goesOn : Bool,
      ⌜answer = #goesOn ∧ (goesOn = true → b.state' = W64 0)⌝ ∗ body_ptr ↦ at' ∗ at' ↦ b))
    $$ [body Hbody]
  · by_cases isOpen : b.state' = W64 0
    · rw [decide_true_of isOpen]
      wp_auto
      iexists _
      iframe
      ipureintro; exact ⟨rfl, fun _ => isOpen⟩
    · rw [decide_false_of isOpen]
      wp_auto
      iexists false
      iframe
      ipureintro; exact ⟨rfl, nofun⟩
  iintro %answer ⟨%goesOn, %isAnswer, body, Hbody⟩
  obtain ⟨isAnswer, isOpen⟩ := isAnswer
  subst isAnswer
  -- What the lock protects, when the body is as it was.
  have back' (dead : Bool) :
      structFieldRef h2Link go!"dead" l ↦ dead ∗ structFieldRef h2Link go!"deaf" l ↦ deaf ∗
        structFieldRef h2Link go!"waiting" l ↦ waiting ∗
        structFieldRef h2Link go!"ticking" l ↦ ticking ∗
        structFieldRef h2Link go!"ticks" l ↦ ticks ∗ ownBodies config.words C γ bodies (tcpConn GF c) ∗
        ((ownJobs (uploadsConn config C γ bodies c).body R total jobs ∗
            if dead then True else ownAlive config (uploadParts C γ bodies)
              (uploadsConn config C γ bodies c) c p reader maxBlock) ∨
          (⌜dead = true⌝ ∗ jobs ↦$ (∅ : GMap Loc Bool) ∗ ownReading)) ⊢
      linkInv config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c R total l p reader
        jobs maxBlock := by
    iintro ⟨Hdead, Hdeaf, Hwaiting, Hticking, Hticks, Hheld, Hstate⟩
    unfold linkInv
    iexists dead
    iframe Hdead Hstate
    unfold ownWaits
    rw [isHeld]
    iexists deaf, ticking, waiting, ticks
    iframe
  have whole' : at' ↦ b ∗ b.content' ↦* content ∗ ownSliceCap w8 b.content' (DFrac.own 1) ∗
      uploadHalf e whole arrived ∗ ghostVar e.got (1 : Qp).half got ∗
      (⌜b.state' ≠ W64 2⌝ ∨ isWhole C γ (tcpConn GF c) e arrived) ∗
      (⌜b.state' ≠ W64 1⌝ ∨ uploadHalf e whole arrived) ⊢
      ownBody config.words C γ (tcpConn GF c) at' e := by
    iintro ⟨Hbody, Hcontent, Hcap, Hhalf, Hgot, #Hwhole, Htaken⟩
    unfold ownBody
    iexists b, whole, arrived, got, content
    iframe Hbody Hcontent Hcap Hhalf Hgot Hwhole Htaken
    ipureintro; exact Hright
  cases goesOn with
  | false =>
    rw [loop_false]
    wp_auto
    iapply HΦ
    iframe Hlocked
    iapply back' dead
    iframe Hdead Hdeaf Hwaiting Hticking Hticks Hstate
    iapply Hclose
    iapply whole'
    iframe Hbody Hcontent Hcap Hhalf Hgot Hwhole Htaken
  | true =>
  replace isOpen := isOpen rfl
  obtain rfl := Hright.arriving isOpen
  rw [loop_true]
  wp_auto
  cases dead with
  | true =>
    wp_auto
    wp_for_post
    iapply HΦ
    iframe Hlocked
    iapply back' true
    iframe Hdead Hdeaf Hwaiting Hticking Hticks Hstate
    iapply Hclose
    iapply whole'
    iframe Hbody Hcontent Hcap Hhalf Hgot Hwhole Htaken
  | false =>
  icases Hstate with (⟨Hjobs, Halive⟩ | ⟨%no, -⟩)
  rotate_left
  · cases no
  simp only [Bool.false_eq_true, ↓reduceIte]
  wp_auto
  iunfold ownAlive at Halive
  icases Halive with ⟨%receiving, %octets, Hkeeping, Hreader, %calm⟩
  iunfold ownKeeping at Hkeeping
  icases Hkeeping with ⟨%streams, %heard, %all, Hserial, Hstreams⟩
  iunfold ownSerial at Hserial
  icases Hserial with ⟨%seen, %serial, Hc, Hp, %agrees, %isReceiving, %isAll⟩
  iunfold ownConn at Hp
  icases Hp with ⟨%pv, Hp, %same, Hdecoder, Hdates⟩
  obtain rfl := same.streams
  wp_apply wp_h2Conn_answering config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c p job
    pv stream headOnly all heard $$ [$Hp $Hstreams $HisJob] as %st ⟨Hp, Hfound⟩
  icases Hfound with (⟨%isNull, Hstreams⟩ |
    ⟨%front, %kept, %back, %v, %found, Hst, Hprogress, Hothers⟩)
  · subst isNull
    wp_auto
    wp_for_post
    iapply HΦ
    iframe Hlocked
    iapply back' false
    iframe Hdead Hdeaf Hwaiting Hticking Hticks
    isplitl [Hclose Hbody Hcontent Hcap Hhalf Hgot Htaken]
    · iapply Hclose
      iapply whole'
      iframe Hbody Hcontent Hcap Hhalf Hgot Hwhole Htaken
    ileft
    iframe Hjobs
    simp only [Bool.false_eq_true, ↓reduceIte]
    iapply ownAlive_intro config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c calm
      receiving
    unfold ownKeeping
    iframe Hreader
    iexists pv.streams', heard, all
    iframe Hstreams
    iapply ownSerial_intro config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c same
      agrees isReceiving isAll
    iframe
  obtain ⟨notNull, rfl, isStream, keeps, isActive, mine⟩ := found
  rw [decide_false_of notNull]
  wp_auto
  -- Whether the handler has waited long enough.
  wp_bind (If (Val #deaf) _ _)
  iapply wp_wand (Φ := fun answer => iprop(∃ enough : Bool, ⌜answer = #enough⌝ ∗
      since_ptr ↦ since ∗ l_ptr ↦ l ∗ patience_ptr ↦ patience ∗
      structFieldRef h2Link go!"ticks" l ↦ ticks))
    $$ [since l patience Hticks]
  · cases deaf
    · wp_auto
      iexists _
      iframe
      ipureintro; rfl
    · wp_auto
      iexists _
      iframe
      ipureintro; rfl
  iintro %answer ⟨%enough, %isAnswer, since, l, patience, Hticks⟩
  subst isAnswer
  cases enough with
  | false =>
    wp_auto
    wp_apply wp_h2Link_wait config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c R total
      mu l s conn p reader jobs ended maxBlock
      $$ [$Hlink $Hlocked Hdead Hjobs Hc Hp Hdecoder Hdates Hst Hprogress Hothers Hreader Hdeaf
        Hwaiting Hticking Hticks Hclose Hbody Hcontent Hcap Hhalf Hgot Htaken] as ⟨Hlocked, Hinside⟩
    · iapply back' false
      iframe Hdead Hdeaf Hwaiting Hticking Hticks
      isplitl [Hclose Hbody Hcontent Hcap Hhalf Hgot Htaken]
      · iapply Hclose
        iapply whole'
        iframe Hbody Hcontent Hcap Hhalf Hgot Hwhole Htaken
      ileft
      iframe Hjobs
      simp only [Bool.false_eq_true, ↓reduceIte]
      iapply ownAlive_intro config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c calm
        receiving
      iframe Hreader
      iapply ownKeeping_put config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c
        receiving p st octets pv.streams' heard front back kept
      iframe Hothers
      isplitl [Hc Hp Hdecoder Hdates]
      · iapply ownSerial_intro config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c same
          agrees isReceiving isAll
        iframe
      iapply ownKept_intro config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c keeps
      iframe
    wp_for_post
    iframe
    unfold named
    iframe
  | true =>
    wp_auto
    obtain rfl := mine
    icases arriving_open config C γ bodies c isActive $$ [$Hprogress $Hhanded $Hentry $Hhalf]
      with ⟨%known, -, Hhalf⟩
    obtain ⟨isHandling, unsent, mem, noRest⟩ := known
    icases arriving_takeBack config C γ bodies c agrees isAll isHandling mem $$ [$Hc $Hentry $Hhalf]
      with ⟨%taken, Hc, Hhalf, Hhalf'⟩
    obtain ⟨sameStream, begins, agrees'⟩ := taken
    have distinct := others_of_nodup (by have := agrees.nodup; rwa [isAll] at this)
    have others : _ ⊢ ownOthers config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c
        (H2.without heard kept.stream) pv.streams' st front back :=
      ownOthers_forget config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c kept.stream
        pv.streams' st front back distinct
    ihave Hothers := others $$ Hothers
    wp_apply wp_h2Link_takeBack config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c R
      total mu l s conn p reader jobs ended st at' maxBlock v b $$ [$Hlink $Hst $Hbody] as ⟨Hst, Hbody⟩
    ihave Hserial := ownSerial_intro config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c
      (p := p) (octets := octets) (heard := H2.without heard kept.stream) (same.keep config c _) agrees'
      isReceiving rfl $$ [Hc Hp Hdecoder Hdates]
    · iframe
    wp_apply wp_h2Link_giveUp config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c R
      total mu l s conn p reader jobs ended st maxBlock { v with progress' := W64 0, job' := null }
      { kept with progress := .receiving e.fields arrived }
      { keeps with
        consumedSmall := fun is => absurd (show W64 0 = W64 4 from is) (by decide)
        early := nofun }
      pv.streams' receiving octets (H2.without heard kept.stream) front back calm
      $$ [$Hinv $Hlink $Hdead $Hserial $Hst $Hothers $Hreader] as ⟨%dead, Hdead, Halive⟩
    wp_for_post
    iapply HΦ
    iframe Hlocked
    iapply back' dead
    iframe Hdead Hdeaf Hwaiting Hticking Hticks
    isplitr [Hjobs Halive]
    · iapply Hclose
      iapply ownBody_taken config.words C γ (tcpConn GF c) Hright b.total'
      iframe
    ileft
    iframe

/-- What `takeBody` returns, when the handler has taken `got` before: a next part of the body, or
  that the
body is over, or that the rest will not come. -/
def bodyTaken (e : UploadEntry) (got : Bytes) (state : w64) (part : GoString) : IProp GF :=
  iprop((⌜state = W64 0 ∧ part ≠ [] ∧ (got ++ part).length < 2 ^ 64⌝ ∗
      ghostVar e.got (1 : Qp).half (got ++ part) ∗ monoListLbOwn e.arrived (got ++ part)) ∨
    (⌜state = W64 2 ∧ part = []⌝ ∗ ghostVar e.got (1 : Qp).half got ∗
      isWhole C γ (tcpConn GF c) e got) ∨
    (⌜state = W64 1 ∧ part = []⌝ ∗ ghostVar e.got (1 : Qp).half got))

/-- `takeBody` takes out of the body what has arrived, and lets the client send as much again. -/
theorem wp_h2Link_takeBody (mu : internal.sync.LockNames) (l s conn p reader jobs ended : Loc)
    (maxBlock : Nat) (job at' : Loc) (stream : w64) (headOnly : Bool) (share : Qp) (e : UploadEntry)
    (seconds : w64) (got : Bytes) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler ∗
        (uploadsConn config C γ bodies c).inv ∗
        isLink config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c R total mu l s conn p
          reader jobs ended maxBlock ∗
        isJob job stream headOnly ∗ structFieldRef h2Job go!"body" job ↦□ at' ∗
        isHanded job share (e.standIn at') ∗ isUploadBody bodies at' e ∗
        ghostVar e.got (1 : Qp).half got }}
      (App (App (Val (l @!! go.GoType.PointerType h2Link.ty @!! go!"takeBody")) (Val #job))
        (Val #seconds))
    {{ (state : w64) (part : GoString), RET (PairV #state #part); bodyTaken C γ c e got state part }}
      := by
  wp_start as ⟨#Hinv, #Hlink, #HisJob, #Hat, #Hhanded, #Hentry, Hmine⟩
  ihave #Hfields :
    (isLink config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c R total mu l s conn p
      reader jobs ended maxBlock : IProp GF) $$ []
  · iexact Hlink
  iunfold isLink at Hfields
  iNamed Hfields
  have isHeld : (uploadsConn config C γ bodies c).held =
    ownBodies config.words C γ bodies (tcpConn GF c) := rfl
  icases Hrecord with ⟨%log, #log, #Hlog⟩
  wp_auto
  wp_apply sync.Mutex.wp_Lock $$ [$Hmu] as ⟨Hlocked, Hinside⟩
  wp_apply wp_h2Link_await config C γ bodies c R total mu l s conn p reader jobs ended maxBlock job at'
    stream headOnly share e _ $$ [$Hinv $Hlink $HisJob $Hhanded $Hentry $Hlocked $Hinside]
    as ⟨Hlocked, Hinside⟩
  iunfold linkInv at Hinside
  icases Hinside with ⟨%dead, Hdead, Hwaits, Hstate⟩
  iunfold ownWaits at Hwaits
  icases Hwaits with ⟨%deaf, %ticking, %waiting, %ticks, Hdeaf, Hwaiting, Hticking, Hticks, Hheld⟩
  rw [isHeld]
  icases ownBodies_open config.words C γ bodies (tcpConn GF c) at' e $$ Hheld Hentry
    with ⟨Hbody, Hclose⟩
  iunfold ownBody at Hbody
  icases Hbody with ⟨%b, %whole, %arrived, %got', %content, Hbody⟩
  iNamed Hbody
  icases ghostVar_agree $$ Hmine Hgot with %same
  subst same
  ihave %isLen := ownSlice_len $$ Hcontent
  have isLen' : content.length = sint.nat b.content'.len := isLen.1
  have small : arrived.length < 2 ^ 64 := Nat.lt_of_le_of_lt Hright.fits (by
    show uint.nat _ < _; word)
  -- The lock protects again what it did, if the connection is right.
  have back' (dead : Bool) (b' : h2Body) (got' content' : Bytes)
      (right : BodyIs config.words e b' whole arrived got' content') :
      structFieldRef h2Link go!"dead" l ↦ dead ∗ structFieldRef h2Link go!"deaf" l ↦ deaf ∗
        structFieldRef h2Link go!"waiting" l ↦ waiting ∗
        structFieldRef h2Link go!"ticking" l ↦ ticking ∗
        structFieldRef h2Link go!"ticks" l ↦ ticks ∗
        (ownBody config.words C γ (tcpConn GF c) at' e -∗
          ownBodies config.words C γ bodies (tcpConn GF c)) ∗
        at' ↦ b' ∗ b'.content' ↦* content' ∗ ownSliceCap w8 b'.content' (DFrac.own 1) ∗
        uploadHalf e whole arrived ∗ ghostVar e.got (1 : Qp).half got' ∗
        (⌜b'.state' ≠ W64 2⌝ ∨ isWhole C γ (tcpConn GF c) e arrived) ∗
        (⌜b'.state' ≠ W64 1⌝ ∨ uploadHalf e whole arrived) ∗
        ((ownJobs (uploadsConn config C γ bodies c).body R total jobs ∗
            if dead then True else ownAlive config (uploadParts C γ bodies)
              (uploadsConn config C γ bodies c) c p reader maxBlock) ∨
          (⌜dead = true⌝ ∗ jobs ↦$ (∅ : GMap Loc Bool) ∗ ownReading)) ⊢
      linkInv config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c R total l p reader
        jobs maxBlock := by
    iintro ⟨Hdead, Hdeaf, Hwaiting, Hticking, Hticks, Hclose, Hbody, Hcontent, Hcap, Hhalf, Hgot,
      #Hwhole,
      Htaken, Hstate⟩
    unfold linkInv
    iexists dead
    iframe Hdead Hstate
    unfold ownWaits
    rw [isHeld]
    iexists deaf, ticking, waiting, ticks
    iframe Hdeaf Hwaiting Hticking Hticks
    iapply Hclose
    unfold ownBody
    iexists b', whole, arrived, got', content'
    iframe Hbody Hcontent Hcap Hhalf Hgot Hwhole Htaken
    ipureintro; exact right
  wp_auto
  wp_join iprop(∃ (state : w64) (part : GoString), "state" ∷ state_ptr ↦ state ∗
      "content" ∷ content_ptr ↦ part ∗ "l" ∷ l_ptr ↦ l ∗
      "Hinside" ∷ linkInv config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c R total l
        p reader jobs maxBlock ∗
      "Hpart" ∷ bodyTaken C γ c e got state part)
    at (if: _ then _ else _) with [-HΦ Hlocked «$res0» «$res1»] as Hnext
  · by_cases none : content = []
    · -- There is nothing to take.
      subst none
      rw [decide_true_of (by have := isLen'; simp only [List.length_nil] at this; word)]
      wp_auto
      have same (isCut : b.state' ≠ W64 1) : arrived = got := by
        rw [Hright.taken isCut, List.append_nil]
      by_cases isOpen : b.state' = W64 0
      · rw [decide_true_of isOpen]
        unfold cutOff
        wp_auto
        isplitr
        · ipureintro; rfl
        iexists W64 1, []
        iframe state content l
        isplitr [Hmine]
        · iapply back' dead b got [] Hright
          iframe Hdead Hdeaf Hwaiting Hticking Hticks Hclose Hbody Hcontent Hcap Hhalf Hgot Hwhole
            Htaken Hstate
        unfold bodyTaken
        iright; iright
        iframe Hmine
        ipureintro; exact ⟨rfl, rfl⟩
      rw [decide_false_of isOpen]
      wp_auto
      isplitr
      · ipureintro; rfl
      iexists b.state', []
      iframe state content l
      isplitr [Hmine]
      · iapply back' dead b got [] Hright
        iframe Hdead Hdeaf Hwaiting Hticking Hticks Hclose Hbody Hcontent Hcap Hhalf Hgot Hwhole
          Htaken Hstate
      unfold bodyTaken
      iright
      rcases Hright.state with isNow | isCut | isOver
      · exact absurd isNow isOpen
      · iright
        iframe Hmine
        ipureintro; exact ⟨isCut, rfl⟩
      · ileft
        iframe Hmine
        isplitr
        · ipureintro; exact ⟨isOver, rfl⟩
        icases Hwhole with (%other | #Hwhole)
        · exact absurd isOver other
        rw [same (by rw [isOver]; decide)]
        iexact Hwhole
    · have notCut : b.state' ≠ W64 1 := fun isCut => none (Hright.cut isCut)
      have isArrived := Hright.taken notCut
      have some : content.length ≠ 0 := fun is => none (List.eq_nil_of_length_eq_zero is)
      rw [decide_false_of (by word)]
      unfold needMore
      wp_auto
      wp_apply wp_bytes_to_string $$ Hcontent as Hcontent
      imod ghostVar_update_halves (got ++ content) e.got got got $$ Hmine Hgot with ⟨Hmine, Hgot⟩
      have known : uploadHalf (GF := GF) e whole arrived ⊢ monoListLbOwn e.arrived (got ++ content)
        := by
        unfold uploadHalf
        rw [← isArrived]
        iintro ⟨-, Harrived⟩
        iapply monoListLbOwn_get e.arrived _ arrived $$ Harrived
      ihave #Hknown := known $$ Hhalf
      -- The body after the handler has taken what was there.
      have after : BodyIs config.words e { b with content' := slice.nil } whole arrived
        (got ++ content) [] :=
        { Hright with
          taken := fun _ => by rw [List.append_nil]; exact isArrived
          cut := fun _ => rfl
          prefix' := by rw [isArrived]; exact List.prefix_refl _ }
      have part : ghostVar (GF := GF) e.got (1 : Qp).half (got ++ content) ∗
            monoListLbOwn e.arrived (got ++ content) ⊢
          bodyTaken C γ c e got (W64 0) content := by
        iintro ⟨Hmine, #Hknown⟩
        unfold bodyTaken
        ileft
        iframe Hmine Hknown
        ipureintro; exact ⟨rfl, none, by rw [← isArrived]; exact small⟩
      ihave Hempty := ownSlice_nil (GF := GF) (V := w8) (DFrac.own 1)
      ihave HemptyCap : ownSliceCap (GF := GF) w8 slice.nil (DFrac.own 1) $$ []
      · iapply ownSliceCap_nil
      by_cases isOpen : b.state' = W64 0
      rotate_left
      · rw [decide_false_of isOpen]
        wp_auto
        isplitr
        · ipureintro; rfl
        iexists W64 0, content
        iframe state content l
        isplitr [Hmine]
        · iapply back' dead _ _ _ after
          iframe Hdead Hdeaf Hwaiting Hticking Hticks Hclose Hbody Hempty HemptyCap Hhalf Hgot Hwhole
            Htaken Hstate
        iapply part
        iframe Hmine Hknown
      rw [decide_true_of isOpen]
      wp_auto
      cases dead with
      | true =>
        wp_auto
        isplitr
        · ipureintro; rfl
        iexists W64 0, content
        iframe state content l
        isplitr [Hmine]
        · iapply back' true _ _ _ after
          iframe Hdead Hdeaf Hwaiting Hticking Hticks Hclose Hbody Hempty HemptyCap Hhalf Hgot Hwhole
            Htaken Hstate
        iapply part
        iframe Hmine Hknown
      | false =>
      icases Hstate with (⟨Hjobs, Halive⟩ | ⟨%no, -⟩)
      rotate_left
      · cases no
      simp only [Bool.false_eq_true, ↓reduceIte]
      wp_auto
      iunfold ownAlive at Halive
      icases Halive with ⟨%receiving, %octets, Hkeeping, Hreader, %calm⟩
      iunfold ownKeeping at Hkeeping
      icases Hkeeping with ⟨%streams, %heard, %all, Hserial, Hstreams⟩
      iunfold ownSerial at Hserial
      icases Hserial with ⟨%seen, %serial, Hc, Hp, %agrees, %isReceiving, %isAll⟩
      iunfold ownConn at Hp
      icases Hp with ⟨%pv, Hp, %same', Hdecoder, Hdates⟩
      obtain rfl := same'.streams
      wp_apply wp_h2Conn_answering config (uploadParts C γ bodies) (uploadsConn config C γ bodies c)
        c p job
        pv stream headOnly all heard $$ [$Hp $Hstreams $HisJob] as %st ⟨Hp, Hfound⟩
      ihave Hserial := ownSerial_intro config (uploadParts C γ bodies)
        (uploadsConn config C γ bodies c) c
        (p := p) (octets := octets) (heard := heard) same' agrees isReceiving isAll
        $$ [Hc Hp Hdecoder Hdates]
      · iframe
      icases Hfound with (⟨%isNull, Hstreams⟩ |
        ⟨%front, %kept, %back, %v, %found, Hst, Hprogress, Hothers⟩)
      · subst isNull
        wp_auto
        isplitr
        · ipureintro; rfl
        iexists W64 0, content
        iframe state content l
        isplitr [Hmine]
        · iapply back' false _ _ _ after
          iframe Hdead Hdeaf Hwaiting Hticking Hticks Hclose Hbody Hempty HemptyCap Hhalf Hgot Hwhole
            Htaken
          ileft
          iframe Hjobs
          simp only [Bool.false_eq_true, ↓reduceIte]
          iapply ownAlive_intro config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c
            calm receiving
          unfold ownKeeping
          iframe Hreader
          iexists pv.streams', heard, all
          iframe
        iapply part
        iframe Hmine Hknown
      obtain ⟨notNull, rfl, isStream, keeps, isActive, mine⟩ := found
      rw [decide_false_of notNull]
      wp_auto
      ihave %isHandling := ownProgress_hasHandler config (uploadParts C γ bodies)
        (uploadsConn config C γ bodies c) c heard v kept kept.progress $$ Hprogress
      wp_apply wp_h2Link_giveBack config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c
        R total mu l s
        conn p reader jobs ended st at' maxBlock { b with content' := slice.nil } [] kept
        (isHandling.1 isActive) pv.streams' receiving octets heard front back
        $$ [$Hinv $Hlink $Hserial Hst Hprogress $Hothers $Hbody $Hempty] as %ok ⟨Hbody, Hempty, Hafter⟩
      · iapply ownKept_intro config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c keeps
        iframe
      cases ok with
      | true =>
        simp only [↓reduceIte]
        icases Hafter with ⟨%kept', Hserial, Hst, Hothers⟩
        wp_auto
        isplitr
        · ipureintro; rfl
        iexists W64 0, content
        iframe state content l
        isplitr [Hmine]
        · iapply back' false _ _ _ after
          iframe Hdead Hdeaf Hwaiting Hticking Hticks Hclose Hbody Hempty HemptyCap Hhalf Hgot Hwhole
            Htaken
          ileft
          iframe Hjobs
          simp only [Bool.false_eq_true, ↓reduceIte]
          iapply ownAlive_intro config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c
            calm receiving
          iframe Hreader
          iapply ownKeeping_put config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c
            receiving p st octets pv.streams' heard front back kept'
          iframe
        iapply part
        iframe Hmine Hknown
      | false =>
        wp_auto
        wp_apply wp_h2Link_fail config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c R
          total mu l s
          conn p reader jobs ended maxBlock false $$ [$Hlink $Hdead] as Hdead
        isplitr
        · ipureintro; rfl
        iexists W64 0, content
        iframe state content l
        isplitr [Hmine]
        · iapply back' true _ _ _ after
          iframe Hdead Hdeaf Hwaiting Hticking Hticks Hclose Hbody Hempty HemptyCap Hhalf Hgot Hwhole
            Htaken
          ileft
          iframe Hjobs
          simp only [↓reduceIte]
          itrivial
        iapply part
        iframe Hmine Hknown
  iNamed Hnext
  wp_auto
  wp_apply wp_h2Log_take $$ Hlog as %over Hover
  wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlocked $Hinside]
  wp_apply wp_h2Log_tell $$ [$Hlog $Hover]
  iapply HΦ $$ Hpart

end github_com.iasakura.wandler

end proof

end Perennial
