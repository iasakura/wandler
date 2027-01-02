/-
A handler gets a request over HTTP/2 whose body is still arriving (`begin` in `h2upload.go`).

* `isHandleArriving`: what the goroutine of that handler needs.
* `ownBodies_new`: the connection keeps one more body.
* `wp_h2Link_begin`: `begin`.
-/
module

public import Wandler.Proof.H2Upload.Head
public import Wandler.Proof.H2Upload.Receive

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

/-- `handle`, called on the link `l` for a request whose body is arriving. The handler for it is an
`arrivingUpload` at `a`, with the `UploadHandler` `h`. It gets the request without its body, which will
be at `at'`. It has not taken anything out of the body, and it has the right to answer before the body
has arrived (`e.right`). -/
def isHandleArriving (h : GoInterfaceOk) (l : Loc) : IProp GF :=
  iprop(□ ∀ (job rp at' a : Loc) (stream seconds : w64) (e : UploadEntry) (share : Qp),
    {{ isJob job stream (decide (e.request.method = ascii "HEAD")) ∗
        structFieldRef h2Job go!"body" job ↦□ at' ∗ ⌜at' ≠ null ∧ job ≠ null⌝ ∗
        isHanded job share (e.standIn at') ∗ isUploadBody bodies at' e ∗
        ⌜e.stream = uint.nat stream ∧ e.request.body = []⌝ ∗
        ownTurn job .whole ∗ ownRequest rp e.request ∗
        ghostVar e.got (1 : Qp).half ([] : Bytes) ∗ ghostVar e.right 1 () ∗ R share ∗
        a ↦ ({ h' := interface.ok h, link' := l, job' := job, seconds' := seconds } : arrivingUpload) }}
      (App (App (App (Val (l @!! go.GoType.PointerType h2Link.ty @!! go!"handle")) (Val #job))
        (Val #(interface.mkOk (go.GoType.PointerType arrivingUpload.ty) #a))) (Val #rp))
    {{ RET #(); (True : IProp GF) }})

instance isHandleArriving_persistent (h : GoInterfaceOk) (l : Loc) :
    Persistent (isHandleArriving bodies R h l) := by
  unfold isHandleArriving; infer_instance

omit names in
/-- The connection keeps the new body at `at'`, of which `arrived` has arrived. -/
theorem ownBodies_new (limits : Limits) (conn : Conn) (at' : Loc) (b : h2Body) (stream : Nat)
    (request : Wandler.Request) (fields : List Wandler.Field) (arrived : Bytes)
    (opens : H2.Opens limits fields request b.sized' (uint.nat b.length'))
    (isTotal : uint.nat b.total' = arrived.length) (fits : arrived.length ≤ limits.body)
    (isOpen : b.state' = W64 0) :
    ⊢ ownBodies limits C γ bodies conn -∗ at' ↦ b -∗
      ownContent b.parts' b.held' arrived ==∗ ∃ e : UploadEntry,
        ⌜e.stream = stream ∧ e.request = request ∧ e.fields = fields⌝ ∗
        ownBodies limits C γ bodies conn ∗ isUploadBody bodies at' e ∗ uploadHalf e false arrived ∗
        ghostVar e.got (1 : Qp).half ([] : Bytes) ∗ ghostVar e.right 1 () := by
  iintro H Hbody Hcontent
  iunfold ownBodies at H
  icases H with ⟨%kept, Hauth, Hkept⟩
  ihave %new : ⌜kept !! at' = none⌝ $$ [Hbody Hkept]
  · cases found : kept !! at' with
    | none => ipureintro; rfl
    | some e =>
      icases BigSepM.bigSepM_lookup found $$ Hkept with Hother
      iexfalso
      iapply ownBody_apart limits C γ conn at' e b $$ Hbody Hother
  imod uploadBody_alloc bodies kept at' new stream request fields arrived $$ Hauth
    with ⟨%e, %is, Hauth, #Hentry, Hhalf, Hhalf', Hgot, Hright⟩
  have halves := (ghostVar_fractional (GF := GF) e.got ([] : Bytes)).fractional (1 : Qp).half
    (1 : Qp).half
  rw [Qp.half_add_half] at halves
  icases halves.1 $$ Hgot with ⟨Hgot, Hgot'⟩
  imodintro
  iexists e
  iframe Hentry Hhalf' Hgot' Hright
  isplitr
  · ipureintro; exact is
  unfold ownBodies
  iexists <[at' := e]> kept
  iframe Hauth
  iapply (BigSepM.bigSepM_insert new).2
  iframe Hkept
  iapply ownBody_arriving limits C γ conn (arrived := arrived) (got := []) (content := arrived)
    { opens := by rw [is.2.1, is.2.2]; exact opens
      total := fun _ => isTotal
      fits
      state := .inl isOpen
      arriving := fun _ => rfl
      complete := fun is => absurd (isOpen.symm.trans is) (by decide)
      taken := fun _ => rfl
      cut := fun is => absurd (isOpen.symm.trans is) (by decide)
      prefix' := List.nil_prefix } isOpen
  iframe

/-- `begin` has the handler called for the request on a stream whose header section has arrived, and
whose content has not. If the server does not serve such a request, it ends the stream. -/
theorem wp_h2Link_begin [Fractional R] (h : GoInterfaceOk) (mu : internal.sync.LockNames)
    (l s conn p reader jobs ended st : Loc) (longest : Nat) (v : h2Stream) (kept : H2.Kept)
    (keeps : KeepsStream v kept) (fields : List Wandler.Field) (content : Bytes)
    (isReceiving : kept.progress = .receiving fields content) (streams : GoSlice) (octets : Bytes)
    (heard : List (Nat × Except Refusal Wandler.Request)) (front back : List H2.Kept) :
    {{ (uploadsConn config C γ bodies c).inv ∗
        isLink config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c R total mu l s conn p
          reader jobs ended longest ∗
        isHandleArriving bodies R h l ∗
        structFieldRef h2Link go!"uploads" l ↦□ interface.ok h ∗
        ownSerial config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c p streams none
          octets heard (front ++ kept :: back) ∗
        st ↦ v ∗
        ownProgress config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c heard v kept
          kept.progress ∗
        ownOthers config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c heard streams st
          front back ∗
        ownJobs (isBodyOf bodies) R total jobs ∗ ownBodies config.words C γ bodies (tcpConn GF c) }}
      (App (Val (l @!! go.GoType.PointerType h2Link.ty @!! go!"begin")) (Val #st))
    {{ (ok : Bool), RET #ok; ownJobs (isBodyOf bodies) R total jobs ∗
        ownBodies config.words C γ bodies (tcpConn GF c) ∗
        if ok then ownServed config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c p
          octets
        else True }} := by
  wp_start as ⟨#Hinv, #Hlink, #Hhandle, #Huploads, Hserial, Hst, Hreceiving, Hothers, Hjobs, Hbodies⟩
  ihave #Hfields :
    (isLink config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c R total mu
      l s conn p reader jobs ended longest : IProp GF) $$ []
  · iexact Hlink
  iunfold isLink at Hfields
  iNamed Hfields
  iunfold isHandleArriving at Hhandle
  rw [isReceiving]
  iunfold ownProgress at Hreceiving
  icases Hreceiving with ⟨%facts, Hfields, Hcontent, Hcap⟩
  obtain ⟨isProgress, notEnded, few, unsent, small, fits⟩ := facts
  iunfold ownSerial at Hserial
  icases Hserial with ⟨%seen, %serial, Hc, Hp, %agrees, %isNext, %isAll⟩
  iunfold ownConn at Hp
  icases Hp with ⟨%pv, Hp, %same, Hdecoder, Hdates⟩
  have isStream : uint.nat v.id' = kept.stream := by
    rw [keeps.id]; have := keeps.stream; word
  have distinct := others_of_nodup (by have := agrees.nodup; rwa [isAll] at this)
  ihave #Hlog := ownNotes_log $$ Hdates
  ihave #Hfields' : (isH2Log pv.log' : IProp GF) $$ []
  · iexact Hlog
  iunfold isH2Log at Hfields'
  icases Hfields' with ⟨%log, %lock, -, -, #Hfunction, -⟩
  -- What is left when the server has ended the stream.
  have ended_put (ok : Bool) :
      ⊢ ownOthers config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c heard streams st
          front back -∗
        (if ok then
          ownSerial config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c p streams none
            octets heard (front ++ { kept with progress := .discarding } :: back) ∗
          ownKept config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c heard st
            { kept with progress := .discarding }
        else True) -∗
        if ok then
          ownServed config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c p octets
        else True := by
    iintro Hothers Hafter
    cases ok with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    | true =>
      simp only [↓reduceIte]
      icases Hafter with ⟨Hserial, Hst⟩
      iapply ownServed_put config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c p st
        octets streams heard front back _
      iframe
  wp_auto
  wp_apply wp_h2Head config.words v.fields' fields pv.maxBody' (DFrac.own 1) small
    (by rw [same.maxBody]; rfl) $$ Hfields as %verdict %rp %sized %length
      (⟨%isVerdict, Hr⟩ | %notServed)
  · subst isVerdict
    icases Hr with ⟨%request, Hr, %right⟩
    iunfold ownRequest at Hr
    icases Hr with ⟨%reqFields, %remote, Hr, HreqFields⟩
    wp_auto
    wp_apply wp_startEntry as %entry -
    irename «$r0» => Hbody
    generalize «$r0_ptr» = at' at *
    irename body => Hlocal
    ihave %isLength := ownSlice_len $$ Hcontent
    wp_apply wp_bytes_to_string $$ Hcontent as -
    wp_apply wp_h2Body_add at' _ [] content (by rw [List.length_nil]; word) $$ [$Hbody]
      as %parts' %held' ⟨Hbody, Hcontent⟩
    · iapply ownContent_nil _ (show uint.nat (0 : w64) = 0 by decide)
    rw [List.nil_append]
    irename «$r0» => Hjob
    generalize «$r0_ptr» = job at *
    obtain ⟨opens, noBody⟩ := right
    icases typedPointsto_not_null_dup _ _ _ $$ Hbody with ⟨Hbody, %notNull⟩
    imod ownBodies_new C γ bodies config.words (tcpConn GF c) at' _ kept.stream request fields content
      opens (by word) fits rfl $$ Hbodies Hbody Hcontent
      with ⟨%e, %is, Hbodies, #Hentry, Hhalf, Hgot, Hright⟩
    obtain ⟨sameStream, rfl, rfl⟩ := is
    icases typedPointsto_not_null_dup _ _ _ $$ Hjob with ⟨Hjob, %isJob⟩
    iStructNamed Hjob
    ipersist body
    rw [show go!"HEAD" = ascii "HEAD" by decide]
    imod ownJobs_hand (isBodyOf bodies) R total jobs job v.id'
      (decide (e.request.method = ascii "HEAD")) (e.standIn at')
      $$ Hjobs stream headOnly [entry] [body]
      with ⟨%share, %running, #HisJob, #Hhanded, Hturn, Hturn', Hlent, Hrunning, Hclose⟩
    · iexists _; iexact entry
    · iexists at'
      iframe body
      unfold isBodyOf
      iright
      iexists e
      iframe Hentry
      ipureintro; exact ⟨notNull, rfl⟩
    unfold handling
    wp_auto
    wp_apply wp_mapInsert $$ Hrunning with Hrunning
    ihave Hjobs := Hclose $$ Hrunning
    wp_alloc a as Harriving
    wp_auto
    wp_apply wp_fork $$ [Hr HreqFields Hgot Hright Hlent Hturn Harriving]
    · wp_apply Hhandle $$ [Hr HreqFields $Hgot $Hright $Hlent $Hturn $Harriving]
      · iframe #
        isplitr
        · ipureintro; exact ⟨notNull, isJob⟩
        isplitr
        · ipureintro; exact ⟨sameStream.trans isStream.symm, noBody⟩
        unfold ownRequest
        iexists reqFields, _
        iframe
      itrivial
    iapply HΦ $$ %true
    simp only [↓reduceIte]
    iframe Hjobs Hbodies
    ihave Hserial := ownSerial_intro config (uploadParts C γ bodies) (uploadsConn config C γ bodies c)
      c (p := p) (octets := octets) (heard := heard) same agrees isNext isAll $$ [Hc Hp Hdecoder Hdates]
    · iframe
    ihave Hserial := arriving_hand config C γ bodies c (at' := at') (e := e) (arrived := content)
      (kept := kept) isReceiving sameStream (opens.begins content) $$ [$Hserial $Hentry $Hhalf]
    ihave Hothers := ownOthers_forget config (uploadParts C γ bodies) (uploadsConn config C γ bodies c)
      c kept.stream streams st front back distinct $$ Hothers
    rw [show (heard.filter fun message => message.1 ≠ kept.stream) = H2.without heard kept.stream from
      rfl]
    iapply ownServed_put config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c p st
      octets streams _ front back _
    iframe Hserial
    isplitl [Hst Hturn']
    · iapply ownKept_intro config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c
        (v := ⟨v.id', W64 4, v.ended', v.credit', v.sent', v.consumed', slice.nil, slice.nil, [], job,
          v.large', v.malformed'⟩) (kept := { kept with progress := .handling (e.standIn at') })
        { keeps with consumedSmall := fun _ => few, early := nofun }
      iframe Hst
      unfold ownProgress
      dsimp only
      iframe Hturn'
      isplitr
      · ipureintro; exact ⟨rfl, unsent, by simp, rfl⟩
      · iexists share; iexact Hhanded
    · iapply ownOthers_mono config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c
        (fun _ mem => List.mem_cons_of_mem _ mem)
      iexact Hothers
  · rw [decide_false_of notServed]
    wp_auto
    wp_apply wp_refusedEntry as %entry -
    wp_apply wp_h2Log_begin $$ Hlog
    ihave Hserial : (ownSerial config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c p
        streams none octets heard (front ++ kept :: back) : IProp GF) $$ [Hc Hp Hdecoder Hdates]
    · iapply ownSerial_intro config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c same
        agrees isNext isAll
      iframe
    generalize (decide (verdict = W64 413)) = long
    cases long with
    | true =>
      wp_auto
      wp_apply wp_h2Conn_reset config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c p
        st v kept keeps (W64 8) (by decide) (fun refused => absurd refused (by decide))
        (fun none => absurd none (by decide)) streams none octets heard front back
        $$ [$Hinv $Hserial $Hst] as %ok Hafter
      iapply HΦ
      iframe Hjobs Hbodies
      iapply ended_put $$ Hothers Hafter
    | false =>
      wp_auto
      wp_apply wp_h2Conn_reset config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c p
        st v kept keeps (W64 1) (by decide) (fun refused => absurd refused (by decide))
        (fun none => absurd none (by decide)) streams none octets heard front back
        $$ [$Hinv $Hserial $Hst] as %ok Hafter
      iapply HΦ
      iframe Hjobs Hbodies
      iapply ended_put $$ Hothers Hafter

end github_com.iasakura.wandler

end proof

end Perennial
