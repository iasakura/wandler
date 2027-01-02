/-
The goroutines of the handlers that read bodies over HTTP/2 (`arrivingUpload` and `wholeUploads` in
`h2upload.go`).

* `isHandleArriving_uploads`: `handle` for a request whose body is arriving.
* `isHandle_uploads`: `handle` for a request that had arrived.
-/
module

public import Wandler.Proof.H2Upload.Begin
public import Wandler.Proof.H2Upload.Read

@[expose] public section

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.perennial.goose.model.strings (wp_string_len)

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

section handler
variable (config : Config) (C : UploadAllContract GF) (γ : UploadNames) (bodies : GName) (c : w64)
variable (R : Qp → IProp GF) (total : Qp)

/-- What `ServeUpload` gives back for the request `r`, as in `isUploadHandler`. -/
def uploadGiven (i : ReqId) (r : Wandler.Request) (reading : Bytes → IProp GF)
    (taken : Bytes → Option Response → IProp GF) (lost : IProp GF) (w : Loc) : IProp GF :=
  iprop((∃ (got : Bytes) (response : Response) (flushed : Bool),
      ownStreamWriter (taken got) flushed w response ∗ ⌜response.Valid⌝ ∗
        C.toUpload.mayGive i { r with body := got } response true) ∨
    (∃ (got : Bytes) (response : Response),
      reading got ∗ ownWriter w response ∗ ⌜response.Valid⌝ ∗
        C.toUpload.mayGiveEarly i { r with body := got } response) ∨
    lost)

/-- What the handler of a body that was arriving gives back is what answers the stand-in of its
request. -/
theorem arriving_returned (l job at' w u : Loc) (seconds stream : w64) (e : UploadEntry)
    (isStream : e.stream = uint.nat stream) :
    isUploadBody bodies at' e ∗
        uploadGiven C ⟨tcpConn GF c, uint.nat stream⟩ e.request (uploadArriving l job at' w u seconds e)
          (uploadRead C γ bodies c job at' w e) (partsLost w) w ⊢
      ownReturned (uploadParts C γ bodies) job w ⟨tcpConn GF c, uint.nat stream⟩ (e.standIn at') := by
  refine .trans ?_ (ownReturned_intro (uploadParts C γ bodies) job w _ (e.standIn at'))
  unfold uploadGiven
  iintro ⟨#Hentry, H⟩
  icases H with (⟨%got, %response, %flushed, Hw, %valid, Hgives⟩ |
    ⟨%got, %response, Hreading, Hw, %valid, Hgives⟩ | Hlost)
  · -- It has read the whole body.
    ileft
    iexists response, flushed
    rw [show ({ e.request with body := got } : Wandler.Request) = e.far got from rfl]
    rw [show uploadRead C γ bodies c job at' w e got = fun taken =>
      iprop(hasRead C γ bodies c at' e got ∗ partsTaken job w (e.standIn at') taken) from rfl]
    icases (ownStreamWriter_rest _ _ flushed w response).1 $$ Hw with ⟨Hhas, Hw⟩
    icases hasRead_there C γ bodies c at' e got stream isStream response true $$ [$Hhas $Hgives]
      with ⟨-, Hgives⟩
    iframe
    ipureintro; exact valid
  · -- It has answered early.
    ileft
    iexists response, false
    iunfold uploadArriving at Hreading
    icases Hreading with ⟨-, -, #Hlb, Hright, -, -, Htaken⟩
    isplitl [Hw Htaken]
    · unfold ownStreamWriter
      iexists [], response.body
      simp only [Bool.false_eq_true, ↓reduceIte]
      iunfold ownWriter at Hw
      iframe
      ipureintro; exact List.nil_append _ |>.symm
    isplitr
    · ipureintro; exact valid
    rw [uploadParts_mayGive, standIn_method]
    iright
    unfold answersUpload
    iexists at', e, got
    iframe Hentry
    isplitr
    · ipureintro; exact ⟨rfl, isStream.symm⟩
    iright
    iframe Hright Hlb
    isplitr
    · ipureintro; rfl
    rw [show C.toUpload.mayGiveEarly ⟨tcpConn GF c, uint.nat stream⟩ { e.request with body := got }
      response =
      C.early ⟨tcpConn GF c, uint.nat stream⟩ (e.far got) (response.onWire e.request.method) from rfl]
    iexact Hgives
  · iright; iexact Hlost

/-- `handle` for a request whose body is arriving. -/
theorem isHandleArriving_uploads (γs : ServerNames) (h : GoInterfaceOk) (mu : internal.sync.LockNames)
    (l s conn p reader jobs ended : Loc) (maxBlock : Nat) (notNull : l ≠ null) :
    isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler ∗
        (uploadsConn config C γ bodies c).inv ∗ isUploadHandler R C.toUpload h ∗ isServer γs R s ∗
        isLink config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c R total mu l s conn p
          reader jobs ended maxBlock ⊢
      isHandleArriving bodies R h l := by
  iintro ⟨#Hpkg, #Hinv, #Hhandler, #Hserver, #Hlink⟩
  unfold isHandleArriving
  iintro !> %job %rp %at' %a %stream %seconds %e %share %Φ !> ⟨#HisJob, #Hat, %known, #Hhanded, #Hentry,
    %isStream, Hturn, Hr, Hgot, Hright, HR, Ha⟩ HΦ
  obtain ⟨atNotNull, jobNotNull⟩ := known
  obtain ⟨isStream, noBody⟩ := isStream
  wp_apply wp_h2Link_handle_with config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c R
    total γs ⟨go.GoType.PointerType arrivingUpload.ty, #a⟩ mu l s conn p reader jobs ended maxBlock
      job rp
    at' stream _ (e.standIn at') share
    (ownAnswered (uploadParts C γ bodies) c job stream share (e.standIn at'))
    (ownAnswered_fields (uploadParts C γ bodies) c job stream share (e.standIn at'))
    (fun w receiving octets calm =>
      wp_h2Conn_deliver config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c p job w
        stream
        (e.standIn at') share receiving octets calm)
    $$ [$Hpkg $Hinv $Hserver $Hlink $HisJob $Hat $Hhanded Hturn Hr Hgot Hright HR Ha]
  · iintro %w Hw
    unfold answers
    iintro %Ψ HΨ
    rw [show (!decide (e.request.method = ascii "HEAD") && decide (at' = null)) = false by
      simp [atNotNull]]
    unfold newWriter
    simp only [Bool.false_eq_true, ↓reduceIte]
    iStructNamed Hw
    ipersist stream
    imod monoListLbOwn_nil (GF := GF) (A := w8) e.arrived with #Hlb
    wp_method_call; wp_call; wp_auto
    irename «$a2» => Hu
    generalize «$a2_ptr» = u at *
    ihave #Hread := wp_Upload_Read_http2 config C γ bodies c R total l job at' w u seconds e mu s conn p
      reader jobs ended maxBlock stream share isStream notNull jobNotNull
      $$ Hpkg Hinv Hlink HisJob Hat Hhanded Hentry stream
    unfold isUploadHandler
    wp_apply Hhandler $$ %w %rp %u %(⟨tcpConn GF c, uint.nat stream⟩ : ReqId) %(e.request) %share
      %(uploadArriving l job at' w u seconds e) %(uploadRead C γ bodies c job at' w e) %(partsLost w)
      [$Hr $Hread $HR status fields first body flushed Hu Hgot Hright link job begun lost Hturn]
      as ⟨Hafter, HR⟩
    · isplitr
      · ipureintro; exact noBody
      isplitl [status fields first body flushed]
      · unfold ownWriter ownWriterAfter Response.initial
        iexists slice.nil
        iframe
        rw [List.map_nil]
        isplitl [first body]
        · iapply ownBody_nil $$ first body
        isplitl []
        · iapply ownSlice_nil
        · iapply ownSliceCap_nil
      unfold uploadArriving partsTaken uploadOver
      dsimp only
      iframe
      iexact Hlb
    iapply HΨ
    iframe HR
    unfold ownAnswered
    rw [standIn_method]
    iframe HisJob Hhanded
    iapply arriving_returned C γ bodies c l job at' w u seconds stream e isStream
    iframe Hentry
    unfold uploadGiven
    iexact Hafter
  iapply HΦ
  itrivial

omit [HasExt tcpExt] sem package_sem names in
/-- For a real request, the contract of the connection is that of the application. -/
theorem uploadParts_real (i : ReqId) (request : Wandler.Request) (isReal : ¬ request.IsStandIn)
    (response : Response) (ended : Bool) :
    (uploadParts C γ bodies).toStream.mayGive i request response ended ⊣⊢
      (C.toUpload.mayGive i request response ended : IProp GF) := by
  rw [uploadParts_mayGive]
  constructor
  · iintro H
    icases H with (⟨-, H⟩ | H)
    · iexact H
    · iunfold answersUpload at H
      icases H with ⟨%at', %e, %got, %same, -⟩
      exact absurd (by rw [same.1]; exact H2.standIn_isStandIn _ _ _) isReal
  · iintro H
    ileft
    iframe
    ipureintro; exact isReal

theorem canFlush_real (i : ReqId) (request : Wandler.Request) (isReal : ¬ request.IsStandIn)
    (taken : Option Response → IProp GF) (lost : IProp GF) (w : Loc) :
    canFlush (uploadParts C γ bodies).toStream.mayGive i request taken lost w ⊢
      canFlush C.toUpload.mayGive i request taken lost w := by
  iintro #Hcan
  unfold canFlush
  iintro !> %response %flushed %ended %Φ !> ⟨Hw, %valid, Hprogress⟩ HΦ
  ihave Hprogress := (uploadParts_real C γ bodies i request isReal response ended).2 $$ Hprogress
  wp_apply Hcan $$ [$Hw $Hprogress] as %ok Hafter
  · ipureintro; exact valid
  iapply HΦ
  cases ok with
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; iexact Hafter
  | true =>
    simp only [↓reduceIte]
    icases Hafter with ⟨Hw, Hprogress⟩
    iframe Hw
    iapply (uploadParts_real C γ bodies i request isReal response ended).1 $$ Hprogress

/-- What the handler of a request that had arrived gives back is what answers the request. -/
theorem whole_returned (job w u : Loc) (stream : w64) (request : Wandler.Request)
    (isReal : ¬ request.IsStandIn) :
    isComplete γ ⟨tcpConn GF c, uint.nat stream⟩ request ∗ (uploadsConn config C γ bodies c).inv ∗ £ 1 ∗
        uploadGiven C ⟨tcpConn GF c, uint.nat stream⟩ { request with body := [] }
          (uploadReady C c job w u stream request)
          (fun got taken => iprop(⌜got = request.body⌝ ∗ partsTaken job w request taken))
            (partsLost w) w
      ={⊤}=∗ ownReturned (uploadParts C γ bodies) job w ⟨tcpConn GF c, uint.nat stream⟩ request := by
  iintro ⟨#Hi, #Hinv, Hlc, H⟩
  iunfold uploadGiven at H
  icases H with (⟨%got, %response, %flushed, Hw, %valid, Hgives⟩ |
    ⟨%got, %response, Hreading, Hw, %valid, Hgives⟩ | Hlost)
  · -- It has read the whole body.
    imodintro
    iapply ownReturned_intro (uploadParts C γ bodies) job w _ request
    ileft
    iexists response, flushed
    icases (ownStreamWriter_rest _ _ flushed w response).1 $$ Hw with ⟨%isBody, Hw⟩
    subst isBody
    iframe Hw
    isplitr
    · ipureintro; exact valid
    iapply (uploadParts_real C γ bodies _ request isReal response true).2
    iexact Hgives
  · -- It has answered early, but the request had arrived.
    iunfold uploadReady at Hreading
    icases Hreading with ⟨%ready, %isBody, -, Hqueued, Htaken⟩
    have begins : ({ request with body := got } : Wandler.Request).Begins request :=
      ⟨rfl, ⟨ready, isBody.1.symm⟩⟩
    rw [show C.toUpload.mayGiveEarly ⟨tcpConn GF c, uint.nat stream⟩
        { ({ request with body := [] } : Wandler.Request) with body := got } response =
      C.early ⟨tcpConn GF c, uint.nat stream⟩ { request with body := got }
        (response.onWire request.method) from rfl]
    rw [show (uploadsConn config C γ bodies c).inv = uploadInvAllAt config.words H2.hpack γ C from rfl]
    imod uploadAll_decided config.words H2.hpack C γ ⟨tcpConn GF c, uint.nat stream⟩ request
      { request with body := got } (response.onWire request.method) begins
      $$ Hinv Hi Hqueued Hgives Hlc with Hgives
    rw [show C.progress ⟨tcpConn GF c, uint.nat stream⟩ request (response.onWire request.method) true =
      C.toUpload.mayGive ⟨tcpConn GF c, uint.nat stream⟩ request response true from rfl]
    imodintro
    iapply ownReturned_intro (uploadParts C γ bodies) job w _ request
    ileft
    iexists response, false
    isplitl [Hw Htaken]
    · unfold ownStreamWriter
      iexists [], response.body
      simp only [Bool.false_eq_true, ↓reduceIte]
      iunfold ownWriter at Hw
      iframe
      ipureintro; exact List.nil_append _ |>.symm
    isplitr
    · ipureintro; exact valid
    iapply (uploadParts_real C γ bodies _ request isReal response true).2
    iexact Hgives
  · imodintro
    iapply ownReturned_intro (uploadParts C γ bodies) job w _ request
    iright; iexact Hlost

/-- `handle` for a request that had arrived. -/
theorem isHandle_uploads (γs : ServerNames) (h : GoInterfaceOk) (mu : internal.sync.LockNames)
    (l s conn p reader jobs ended a : Loc) (maxBlock : Nat) (notNull : l ≠ null) :
    isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler ∗
        (uploadsConn config C γ bodies c).inv ∗ isUploadHandler R C.toUpload h ∗ isServer γs R s ∗
        isLink config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c R total mu l s conn p
          reader jobs ended maxBlock ∗
        structFieldRef wholeUploads go!"h" a ↦□ interface.ok h ⊢
      isHandle R (uploadParts C γ bodies) (uploadsConn config C γ bodies c).parts c
        ⟨go.GoType.PointerType wholeUploads.ty, #a⟩ l := by
  iintro ⟨#Hpkg, #Hinv, #Hhandler, #Hserver, #Hlink, #Ha⟩
  unfold isHandle
  iintro !> %job %rp %stream %request %share %Φ !> ⟨#HisJob, #Hat, #Hhanded, #Hparts, Hturn, Hr, Hpre,
    HR⟩ HΦ
  rw [show (uploadParts C γ bodies).pre ⟨tcpConn GF c, uint.nat stream⟩ request =
    iprop(⌜¬ request.IsStandIn⌝ ∗ C.queued ⟨tcpConn GF c, uint.nat stream⟩ request ∗
      isComplete γ ⟨tcpConn GF c, uint.nat stream⟩ request) from rfl]
  icases Hpre with ⟨%isReal, Hqueued, #Hi⟩
  wp_apply wp_h2Link_handle_with config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c R
    total γs ⟨go.GoType.PointerType wholeUploads.ty, #a⟩ mu l s conn p reader jobs ended maxBlock job rp
    null stream _ request share (ownAnswered (uploadParts C γ bodies) c job stream share request)
    (ownAnswered_fields (uploadParts C γ bodies) c job stream share request)
    (fun w receiving octets calm =>
      wp_h2Conn_deliver config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c p job w
        stream
        request share receiving octets calm)
    $$ [$Hpkg $Hinv $Hserver $Hlink $HisJob $Hat $Hhanded Hturn Hr Hqueued HR]
  · iintro %w Hw
    unfold answers
    iintro %Ψ HΨ
    rw [decide_true_of rfl, Bool.and_true]
    imod newWriter_start config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c R total
      mu l s
      conn p reader jobs ended maxBlock job w stream request share notNull
      $$ [$Hpkg $Hinv $Hlink $HisJob $Hhanded $Hparts $Hturn $Hw] with ⟨Hw, #Hcan⟩
    iunfold ownRequest at Hr
    icases Hr with ⟨%reqFields, %addr, Hr, HreqFields⟩
    wp_method_call; wp_call; wp_auto_lc 1
    irename «$r0» => Hu
    generalize «$r0_ptr» = u at *
    ihave #Hcan' := canFlush_real C γ bodies _ request isReal _ _ w $$ Hcan
    have isInv : (uploadsConn config C γ bodies c).inv = uploadInvAllAt config.words H2.hpack γ C := rfl
    ihave #Hread := wp_Upload_Read_whole config C γ c job w u stream request $$ [] [] Hcan'
    · rw [← isInv]; iexact Hinv
    · iexact Hi
    iunfold ownStreamWriter at Hw
    simp only [Bool.false_eq_true, ↓reduceIte]
    icases Hw with ⟨%before, %rest, %whole, Hw, %none, Htaken⟩
    subst none
    obtain rfl : rest = [] := by simpa [Response.initial] using whole.symm
    rw [show ({ Response.initial with body := [] } : Response) = .initial from rfl]
    unfold isUploadHandler
    iapply wp_fupd
    wp_apply Hhandler $$ %w %rp %u %(⟨tcpConn GF c, uint.nat stream⟩ : ReqId)
      %({ request with body := [] }) %share %(uploadReady C c job w u stream request)
      %(fun got taken => iprop(⌜got = request.body⌝ ∗ partsTaken job w request taken)) %(partsLost w)
      [$Hread $HR Hr HreqFields Hw Hu Hqueued Htaken] as ⟨Hafter, HR⟩
    · isplitl [Hr HreqFields]
      · unfold ownRequest
        iexists reqFields, addr
        iframe
      isplitr
      · ipureintro; rfl
      isplitl [Hw]
      · unfold ownWriter
        iexact Hw
      unfold uploadReady uploadOver
      iexists request.body
      iframe
      ipureintro; exact ⟨rfl, .inl rfl⟩
    imod whole_returned config C γ bodies c job w u stream request isReal $$ [$Hi $Hinv $Hlc1 Hafter]
      with Hreturned
    · unfold uploadGiven
      iexact Hafter
    imodintro
    iapply HΨ
    iframe HR
    unfold ownAnswered
    iframe HisJob Hhanded Hreturned
  iapply HΦ
  itrivial

end handler

end github_com.iasakura.wandler

end proof

end Perennial
