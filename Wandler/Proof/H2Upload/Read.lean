/-
What a handler gets with the body of a request over HTTP/2 that is still arriving: `Read`
(`readHTTP2` in `h2upload.go`), and `Flush` after that.

`uploadArriving`, `uploadRead` and `partsLost` are what the server chooses for `canRead`
(`Wandler/Spec/Uploads.lean`).
-/
module

public import Wandler.Proof.H2Upload.Await
public import Wandler.Proof.H2Conn.Link
public import Wandler.Spec.Uploads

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

/-! ## Flush, for the request in place of its stand-in -/

omit [HasExt tcpExt] package_sem names in
/-- The server may have `rest` besides what `Flush` has taken. -/
theorem ownStreamWriter_rest (taken : Option Response → IProp GF) (rest : IProp GF) (flushed : Bool)
    (w : Loc) (response : Response) :
    ownStreamWriter (fun t => iprop(rest ∗ taken t)) flushed w response ⊣⊢
      rest ∗ ownStreamWriter taken flushed w response := by
  unfold ownStreamWriter
  cases flushed with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    constructor
    · iintro ⟨%before, %left, %whole, Hw, %none, Hrest, Htaken⟩
      iframe Hrest
      iexists before, left
      iframe
      ipureintro; exact ⟨whole, none⟩
    · iintro ⟨Hrest, %before, %left, %whole, Hw, %none, Htaken⟩
      iexists before, left
      iframe
      ipureintro; exact ⟨whole, none⟩
  | true =>
    simp only [↓reduceIte]
    constructor
    · iintro ⟨%before, %left, %whole, Hw, Hrest, Htaken⟩
      iframe Hrest
      iexists before, left
      iframe
      ipureintro; exact whole
    · iintro ⟨Hrest, %before, %left, %whole, Hw, Htaken⟩
      iexists before, left
      iframe
      ipureintro; exact whole

omit [HasExt tcpExt] package_sem names in
/-- What `Flush` needs for one request may be what it needs for another, as long as the server has
`rest`. -/
theorem canFlush_change (progress progress' : ReqId → Wandler.Request → Response → Bool → IProp GF)
    (i : ReqId) (request request' : Wandler.Request) (taken : Option Response → IProp GF)
    (rest lost : IProp GF) (w : Loc)
    (there : ∀ response ended, rest ∗ progress' i request' response ended ⊢
      rest ∗ progress i request response ended)
    (back : ∀ response ended, rest ∗ progress i request response ended ⊢
      rest ∗ progress' i request' response ended) :
    canFlush progress i request taken lost w ⊢
      canFlush progress' i request' (fun t => iprop(rest ∗ taken t)) lost w := by
  iintro #Hcan
  unfold canFlush
  iintro !> %response %flushed %ended %Φ !> ⟨Hw, %valid, Hprogress⟩ HΦ
  icases (ownStreamWriter_rest taken rest flushed w response).1 $$ Hw with ⟨Hrest, Hw⟩
  icases there response ended $$ [$Hrest $Hprogress] with ⟨Hrest, Hprogress⟩
  wp_apply Hcan $$ [$Hw $Hprogress] as %ok Hafter
  · ipureintro; exact valid
  iapply HΦ
  cases ok with
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; iexact Hafter
  | true =>
    simp only [↓reduceIte]
    icases Hafter with ⟨Hw, Hprogress⟩
    icases back response ended $$ [$Hrest $Hprogress] with ⟨Hrest, Hprogress⟩
    iframe Hprogress
    iapply (ownStreamWriter_rest taken rest true w response).2
    iframe

section read
variable (config : Config) (C : UploadAllContract GF) (γ : UploadNames) (bodies : GName) (c : w64)
variable (R : Qp → IProp GF) (total : Qp)

/-- A handler that has read the whole body `got`, and has given what it has for that, may answer the
stand-in of its request with what answers the request. -/
def hasRead (at' : Loc) (e : UploadEntry) (got : Bytes) : IProp GF :=
  iprop(isUploadBody bodies at' e ∗ isWhole C γ (tcpConn GF c) e got ∗ ghostVar e.right (1 : Qp).half
    ())

omit [HasExt tcpExt] sem package_sem names in
/-- `mayGive` of the contract of the connection. -/
theorem uploadParts_mayGive (i : ReqId) (request : Wandler.Request) (response : Response)
  (ended : Bool) :
    (uploadParts C γ bodies).toStream.mayGive i request response ended =
      iprop((⌜¬ request.IsStandIn⌝ ∗ C.toUpload.mayGive i request response ended) ∨
        answersUpload C γ bodies i request (response.onWire request.method) ended) := rfl

omit [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] go_gctx sem package_sem names in
theorem standIn_method (at' : Loc) (e : UploadEntry) : (e.standIn at').method = e.request.method := rfl

theorem hasRead_there (at' : Loc) (e : UploadEntry) (got : Bytes) (stream : w64)
    (isStream : e.stream = uint.nat stream) (response : Response) (ended : Bool) :
    hasRead C γ bodies c at' e got ∗
        C.toUpload.mayGive ⟨tcpConn GF c, uint.nat stream⟩ (e.far got) response ended ⊢
      hasRead C γ bodies c at' e got ∗
        (uploadParts C γ bodies).toStream.mayGive ⟨tcpConn GF c, uint.nat stream⟩ (e.standIn at')
          response
          ended := by
  unfold hasRead
  iintro ⟨⟨#Hentry, #Hwhole, Hright⟩, Hprogress⟩
  iframe Hentry Hwhole Hright
  iunfold isWhole at Hwhole
  icases Hwhole with ⟨#Hi, #Hended, -⟩
  rw [uploadParts_mayGive, standIn_method]
  iright
  unfold answersUpload
  iexists at', e, got
  rw [← isStream]
  iframe Hentry
  isplitr
  · ipureintro; exact ⟨rfl, rfl⟩
  ileft
  iframe Hi Hended
  rw [show C.toUpload.mayGive ⟨tcpConn GF c, e.stream⟩ (e.far got) response ended =
    C.progress ⟨tcpConn GF c, e.stream⟩ (e.far got) (response.onWire e.request.method) ended from rfl]
  iexact Hprogress

theorem hasRead_back (at' : Loc) (e : UploadEntry) (got : Bytes) (stream : w64)
    (isStream : e.stream = uint.nat stream) (response : Response) (ended : Bool) :
    hasRead C γ bodies c at' e got ∗
        (uploadParts C γ bodies).toStream.mayGive ⟨tcpConn GF c, uint.nat stream⟩ (e.standIn at')
          response
          ended ⊢
      hasRead C γ bodies c at' e got ∗
        C.toUpload.mayGive ⟨tcpConn GF c, uint.nat stream⟩ (e.far got) response ended := by
  unfold hasRead
  iintro ⟨⟨#Hentry, #Hwhole, Hright⟩, Hprogress⟩
  rw [uploadParts_mayGive, standIn_method]
  icases Hprogress with (⟨%isReal, -⟩ | Hprogress)
  · exact absurd (H2.standIn_isStandIn _ _ _) isReal
  iunfold answersUpload at Hprogress
  icases Hprogress with ⟨%at'', %e', %got', %same, #Hentry', Hprogress⟩
  obtain ⟨-, -, tag⟩ := H2.standIn_inj same.1
  obtain rfl := locTag_inj tag
  icases isUploadBody_agree bodies at' e e' $$ Hentry Hentry' with %isEntry
  subst isEntry
  icases Hprogress with (⟨#Hi', -, Hprogress⟩ | ⟨-, Hright', -, -⟩)
  · iframe Hentry Hwhole Hright
    iunfold isWhole at Hwhole
    icases Hwhole with ⟨#Hi, -, -⟩
    rw [← isStream]
    unfold isComplete
    icases ghostMapElem_agree _ _ _ _ _ _ $$ Hi Hi' with %isFar
    rw [show C.toUpload.mayGive ⟨tcpConn GF c, e.stream⟩ (e.far got) response ended =
      C.progress ⟨tcpConn GF c, e.stream⟩ (e.far got) (response.onWire e.request.method) ended from
        rfl, isFar]
    iexact Hprogress
  · iexfalso
    icases ghostVar_valid_2 $$ Hright Hright' with %H
    have : (1 / 2 + 1 : Rat) ≤ 1 := H.1
    grind

/-! ## Read -/

/-- The `Upload` of a request over HTTP/2, for the writer `w`. -/
abbrev uploadOver (w : Loc) (seconds state : w64) (ready : GoString) (link job : Loc) : Upload :=
  { conn' := W64 0, reader' := null, seconds' := seconds, maxBody' := W64 0, waits' := false,
    state' := state, writer' := w, stream' := null, overHTTP2' := true, ready' := ready, link' := link,
    job' := job }

variable (l job at' w u : Loc) (seconds : w64) (e : UploadEntry)

/-- The handler of `job` has read `got`, and more of the body may come. The body is that of the entry
`e`. -/
def uploadArriving (got : Bytes) : IProp GF :=
  iprop(u ↦ uploadOver w seconds (W64 0) go!"" l job ∗
    ghostVar e.got (1 : Qp).half got ∗ monoListLbOwn e.arrived got ∗ ghostVar e.right 1 () ∗
    structFieldRef ResponseWriter go!"link" w ↦ null ∗ structFieldRef ResponseWriter go!"job" w ↦ null ∗
    partsTaken job w (e.standIn at') none)

/-- The handler of `job` has read the whole body, `got`. `taken` is what `Flush` has taken of the
response. -/
def uploadRead (got : Bytes) (taken : Option Response) : IProp GF :=
  iprop(hasRead C γ bodies c at' e got ∗ partsTaken job w (e.standIn at') taken)

/-- `readHTTP2` of the `Upload` at `u`, when the server has `P`, returns what `Q` says. -/
def readsOver (u : Loc) (P : IProp GF) (Q : GoString → Bool → IProp GF) : IProp GF :=
  iprop(∀ Ψ : val → IProp GF, P -∗
    (∀ (part : GoString) (ok : Bool), Q part ok -∗ Ψ (PairV #part #ok)) -∗
    WP (App (Val (u @!! go.GoType.PointerType Upload.ty @!! go!"readHTTP2")) (Val #())) {{ Ψ }})

omit [HasExt tcpExt] names in
/-- Over HTTP/2, `Read` is `readHTTP2`. -/
theorem wp_Upload_Read_over (w link job u : Loc) (seconds state : w64) (ready : GoString)
    (Q : GoString → Bool → IProp GF) :
    {{ u ↦ uploadOver w seconds state ready link job ∗
        readsOver u iprop(u ↦ uploadOver w seconds state ready link job) Q }}
      (App (Val (u @!! go.GoType.PointerType Upload.ty @!! go!"Read")) (Val #()))
    {{ (part : GoString) (ok : Bool), RET (PairV #part #ok); Q part ok }} := by
  wp_start as ⟨Hu, Hread⟩
  wp_auto
  unfold readsOver
  wp_apply Hread $$ Hu as %part %ok HQ
  iapply HΦ $$ HQ

/-- What `Read` returns, as in `canRead`. -/
def readResult (i : ReqId) (r : Wandler.Request) (reading : Bytes → IProp GF)
    (taken : Bytes → Option Response → IProp GF) (lost : IProp GF) (w : Loc) (got : Bytes)
    (part : GoString) (ok : Bool) : IProp GF :=
  iprop((⌜ok = true ∧ part ≠ [] ∧ (got ++ part).length < 2 ^ 64⌝ ∗ reading (got ++ part)) ∨
    (⌜ok = true ∧ part = []⌝ ∗ C.toUpload.pre i { r with body := got } ∗ taken got none ∗
      canFlush C.toUpload.mayGive i { r with body := got } (taken got) lost w) ∨
    (⌜ok = false⌝ ∗ lost))

omit [HasExt tcpExt] package_sem names in
/-- `Read` returns "" and true: the body is over, and the whole request is `whole`. -/
theorem readResult_end (i : ReqId) (r whole : Wandler.Request) (reading : Bytes → IProp GF)
    (taken : Bytes → Option Response → IProp GF) (lost : IProp GF) (w : Loc) (got : Bytes)
    (same : { r with body := got } = whole) :
    C.pre i whole ∗ taken got none ∗ canFlush C.toUpload.mayGive i whole (taken got) lost w ⊢
      readResult C i r reading taken lost w got [] true := by
  subst same
  unfold readResult
  rw [show C.toUpload.pre = C.pre from rfl]
  iintro H
  iright; ileft
  iframe H
  ipureintro; exact ⟨rfl, rfl⟩

theorem wp_Upload_readHTTP2 (mu : internal.sync.LockNames) (s conn p reader jobs ended : Loc)
    (maxBlock : Nat) (stream : w64) (share : Qp) (isStream : e.stream = uint.nat stream)
    (notNull : l ≠ null) (isJob' : job ≠ null) (got : Bytes) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler ∗
        (uploadsConn config C γ bodies c).inv ∗
        isLink config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c R total mu l s conn p
          reader jobs ended maxBlock ∗
        isJob job stream (decide (e.request.method = ascii "HEAD")) ∗
        structFieldRef h2Job go!"body" job ↦□ at' ∗ isHanded job share (e.standIn at') ∗
        isUploadBody bodies at' e ∗ structFieldRef ResponseWriter go!"stream" w ↦□ null ∗
        uploadArriving l job at' w u seconds e got }}
      (App (Val (u @!! go.GoType.PointerType Upload.ty @!! go!"readHTTP2")) (Val #()))
    {{ (part : GoString) (ok : Bool), RET (PairV #part #ok);
        readResult C ⟨tcpConn GF c, uint.nat stream⟩ e.request (uploadArriving l job at' w u seconds e)
          (uploadRead C γ bodies c job at' w e) (partsLost w) w got part ok }} := by
  wp_start as ⟨#Hinv, #Hlink, #HisJob, #Hat, #Hhanded, #Hentry, #Hstream, Hreading⟩
  ihave #Hpkg : (isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler) $$ []
  · iframe #
  iapply wp_fupd
  iunfold uploadArriving at Hreading
  icases Hreading with ⟨Hu, Hgot, #Hlb, Hright, HlinkOf, HjobOf, Htaken⟩
  unfold needMore complete uploadOver
  wp_auto
  wp_apply wp_h2Link_takeBody config C γ bodies c R total mu l s conn p reader jobs ended maxBlock
    job at'
    stream _ share e seconds got $$ [$Hinv $Hlink $HisJob $Hat $Hhanded $Hentry $Hgot]
    as %state %part Hpart
  iunfold bodyTaken at Hpart
  icases Hpart with (⟨%isPart, Hgot, #Hlb'⟩ | ⟨%isEnd, Hgot, #Hwhole⟩ | ⟨%isCut, -⟩)
  · -- A next part.
    obtain ⟨rfl, some, small⟩ := isPart
    wp_apply wp_string_len as %fits
    have : part.length ≠ 0 := fun is => some (List.eq_nil_of_length_eq_zero is)
    rw [show decide (W64 (part.length : Int) = W64 0) = false from decide_false_of (by word)]
    wp_auto
    imodintro
    iapply HΦ
    unfold readResult
    ileft
    isplitr
    · ipureintro; exact ⟨rfl, some, small⟩
    unfold uploadArriving
    iframe Hu Hgot Hlb' Hright HlinkOf HjobOf Htaken
  · -- The body is over.
    obtain ⟨rfl, rfl⟩ := isEnd
    wp_apply wp_string_len as -
    rw [show decide (job = null) = false from decide_false_of isJob']
    ihave #Hjob : (isJob job stream (decide (e.request.method = ascii "HEAD")) : IProp GF) $$ []
    · iexact HisJob
    iunfold isJob at Hjob
    icases Hjob with ⟨-, #HheadOnly, -⟩
    wp_auto_lc 2
    wp_join iprop(∃ (target job' : Loc), "u" ∷ u_ptr ↦ u ∗
        "HlinkOf" ∷ structFieldRef ResponseWriter go!"link" w ↦ target ∗
        "HjobOf" ∷ structFieldRef ResponseWriter go!"job" w ↦ job' ∗
        "%Htarget" ∷ ⌜target = (if (e.standIn at').method ≠ ascii "HEAD" then l else null) ∧
          ((e.standIn at').method ≠ ascii "HEAD" → job' = job)⌝)
      at (if: _ then _ else _) with [u Hu HlinkOf HjobOf] as Hnext
    · rw [standIn_method]
      by_cases isHead : e.request.method = ascii "HEAD"
      · rw [decide_true_of isHead]
        wp_auto
        isplitr
        · ipureintro; rfl
        iexists null, null
        iframe
        ipureintro; exact ⟨by rw [ite_eq_right (fun is => is isHead)], fun is => absurd isHead is⟩
      · rw [decide_false_of isHead]
        wp_auto
        isplitr
        · ipureintro; rfl
        iexists l, job
        iframe
        ipureintro; exact ⟨by rw [ite_eq_left isHead], fun _ => rfl⟩
    iNamed Hnext
    imod isWhole_take C γ (tcpConn GF c) e got $$ Hwhole Hright Hlc1 with ⟨Hqueued, Hright⟩
    ihave #Hwhole' : iprop(isComplete γ ⟨tcpConn GF c, e.stream⟩ (e.far got) ∗ isEnded e) $$ []
    · iunfold isWhole at Hwhole
      icases Hwhole with ⟨#Hi, #Hended, -⟩
      iframe Hi Hended
    icases Hwhole' with ⟨#Hi, #Hended⟩
    rw [show (uploadsConn config C γ bodies c).inv = uploadInvAllAt config.words H2.hpack γ C from rfl]
    imod uploadAll_turn config.words H2.hpack C γ ⟨tcpConn GF c, e.stream⟩ (e.far got)
      $$ Hinv Hi Hqueued Hlc2 with Hpre
    ipersist HlinkOf
    ipersist HjobOf
    ihave #Hparts : ((uploadsConn config C γ bodies c).parts ⟨tcpConn GF c, uint.nat stream⟩
        (e.standIn at') : IProp GF) $$ []
    · rw [show (uploadsConn config C γ bodies c).parts ⟨tcpConn GF c, uint.nat stream⟩ (e.standIn at') =
        maySendParts bodies (e.standIn at') from rfl]
      unfold maySendParts
      iright
      iexists at', e
      iframe Hentry Hended
      ipureintro; rfl
    rw [show uploadInvAllAt config.words H2.hpack γ C = (uploadsConn config C γ bodies c).inv from rfl]
    ihave #Hflush := wp_ResponseWriter_Flush_http2 config (uploadParts C γ bodies)
      (uploadsConn config C γ bodies c) c R total mu l s conn p reader jobs ended maxBlock job w
        target job'
      stream _ (e.standIn at') share notNull Htarget.1 Htarget.2
      $$ Hpkg Hinv Hlink HisJob Hhanded Hparts Hstream HlinkOf HjobOf
    imodintro
    iapply HΦ
    iapply readResult_end C _ e.request (e.far got) _ _ _ w got rfl
    rw [isStream]
    iframe Hpre
    isplitl
    · unfold uploadRead hasRead
      iframe Hentry Hwhole Hright Htaken
    rw [show uploadRead C γ bodies c job at' w e got = fun taken =>
      iprop(hasRead C γ bodies c at' e got ∗ partsTaken job w (e.standIn at') taken) from rfl]
    iapply canFlush_change _ C.toUpload.mayGive _ (e.standIn at') _ (partsTaken job w (e.standIn at'))
      (hasRead C γ bodies c at' e got) (partsLost w) w
      (hasRead_there C γ bodies c at' e got stream isStream)
      (hasRead_back C γ bodies c at' e got stream isStream) $$ Hflush
  · -- The rest will not come.
    obtain ⟨rfl, rfl⟩ := isCut
    wp_apply wp_string_len as -
    iunfold partsTaken at Htaken
    icases Htaken with ⟨Hbegun, Hlost, -⟩
    wp_auto
    imodintro
    iapply HΦ
    unfold readResult
    iright; iright
    isplitr
    · ipureintro; rfl
    unfold partsLost
    iexists true
    iframe
    ileft; ipureintro; rfl

/-- The handler of `job` may read the body while it arrives, and then call `Flush`. -/
theorem wp_Upload_Read_http2 (mu : internal.sync.LockNames) (s conn p reader jobs ended : Loc)
    (maxBlock : Nat) (stream : w64) (share : Qp) (isStream : e.stream = uint.nat stream)
    (notNull : l ≠ null) (isJob' : job ≠ null) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler -∗
      (uploadsConn config C γ bodies c).inv -∗
      isLink config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c R total mu l s conn p
        reader jobs ended maxBlock -∗
      isJob job stream (decide (e.request.method = ascii "HEAD")) -∗
      structFieldRef h2Job go!"body" job ↦□ at' -∗ isHanded job share (e.standIn at') -∗
      isUploadBody bodies at' e -∗ structFieldRef ResponseWriter go!"stream" w ↦□ null -∗
      canRead C.toUpload ⟨tcpConn GF c, uint.nat stream⟩ e.request
        (uploadArriving l job at' w u seconds e)
        (uploadRead C γ bodies c job at' w e) (partsLost w) w u := by
  iintro #Hpkg #Hinv #Hlink #HisJob #Hat #Hhanded #Hentry #Hstream
  unfold canRead
  iintro !> %got %Φ !> Hreading HΦ
  iunfold uploadArriving at Hreading
  icases Hreading with ⟨Hu, Hafter⟩
  wp_apply wp_Upload_Read_over w l job u seconds (W64 0) go!""
    (readResult C ⟨tcpConn GF c, uint.nat stream⟩
    e.request (uploadArriving l job at' w u seconds e) (uploadRead C γ bodies c job at' w e)
      (partsLost w)
    w got) $$ [$Hu Hafter] as %part %ok Hpart
  · unfold readsOver
    iintro %Ψ Hu HΨ
    wp_apply wp_Upload_readHTTP2 config C γ bodies c R total l job at' w u seconds e mu s conn p reader
      jobs ended maxBlock stream share isStream notNull isJob' got
      $$ [$Hpkg $Hinv $Hlink $HisJob $Hat $Hhanded $Hentry $Hstream Hu Hafter] as %part %ok Hpart
    · unfold uploadArriving
      iframe
    iapply HΨ $$ Hpart
  iapply HΦ
  unfold readResult
  iexact Hpart

/-! ## Read, when the whole request had arrived -/

/-- The handler has read `got` of the body of the request `request`, which is nothing or all of it,
  and all
of it has arrived. -/
def uploadReady (stream : w64) (request : Wandler.Request) (got : Bytes) : IProp GF :=
  iprop(∃ ready : Bytes, ⌜request.body = got ++ ready ∧ (got = [] ∨ ready = [])⌝ ∗
    u ↦ uploadOver null (W64 0) (W64 2) ready null null ∗
    C.queued ⟨tcpConn GF c, uint.nat stream⟩ request ∗ partsTaken job w request none)

theorem wp_Upload_readHTTP2_whole (stream : w64) (request : Wandler.Request) (got : Bytes) :
    {{ uploadInvAllAt config.words H2.hpack γ C ∗
        isComplete γ ⟨tcpConn GF c, uint.nat stream⟩ request ∗
        canFlush C.toUpload.mayGive ⟨tcpConn GF c, uint.nat stream⟩ request (partsTaken job w request)
          (partsLost w) w ∗
        uploadReady C c job w u stream request got }}
      (App (Val (u @!! go.GoType.PointerType Upload.ty @!! go!"readHTTP2")) (Val #()))
    {{ (part : GoString) (ok : Bool), RET (PairV #part #ok);
        readResult C ⟨tcpConn GF c, uint.nat stream⟩ { request with body := [] }
          (uploadReady C c job w u stream request)
          (fun got taken => iprop(⌜got = request.body⌝ ∗ partsTaken job w request taken))
            (partsLost w) w
          got part ok }} := by
  wp_start as ⟨#Hinv, #Hi, #Hflush, Hreading⟩
  iapply wp_fupd
  iunfold uploadReady at Hreading
  icases Hreading with ⟨%ready, %isBody, Hu, Hqueued, Htaken⟩
  unfold needMore complete uploadOver
  wp_auto_lc 1
  wp_apply wp_string_len as %fits
  obtain ⟨isBody, once⟩ := isBody
  by_cases none : ready = []
  · subst none
    rw [List.append_nil] at isBody
    subst isBody
    wp_auto
    imod uploadAll_turn config.words H2.hpack C γ ⟨tcpConn GF c, uint.nat stream⟩ request
      $$ Hinv Hi Hqueued Hlc1 with Hpre
    imodintro
    iapply HΦ
    iapply readResult_end C _ { request with body := [] } request _ _ _ w request.body rfl
    iframe Hpre
    iframe Htaken
    isplitr
    · ipureintro; rfl
    iapply canFlush_change _ C.toUpload.mayGive _ request _ (partsTaken job w request)
      iprop(⌜request.body = request.body⌝) (partsLost w) w (fun _ _ => .rfl) (fun _ _ => .rfl) $$ Hflush
  · have some : ready.length ≠ 0 := fun is => none (List.eq_nil_of_length_eq_zero is)
    rw [show decide (W64 (ready.length : Int) = W64 0) = false from decide_false_of (by word)]
    wp_auto
    imodintro
    iapply HΦ
    unfold readResult
    ileft
    isplitr
    · ipureintro
      refine ⟨rfl, none, ?_⟩
      rw [once.resolve_right none, List.nil_append]
      omega
    unfold uploadReady
    iexists []
    iframe
    ipureintro; exact ⟨by rw [List.append_nil]; exact isBody, .inr rfl⟩

/-- The handler of `job` may read the body of the request `request`, which had arrived. -/
theorem wp_Upload_Read_whole (stream : w64) (request : Wandler.Request) :
    ⊢ uploadInvAllAt config.words H2.hpack γ C -∗
      isComplete γ ⟨tcpConn GF c, uint.nat stream⟩ request -∗
      canFlush C.toUpload.mayGive ⟨tcpConn GF c, uint.nat stream⟩ request (partsTaken job w request)
        (partsLost w) w -∗
      canRead C.toUpload ⟨tcpConn GF c, uint.nat stream⟩ { request with body := [] }
        (uploadReady C c job w u stream request)
        (fun got taken => iprop(⌜got = request.body⌝ ∗ partsTaken job w request taken)) (partsLost w)
          w u := by
  iintro #Hinv #Hi #Hflush
  unfold canRead
  iintro !> %got %Φ !> Hreading HΦ
  iunfold uploadReady at Hreading
  icases Hreading with ⟨%ready, %isBody, Hu, Hafter⟩
  wp_apply wp_Upload_Read_over null null null u (W64 0) (W64 2) ready
    (readResult C ⟨tcpConn GF c, uint.nat stream⟩ { request with body := [] }
      (uploadReady C c job w u stream request)
      (fun got taken => iprop(⌜got = request.body⌝ ∗ partsTaken job w request taken)) (partsLost w) w
        got)
    $$ [$Hu Hafter] as %part %ok Hpart
  · unfold readsOver
    iintro %Ψ Hu HΨ
    wp_apply wp_Upload_readHTTP2_whole config C γ c job w u stream request got
      $$ [$Hinv $Hi $Hflush Hu Hafter] as %part %ok Hpart
    · unfold uploadReady
      iexists ready
      iframe
      ipureintro; exact isBody
    iapply HΨ $$ Hpart
  iapply HΦ
  unfold readResult
  iexact Hpart

end read

end github_com.iasakura.wandler

end proof

end Perennial
