/-
`receive` in `h2upload.go`: a frame of the client goes to the body of a request that a handler reads, or is
read as the frames of the other servers (`wp_h2Conn_receive`). Then a request whose header section has
arrived gets its handler.

* `ownJobs_known`: what a job has in its field `body`.
* `ownClear`: the connection before a frame that is not about a body that a handler reads.
* `isReceive_uploads`: `receive` for a link whose handlers read bodies.
-/
module

public import Wandler.Proof.H2Conn
public import Wandler.Proof.H2Upload.Begin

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

section jobs
variable (body : Wandler.Request → Loc → IProp GF) [∀ request at', Persistent (body request at')]

omit [HasExt tcpExt] package_sem [∀ request at', Persistent (body request at')] in
/-- The job of a handler is an `h2Job` for its request. -/
theorem ownJobs_known (jobs job : Loc) (share : Qp) (request : Wandler.Request) :
    ⊢ ownJobs body R total jobs -∗ isHanded job share request -∗
      ownJobs body R total jobs ∗ isJobOf body job request := by
  unfold ownJobs isHanded
  iintro H ⟨%turns, #Hjob⟩
  iNamed H
  icases Perennial.ghost_map_lookup $$ Hhanded Hjob with %found
  ihave #Hof := BigSepM.bigSepM_lookup found $$ Hknown
  iframe Hof
  iexists running, shares, handed
  iframe # ∗
  ipureintro; exact Hsame

end jobs

omit [HasExt tcpExt] package_sem names sem in
/-- A body that the server has taken back from the handler is not one that the server has heard of. -/
theorem uploadHalf_three (e : UploadEntry) (whole whole' : Bool) (arrived arrived' : Bytes) :
    ⊢ uploadHalf (GF := GF) e whole arrived -∗ uploadHalf e whole arrived -∗
      uploadHalf e whole' arrived' -∗ False := by
  unfold uploadHalf
  iintro ⟨-, H⟩ ⟨-, H'⟩ ⟨-, Hother⟩
  ihave H := (monoListAuthOwn_halves (GF := GF) e.arrived arrived).2 $$ [$H $H']
  icases monoListAuthOwn_agree $$ H Hother with %is
  exact absurd is.1 (by
    intro small
    have : (1 : Rat) + 1 / 2 ≤ 1 := small
    grind)

/-- While a handler reads the body of a request that the server has heard of, it is not cut off. -/
theorem uploadConn_cut (seen : H2.Reading H2.hpack.Table) (octets : Bytes)
    (heard : List (Nat × Except Refusal Wandler.Request)) (stream : Nat) (at' : Loc) (e : UploadEntry)
    (whole : Bool) (arrived : Bytes) (mem : (stream, .ok (e.standIn at')) ∈ heard) :
    (uploadsConn config C γ bodies c).own (tcpConn GF c) seen octets heard ∗
        isUploadBody bodies at' e ∗ uploadHalf e whole arrived ∗ uploadHalf e whole arrived ⊢ False := by
  rw [uploadsConn_own]
  unfold ownUploadConn
  iintro ⟨⟨%uploading, %uploads, %before, %handed, %kept, -, %known, -, Hkept⟩, #Hentry, Hhalf, Hhalf'⟩
  obtain ⟨body, isBody, isRequest, -⟩ := known.2.holds stream _ mem (H2.standIn_isStandIn _ _ _)
  icases BigSepM.bigSepM_lookup isBody $$ Hkept with Hbody
  iunfold ownUploadBody at Hbody
  icases Hbody with ⟨%loc, %e', %isTag, #Hentry', Hother, -⟩
  obtain ⟨-, -, tag⟩ := H2.standIn_inj isRequest
  have isLoc : at' = loc := locTag_inj (tag.trans isTag.1)
  subst isLoc
  icases isUploadBody_agree bodies at' e e' $$ Hentry Hentry' with %same
  subst same
  iapply uploadHalf_three e _ _ _ _ $$ Hhalf Hhalf' Hother

/-- The connection, before a frame on `stream` that is not about a body that a handler reads. -/
def ownClear (seen : H2.Reading H2.hpack.Table) (octets : Bytes) (streams : GoSlice)
    (all : List H2.Kept) (stream : Nat) : IProp GF :=
  iprop(∃ heard : List (Nat × Except Refusal Wandler.Request),
    (uploadsConn config C γ bodies c).own (tcpConn GF c) seen octets heard ∗
    ownStreams config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c heard streams all ∗
    ⌜H2.Clear seen heard stream⌝)

/-- The server does not keep the stream. -/
theorem ownClear_absent {seen : H2.Reading H2.hpack.Table} {octets : Bytes} {streams : GoSlice}
    {all : List H2.Kept} {stream : Nat} {heard : List (Nat × Except Refusal Wandler.Request)}
    (others : ∀ kept ∈ all, kept.stream ≠ stream) :
    (uploadsConn config C γ bodies c).own (tcpConn GF c) seen octets heard ∗
        ownStreams config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c heard streams
          all ⊢
      ownClear config C γ bodies c seen octets streams all stream := by
  iintro ⟨Hc, Hstreams⟩
  unfold ownClear
  iexists H2.without heard stream
  rw [uploadsConn_own, uploadsConn_own]
  ihave Hc := uploadConn_forget config.words H2.hpack C γ bodies (tcpConn GF c) seen octets heard
    (H2.without heard stream) (fun _ mem => (H2.mem_without.1 mem).1) $$ Hc
  iframe Hc
  isplitl
  · have forget : _ ⊢ ownStreams config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c
        (H2.without heard stream) streams all :=
      ownStreams_forget config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c stream
        streams all others
    iapply forget $$ Hstreams
  · ipureintro; exact clear_without seen heard stream

/-- The server keeps the stream, and no handler has the request on it, or the response has begun. -/
theorem ownClear_found {seen : H2.Reading H2.hpack.Table} {octets : Bytes} {streams : GoSlice}
    {serial : H2.Serial H2.hpack.Table} {front back : List H2.Kept} {st : Loc} {v : h2Stream}
    {kept : H2.Kept} {heard : List (Nat × Except Refusal Wandler.Request)}
    (agrees : serial.Agrees seen.state) (isAt : serial.streams = front ++ kept :: back)
    (keeps : KeepsStream v kept) (notHandling : ∀ request, kept.progress ≠ .handling request) :
    (uploadsConn config C γ bodies c).own (tcpConn GF c) seen octets heard ∗ st ↦ v ∗
        ownProgress config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c heard v kept
          kept.progress ∗
        ownOthers config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c heard streams st
          front back ⊢
      ownClear config C γ bodies c seen octets streams serial.streams kept.stream := by
  have distinct := others_of_nodup (by have := agrees.nodup; rwa [isAt] at this)
  have progress := (agrees.at isAt).progress
  have begun (is : seen.state.server.responses kept.stream ≠ .none) :
      (uploadsConn config C γ bodies c).own (tcpConn GF c) seen octets heard ∗ st ↦ v ∗
          ownProgress config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c heard v kept
            kept.progress ∗
          ownOthers config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c heard streams st
            front back ⊢
        ownClear config C γ bodies c seen octets streams serial.streams kept.stream := by
    iintro ⟨Hc, Hst, Hprogress, Hothers⟩
    unfold ownClear
    iexists heard
    iframe Hc
    isplitl
    · rw [isAt]
      iapply ownOthers_put config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c
      iframe Hothers
      iapply ownKept_intro config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c keeps
      iframe
    · ipureintro; exact fun _ => .inl is
  have forget (same : ownProgress config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c
        heard v kept kept.progress ⊢
      ownProgress config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c
        (H2.without heard kept.stream) v kept kept.progress) :
      (uploadsConn config C γ bodies c).own (tcpConn GF c) seen octets heard ∗ st ↦ v ∗
          ownProgress config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c heard v kept
            kept.progress ∗
          ownOthers config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c heard streams st
            front back ⊢
        ownClear config C γ bodies c seen octets streams serial.streams kept.stream := by
    iintro ⟨Hc, Hst, Hprogress, Hothers⟩
    unfold ownClear
    iexists H2.without heard kept.stream
    rw [uploadsConn_own, uploadsConn_own]
    ihave Hc := uploadConn_forget config.words H2.hpack C γ bodies (tcpConn GF c) seen octets heard
      (H2.without heard kept.stream) (fun _ mem => (H2.mem_without.1 mem).1) $$ Hc
    iframe Hc
    isplitl
    · rw [isAt]
      iapply ownOthers_put config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c
      have others : _ ⊢ ownOthers config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c
          (H2.without heard kept.stream) streams st front back :=
        ownOthers_forget config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c kept.stream
          streams st front back distinct
      ihave Hothers := others $$ Hothers
      iframe Hothers
      iapply ownKept_intro config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c keeps
      iframe Hst
      iapply same $$ Hprogress
    · ipureintro; exact clear_without seen heard kept.stream
  generalize isProgress : kept.progress = now at progress begun forget ⊢
  cases now with
  | receiving => exact forget .rfl
  | discarding => exact forget .rfl
  | handling request => exact absurd isProgress (notHandling request)
  | arrived =>
    unfold ownProgress
    iintro ⟨-, -, %none, -⟩
    exact none.elim
  | answered =>
    unfold ownProgress
    iintro ⟨-, -, %none, -⟩
    exact none.elim
  | streaming =>
    obtain ⟨-, -, _, _, is, -⟩ := progress
    exact begun (by rw [is]; nofun)
  | sending =>
    obtain ⟨-, -, -, _, _, is, -⟩ := progress
    exact begun (by rw [is]; nofun)

omit package_sem in
/-- The server has heard of the whole request on the stream. -/
theorem ownClear_real {seen : H2.Reading H2.hpack.Table} {octets : Bytes} {streams : GoSlice}
    {all : List H2.Kept} {stream : Nat} {heard : List (Nat × Except Refusal Wandler.Request)}
    {request : Wandler.Request} (mem : (stream, .ok request) ∈ heard) (isReal : ¬ request.IsStandIn) :
    (uploadsConn config C γ bodies c).own (tcpConn GF c) seen octets heard ∗
        ownStreams config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c heard streams
          all ⊢
      ownClear config C γ bodies c seen octets streams all stream := by
  iintro ⟨Hc, Hstreams⟩
  unfold ownClear
  iexists heard
  iframe Hc Hstreams
  ipureintro; exact fun _ => .inr ⟨request, mem, isReal⟩

omit package_sem in
/-- A handler that has not returned has the request on the stream, or none has. -/
theorem ownProgress_active {heard : List (Nat × Except Refusal Wandler.Request)} {v : h2Stream}
    {kept : H2.Kept} :
    ownProgress config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c heard v kept
        kept.progress ⊢
      ownProgress config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c heard v kept
        kept.progress ∗
      (⌜v.progress' ≠ W64 4 ∧ ∀ request, kept.progress ≠ .handling request⌝ ∨
        ∃ (share : Qp) (request : Wandler.Request), ⌜v.progress' = W64 4⌝ ∗
          isHanded v.job' share request ∗
          (⌜kept.progress = .handling request ∧ (kept.stream, .ok request) ∈ heard⌝ ∨
            ⌜∀ request, kept.progress ≠ .handling request⌝ ∗ maySendParts bodies request)) := by
  generalize kept.progress = now
  cases now with
  | arrived => unfold ownProgress; iintro %none; exact none.elim
  | answered => unfold ownProgress; iintro %none; exact none.elim
  | receiving =>
    unfold ownProgress
    iintro ⟨%is, H⟩
    isplitl
    · isplitr
      · ipureintro; exact is
      · iexact H
    · ileft; ipureintro; exact ⟨by rw [is.1]; decide, nofun⟩
  | sending =>
    unfold ownProgress
    iintro ⟨%is, H⟩
    isplitl
    · isplitr
      · ipureintro; exact is
      · iexact H
    · ileft; ipureintro; exact ⟨by rw [is.1]; decide, nofun⟩
  | discarding =>
    unfold ownProgress
    iintro %is
    isplitr
    · ipureintro; exact is
    · ileft; ipureintro; exact ⟨by rw [is]; split <;> decide, nofun⟩
  | handling request =>
    unfold ownProgress
    iintro ⟨%is, ⟨%share, #Hhanded⟩, Hturn⟩
    isplitl
    · isplitr
      · ipureintro; exact is
      isplitr
      · iexists share; iexact Hhanded
      · iexact Hturn
    · iright
      iexists share, request
      iframe Hhanded
      isplitr
      · ipureintro; exact is.1
      ileft; ipureintro; exact ⟨rfl, is.2.2.1⟩
  | streaming request soFar rest =>
    unfold ownProgress
    iintro ⟨%is, ⟨%share, #Hhanded⟩, #Hparts, Hturn⟩
    isplitl
    · isplitr
      · ipureintro; exact is
      isplitr
      · iexists share; iexact Hhanded
      isplitr
      · iexact Hparts
      · iexact Hturn
    · iright
      iexists share, request
      iframe Hhanded
      isplitr
      · ipureintro; exact is.1
      iright
      isplitr
      · ipureintro; nofun
      · rw [show maySendParts bodies request = (uploadsConn config C γ bodies c).parts
          ⟨tcpConn GF c, kept.stream⟩ request from rfl]
        iexact Hparts

/-- The connection, before a frame on `stream` that is about a body that a handler reads. The stream is at
`st`, and the body has its place among the others (`ownBodies`). -/
def ownArriving (seen : H2.Reading H2.hpack.Table) (octets : Bytes) (streams : GoSlice)
    (all : List H2.Kept) (stream : Nat) (st : Loc) : IProp GF :=
  iprop(∃ (heard : List (Nat × Except Refusal Wandler.Request)) (v : h2Stream) (kept : H2.Kept)
      (front back : List H2.Kept) (e : UploadEntry) (at' : Loc) (b : h2Body)
      (arrived got content : Bytes) (share : Qp),
    ⌜Arrives config heard v kept e at' b arrived got content ∧ all = front ++ kept :: back ∧
      kept.stream = stream⌝ ∗
    isUploadBody bodies at' e ∗ isHanded v.job' share (e.standIn at') ∗
    structFieldRef h2Job go!"body" v.job' ↦□ at' ∗
    ownTurn v.job' .whole ∗ (uploadsConn config C γ bodies c).own (tcpConn GF c) seen octets heard ∗
    st ↦ v ∗ ownOthers config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c heard
      streams st front back ∗
    at' ↦ b ∗ b.content' ↦* content ∗ ownSliceCap w8 b.content' (DFrac.own 1) ∗
    uploadHalf e false arrived ∗ ghostVar e.got (1 : Qp).half got ∗
    (ownBody config.words C γ (tcpConn GF c) at' e -∗
      ownBodies config.words C γ bodies (tcpConn GF c)))

/-- `receive` for a link whose handlers are `UploadHandler`s. -/
theorem isReceive_uploads [Fractional R] (h whole : GoInterfaceOk) (mu : internal.sync.LockNames)
    (l s conn p reader jobs ended : Loc) (longest maxBlock : Nat) :
    (uploadsConn config C γ bodies c).inv ∗
        isHandle R (uploadParts C γ bodies) (uploadsConn config C γ bodies c).parts c whole l ∗
        isLink config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c R total mu l s conn p
          reader jobs ended longest ∗
        isHandleArriving bodies R h l ∗
        structFieldRef h2Link go!"uploads" l ↦□ interface.ok h ⊢
      isReceive config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c R total whole p l
        jobs maxBlock := by
  unfold isReceive
  iintro ⟨#Hinv, #Hhandle, #Hlink, #Harriving, #Huploads⟩ !> %streams %f %piece %seen %octets %rest
    %heard %serial %Φ !> ⟨%facts, Hc, Hp, Hstreams, Hf, Hjobs, Hbodies⟩ HΦ
  obtain ⟨fits, next, agrees⟩ := facts
  ihave #Hfields :
    (isLink config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c R total mu
      l s conn p reader jobs ended longest : IProp GF) $$ []
  · iexact Hlink
  iunfold isLink at Hfields
  iNamed Hfields
  iunfold h2.ownFrame at Hf
  icases Hf with ⟨%settings, %isFrame, Hs⟩
  wp_method_call; wp_call; wp_auto
  -- Whether the frame can be about a body.
  have kinds : (∃ stream, (H2.Step.piece piece rest).fills = some stream ∧ stream < 2 ^ 31 ∧
        f.Stream' = W64 (stream : Int) ∧ (f.Type' = W64 1 ∨ f.Type' = W64 0)) ∨
      ((H2.Step.piece piece rest).fills = none ∧ f.Type' ≠ W64 1 ∧ f.Type' ≠ W64 0) := by
    subst isFrame
    cases piece with
    | block stream endStream block => exact .inl ⟨stream, rfl, fits.2.1, rfl, .inl rfl⟩
    | frame frame =>
      have proper := H2.nextStep_proper next
      cases frame with
      | headers => exact proper.elim
      | continuation => exact proper.elim
      | data stream endStream data padding => exact .inl ⟨stream, rfl, fits.2.1, rfl, .inr rfl⟩
      | unknown type id payload =>
        obtain ⟨large, small, -⟩ := fits
        have isType : ((h2.pieceFrame (.frame (.unknown type id payload))).toGo settings).Type' =
          W64 (type : Int) := rfl
        rw [isType]
        exact .inr ⟨rfl, by word, by word⟩
      | _ => exact .inr ⟨rfl, show W64 _ ≠ W64 1 by decide, show W64 _ ≠ W64 0 by decide⟩
  ihave Hf : (h2.ownFrame (DFrac.own 1) f (h2.pieceFrame piece) : IProp GF) $$ [Hs]
  · unfold h2.ownFrame
    iexists settings
    iframe Hs
    ipureintro; exact isFrame
  have isJobs : ownJobs (uploadsConn config C γ bodies c).body R total jobs =
    ownJobs (isBodyOf bodies) R total jobs := rfl
  have isHeld : (uploadsConn config C γ bodies c).held =
    ownBodies config.words C γ bodies (tcpConn GF c) := rfl
  rcases kinds with ⟨stream, fills, small, isStream, isKind⟩ | ⟨noFills, notHeaders, notData⟩
  case inr =>
    rw [decide_false_of notHeaders]
    wp_auto
    rw [decide_false_of notData]
    wp_auto
    wp_apply wp_h2Conn_receive config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c R
      total whole p l jobs streams f piece fits heard next
      (fun stream is => by rw [noFills] at is; cases is) agrees
      $$ [$Hinv $Hhandle $jobs $Hc $Hp $Hstreams $Hf $Hjobs] as %ok ⟨Hjobs, Hafter⟩
    iapply HΦ
    iframe
  rw [isJobs, isHeld]
  wp_bind (If (Val _) _ (Val #false))
  iapply wp_wand (Φ := fun answer => iprop(⌜answer = #false⌝ ∗ f_ptr ↦ f)) $$ [f]
  · rcases isKind with isHeaders | isData
    · rw [decide_true_of isHeaders]
      wp_auto
      iframe f
      ipureintro; rfl
    · rw [decide_false_of (by rw [isData]; decide)]
      wp_auto
      rw [decide_true_of isData]
      iframe f
      ipureintro; rfl
  iintro %answer ⟨%isAnswer, f⟩
  subst isAnswer
  wp_auto
  iunfold ownConn at Hp
  icases Hp with ⟨%pv, Hp, %same, Hdecoder, Hdates⟩
  obtain rfl := same.streams
  wp_apply wp_h2Conn_find config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c p pv
    f.Stream' serial.streams heard $$ [$Hp $Hstreams] as %st ⟨Hp, Hfound⟩
  have isNumber : uint.nat f.Stream' = stream := by rw [isStream]; word
  rw [isNumber]
  ihave Hp : (ownConn config c p pv.streams' serial : IProp GF) $$ [Hp Hdecoder Hdates]
  · unfold ownConn
    iexists pv
    iframe
    ipureintro; exact same
  wp_bind (If (If (If (Val _) _ (Val #false)) _ (Val #false)) _ (Val #false))
  iapply wp_wand (Φ := fun answer => iprop(∃ reads : Bool, ⌜answer = #reads⌝ ∗ st_ptr ↦ st ∗
      ownJobs (isBodyOf bodies) R total jobs ∗
      if reads then
        ownArriving config C γ bodies c seen octets pv.streams' serial.streams stream st
      else ownBodies config.words C γ bodies (tcpConn GF c) ∗
        ownClear config C γ bodies c seen octets pv.streams' serial.streams stream))
    $$ [st Hc Hfound Hjobs Hbodies]
  · icases Hfound with (⟨%is, Hstreams⟩ | ⟨%front, %kept, %back, %is, Hst, Hothers⟩)
    · rw [is.1, decide_true_of rfl]
      wp_auto
      iexists false
      simp only [Bool.false_eq_true, ↓reduceIte]
      iframe st Hjobs Hbodies
      iapply ownClear_absent config C γ bodies c is.2 $$ [$Hc $Hstreams]
    obtain ⟨notNull, isAt, rfl⟩ := is
    rw [decide_false_of notNull]
    iunfold ownKept at Hst
    icases Hst with ⟨%v, Hst, %keeps, Hprogress⟩
    icases ownProgress_active config C γ bodies c $$ Hprogress with
      ⟨Hprogress, (%notActive | ⟨%share, %request, %isActive, #Hhanded, Hhow⟩)⟩
    · wp_auto
      rw [decide_false_of notActive.1]
      wp_auto
      iexists false
      simp only [Bool.false_eq_true, ↓reduceIte]
      iframe st Hjobs Hbodies
      iapply ownClear_found config C γ bodies c agrees isAt keeps notActive.2
      iframe
    icases ownJobs_known R total (isBodyOf bodies) jobs v.job' share request $$ Hjobs Hhanded
      with ⟨Hjobs, #Hof⟩
    iunfold isJobOf at Hof
    icases Hof with ⟨-, %at', #Hat, #Hbody⟩
    wp_auto
    rw [decide_true_of isActive]
    wp_auto
    iunfold isBodyOf at Hbody
    icases Hbody with (%isNull | ⟨%e, %isBody, #Hentry⟩)
    · -- The request was whole when its handler was called.
      rw [isNull.1, decide_true_of rfl]
      wp_auto
      iexists false
      simp only [Bool.false_eq_true, ↓reduceIte]
      iframe st Hjobs Hbodies
      icases Hhow with (%isHandling | ⟨%notHandling, -⟩)
      · iapply ownClear_real config C γ bodies c isHandling.2 isNull.2
        iframe Hc
        rw [isAt]
        iapply ownOthers_put config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c
        iframe Hothers
        iapply ownKept_intro config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c keeps
        iframe
      · iapply ownClear_found config C γ bodies c agrees isAt keeps notHandling
        iframe
    obtain ⟨notNull', isRequest⟩ := isBody
    subst isRequest
    rw [decide_false_of notNull']
    icases ownBodies_open config.words C γ bodies (tcpConn GF c) at' e $$ Hbodies Hentry
      with ⟨Hbody, Hclose⟩
    iunfold ownBody at Hbody
    icases Hbody with ⟨%b, %whole, %arrived, %got, %content, Hbody⟩
    iNamed Hbody
    wp_auto
    by_cases isOpen : b.state' = W64 0
    · -- More of the body is to arrive.
      rw [decide_true_of isOpen]
      obtain rfl := Hright.arriving isOpen
      iexists true
      simp only [↓reduceIte]
      iframe st Hjobs
      icases Hhow with (%isHandling | ⟨-, #Hparts⟩)
      · rw [isHandling.1]
        iunfold ownProgress at Hprogress
        icases Hprogress with ⟨%known, -, Hturn⟩
        unfold ownArriving
        iexists heard, v, kept, front, back, e, at', b, arrived, got, content, share
        iframe Hentry Hhanded Hat Hturn Hc Hst Hothers Hbody Hcontent Hcap Hhalf Hgot Hclose
        ipureintro
        exact ⟨⟨keeps, isActive, isHandling.1, known.2.1, known.2.2.1, known.2.2.2, isOpen, Hright⟩,
          isAt, rfl⟩
      · -- A handler sends no part of its response before it has read the whole body.
        iunfold maySendParts at Hparts
        iexfalso
        icases Hparts with (%isReal | ⟨%loc, %e', %same, #Hentry', #Hended⟩)
        · exact absurd (H2.standIn_isStandIn _ _ _) isReal
        · obtain ⟨-, -, tag⟩ := H2.standIn_inj same
          obtain rfl := locTag_inj tag
          icases isUploadBody_agree bodies at' e e' $$ Hentry Hentry' with %same
          subst same
          iapply uploadHalf_ended e arrived $$ Hhalf Hended
    rw [decide_false_of isOpen]
    iexists false
    simp only [Bool.false_eq_true, ↓reduceIte]
    iframe st Hjobs
    icases Hhow with (%isHandling | ⟨%notHandling, -⟩)
    · obtain ⟨isHandling, mem⟩ := isHandling
      ihave %sameStream := uploadConn_stream config C γ bodies c seen octets heard kept.stream at' e
        mem $$ Hc
      rcases Hright.state with isNow | isCut | isOver
      · exact absurd isNow isOpen
      · -- The server has taken the request back only if it has forgotten the stand-in.
        icases Htaken with (%other | Htaken)
        · exact absurd isCut other
        iexfalso
        iapply uploadConn_cut config C γ bodies c seen octets heard kept.stream at' e whole arrived mem
        iframe Hc Hentry Hhalf Htaken
      · obtain rfl := Hright.complete isOver
        rw [uploadsConn_own]
        rw [← sameStream] at mem
        ihave Hafter := uploadConn_hearWhole config.words H2.hpack C γ bodies (tcpConn GF c) seen
          octets heard at' e arrived mem $$ [$Hc $Hentry $Hhalf]
        icases Hafter with ⟨Hc, Hhalf, %isReal⟩
        rw [← uploadsConn_own]
        ihave Hbodies := Hclose $$ [Hbody Hcontent Hcap Hhalf Hgot]
        · iapply ownBody_whole config.words C γ (tcpConn GF c) Hright isOver
          iframe Hbody Hcontent Hcap Hhalf Hgot
          icases Hwhole with (%other | #Hwhole)
          · exact absurd isOver other
          · iexact Hwhole
        iframe Hbodies
        rw [← sameStream]
        iapply ownClear_real config C γ bodies c (List.mem_cons_self) isReal
        iframe Hc
        rw [isAt]
        iapply ownOthers_put config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c
          _ pv.streams' st front back kept
        isplitl [Hothers]
        · iapply ownOthers_mono config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c
            (fun _ old => List.mem_cons_of_mem _ old)
          iexact Hothers
        iapply ownKept_same config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c st kept
          (fun _ old _ => List.mem_cons_of_mem _ old)
        iapply ownKept_intro config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c keeps
        iframe Hst Hprogress
    · ihave Hbodies := Hclose $$ [Hbody Hcontent Hcap Hhalf Hgot Htaken]
      · unfold ownBody
        iexists b, whole, arrived, got, content
        iframe Hbody Hcontent Hcap Hhalf Hgot Hwhole Htaken
        ipureintro; exact Hright
      iframe Hbodies
      iapply ownClear_found config C γ bodies c agrees isAt keeps notHandling
      iframe
  iintro %answer ⟨%reads, %isAnswer, st, Hjobs, Hafter⟩
  subst isAnswer
  cases reads with
  | true =>
    wp_auto
    simp only [↓reduceIte]
    iunfold ownArriving at Hafter
    icases Hafter with ⟨%heard', %v, %kept, %front, %back, %e, %at', %b, %arrived, %got, %content,
      %share, %known, #Hentry, #Hhanded, #Hat, Hturn, Hc, Hst, Hothers, Hbody, Hcontent, Hcap, Hhalf,
      Hgot, Hclose⟩
    obtain ⟨arrives, isAt, rfl⟩ := known
    have started : serial.started = true := agrees.isStarted (kept := kept) (by rw [isAt]; simp)
    wp_auto
    subst isFrame
    cases piece with
    | block stream endStream block =>
      obtain rfl : stream = kept.stream := Option.some.inj fills
      wp_apply wp_h2Link_receiveTrailers config C γ bodies c R total mu l s conn p reader jobs ended st
        at' longest maxBlock v b kept e arrived got content share pv.streams' settings endStream block
        heard' arrives next agrees started isAt
        $$ [$Hinv $Hlink $Hentry $Hhanded $Hturn $Hc $Hp $Hst $Hothers $Hbody $Hcontent $Hcap $Hhalf
          $Hgot] as %ok ⟨Hbody, Hafter⟩
      iapply HΦ
      iframe Hjobs Hafter
      iapply Hclose $$ Hbody
    | frame frame =>
      cases frame with
      | data stream endStream data padding =>
        obtain rfl : stream = kept.stream := Option.some.inj fills
        rw [show h2.pieceFrame (.frame (.data kept.stream endStream data padding)) =
          .data kept.stream endStream data padding from rfl]
        wp_apply wp_h2Link_receiveContent config C γ bodies c R total mu l s conn p reader jobs ended st
          at' longest maxBlock v b kept e arrived got content share pv.streams' settings endStream data
          padding ⟨fits.2.1, fits.2.2⟩ heard' arrives next agrees started isAt
          $$ [$Hinv $Hlink $Hentry $Hhanded $Hturn $Hc $Hp $Hst $Hothers $Hbody $Hcontent $Hcap $Hhalf
            $Hgot] as %ok ⟨Hbody, Hafter⟩
        iapply HΦ
        iframe Hjobs Hafter
        iapply Hclose $$ Hbody
      | _ => cases fills
  | false =>
    wp_auto
    simp only [Bool.false_eq_true, ↓reduceIte]
    icases Hafter with ⟨Hbodies, Hclear⟩
    iunfold ownClear at Hclear
    icases Hclear with ⟨%heard', Hc, Hstreams, %clear⟩
    rw [← isJobs]
    wp_apply wp_h2Conn_receive config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c R
      total whole p l jobs pv.streams' f piece fits heard' next
      (fun other is => by rw [fills] at is; cases is; exact clear) agrees
      $$ [$Hinv $Hhandle $jobs $Hc $Hp $Hstreams $Hf $Hjobs] as %ok ⟨Hjobs, Hafter⟩
    rw [isJobs]
    cases ok with
    | false =>
      wp_auto
      iapply HΦ $$ %false
      iframe Hjobs Hbodies
      simp only [Bool.false_eq_true, ↓reduceIte]
      itrivial
    | true =>
    simp only [↓reduceIte]
    iunfold ownServed at Hafter
    icases Hafter with ⟨%streams, %heard'', %all, Hserial, Hstreams⟩
    iunfold ownSerial at Hserial
    icases Hserial with ⟨%seen', %serial', Hc, Hp, %agrees', %isNext, %isAll⟩
    iunfold ownConn at Hp
    icases Hp with ⟨%pv', Hp, %same', Hdecoder, Hdates⟩
    obtain rfl := same'.streams
    subst isAll
    wp_auto
    wp_apply wp_h2Conn_find config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c p pv'
      f.Stream' serial'.streams heard'' $$ [$Hp $Hstreams] as %st' ⟨Hp, Hfound⟩
    ihave Hserial := ownSerial_intro config (uploadParts C γ bodies) (uploadsConn config C γ bodies c)
      c (p := p) (octets := rest) (heard := heard'') same' agrees' isNext rfl
      $$ [Hc Hp Hdecoder Hdates]
    · iframe
    icases Hfound with (⟨%is, Hstreams⟩ | ⟨%front, %kept, %back, %is, Hst, Hothers⟩)
    · rw [is.1, decide_true_of rfl]
      wp_auto
      iapply HΦ $$ %true
      iframe Hjobs Hbodies
      simp only [↓reduceIte]
      unfold ownServed
      iexists pv'.streams', heard'', serial'.streams
      iframe Hserial Hstreams
    obtain ⟨notNull, isAt, -⟩ := is
    rw [decide_false_of notNull, isAt]
    iunfold ownKept at Hst
    icases Hst with ⟨%v, Hst, %keeps, Hprogress⟩
    wp_auto
    by_cases isReceiving : v.progress' = W64 0
    · -- The header section of a request has arrived, and its content has not.
      rw [decide_true_of isReceiving]
      ihave %found := ownProgress_receiving config (uploadParts C γ bodies)
        (uploadsConn config C γ bodies c) c heard'' v kept isReceiving $$ Hprogress
      obtain ⟨fields, content, isProgress⟩ := found
      wp_auto
      wp_apply wp_h2Link_begin config C γ bodies c R total h mu l s conn p reader jobs ended st' longest
        v kept keeps fields content isProgress pv'.streams' rest heard'' front back
        $$ [$Hinv $Hlink $Harriving $Huploads $Hserial $Hst $Hprogress $Hothers $Hjobs $Hbodies]
        as %ok ⟨Hjobs, Hbodies, Hafter⟩
      iapply HΦ
      iframe
    rw [decide_false_of isReceiving]
    wp_auto
    iapply HΦ $$ %true
    iframe Hjobs Hbodies
    simp only [↓reduceIte]
    iapply ownServed_put config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c p st' rest
      pv'.streams' heard'' front back kept
    iframe Hserial Hothers
    iapply ownKept_intro config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c keeps
    iframe

end github_com.iasakura.wandler

end proof

end Perennial
