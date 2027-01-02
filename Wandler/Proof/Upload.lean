/-
The methods of `Upload` (`upload.go`): `Read`, which the handler calls, and `drop`, which the server
calls after it.

`uploadReading`, `uploadTaken` and `uploadLost` are what the server chooses for `canRead`
(`Wandler/Spec/Uploads.lean`).
-/
module

public import Wandler.Http.UploadsLoop
public import Wandler.Proof.UploadConn
public import Wandler.Proof.UploadReader
public import Wandler.Proof.Serve
public import Wandler.Spec.Uploads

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

namespace github_com.iasakura.wandler

/-! ## Flush, when more is known than its caller says -/

omit [HasExt tcpExt] package_sem in
/-- What `Flush` needs may be there for some `x`, together with other things. -/
theorem canFlush_some {X : Type} (known : X → Prop) (rest : X → IProp GF)
    (progress : ReqId → Wandler.Request → Response → Bool → IProp GF) (i : ReqId)
    (r : Wandler.Request) (taken : X → Option Response → IProp GF) (gone lost : IProp GF) (w : Loc)
    (less : gone ⊢ lost) :
    (□ ∀ x, ⌜known x⌝ -∗ canFlush progress i r (taken x) gone w) ⊢
      canFlush progress i r (fun t => iprop(∃ x, ⌜known x⌝ ∗ rest x ∗ taken x t)) lost w := by
  iintro #Hall
  unfold canFlush
  iintro !> %response %flushed %ended %Φ !> ⟨Hw, %valid, Hprogress⟩ HΦ
  have move (flushed : Bool) :
      ownStreamWriter (fun t => iprop(∃ x, ⌜known x⌝ ∗ rest x ∗ taken x t)) flushed w response ⊣⊢
        ∃ x, ⌜known x⌝ ∗ rest x ∗ ownStreamWriter (taken x) flushed w response := by
    unfold ownStreamWriter
    constructor
    · iintro ⟨%before, %rest, %whole, Hw, Htaken⟩
      cases flushed with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        icases Htaken with ⟨%none, %x, %hx, Hrest, Htaken⟩
        iexists x
        iframe Hrest
        isplitr
        · ipureintro; exact hx
        iexists before, rest
        iframe
        ipureintro; exact ⟨whole, none⟩
      | true =>
        simp only [↓reduceIte]
        icases Htaken with ⟨%x, %hx, Hrest, Htaken⟩
        iexists x
        iframe Hrest
        isplitr
        · ipureintro; exact hx
        iexists before, rest
        iframe
        ipureintro; exact whole
    · iintro ⟨%x, %hx, Hrest, ⟨%before, %rest, %whole, Hw, Htaken⟩⟩
      iexists before, rest
      iframe Hw
      isplitr
      · ipureintro; exact whole
      cases flushed with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        icases Htaken with ⟨%none, Htaken⟩
        isplitr
        · ipureintro; exact none
        iexists x
        iframe
        ipureintro; exact hx
      | true =>
        simp only [↓reduceIte]
        iexists x
        iframe
        ipureintro; exact hx
  icases (move flushed).1 $$ Hw with ⟨%x, %hx, Hrest, Hw⟩
  ihave #Hflush := Hall $$ %x %hx
  wp_apply Hflush $$ [$Hw $Hprogress] as %ok Hafter
  · ipureintro; exact valid
  iapply HΦ
  cases ok with
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; iapply less $$ Hafter
  | true =>
    simp only [↓reduceIte]
    icases Hafter with ⟨Hw, Hprogress⟩
    iframe Hprogress
    iapply (move true).2
    iexists x
    iframe
    ipureintro; exact hx

section upload
variable (config : Config) (C : UploadContract GF) (γ : GName)

/-- The connection with the number `c`. `buf` follows the `n` requests that were answered. -/
def onLine (c : w64) (buf : Bytes) (n : Nat) (told : Bool) : IProp GF :=
  iprop(∃ rs ss : Bytes, ownUpload config.words γ (tcpConn GF c) rs ss ∗
    pending config.words C.toStream (tcpConn GF c) buf n ∗
    ⌜Spoken config.words rs buf ss n told⌝)

theorem wp_Read_onLine (c max : w64) (buf : Bytes) (n : Nat) (told : Bool)
    (more : Wandler.parseRequest config.words buf = .more) :
    {{ uploadInvAt config.words γ C ∗ onLine config C γ c buf n told }}
      (App (App (Val (@! tcp.Read)) (Val #c)) (Val #max))
    {{ (d : GoString) (ok : Bool), RET (PairV #d #ok);
        if ok then onLine config C γ c (buf ++ d) n told else onLine config C γ c buf n told }} := by
  iintro %Φ ⟨#Hinv, Hline⟩ HΦ
  unfold onLine
  icases Hline with ⟨%rs, %ss, Hc, Hpending, %Hspoken⟩
  have read := (Http1Conn.ofUpload config.words C γ).wp_Read c max rs ss
  rw [Http1Conn.ofUpload_inv] at read
  simp only [Http1Conn.ofUpload_own] at read
  wp_apply read $$ [$Hinv $Hc] as %d %ok H
  iapply HΦ
  cases ok with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    iexists rs, ss
    iframe
    ipureintro; exact Hspoken
  | true =>
    simp only [↓reduceIte]
    icases H with ⟨Hc, Hgiven⟩
    obtain ⟨Hlen, Hnew⟩ := Hspoken.left.newRequests more d
    iexists rs ++ d, ss
    rw [Hnew, Hlen]
    unfold pending
    iframe Hc Hgiven
    ipureintro; exact Hspoken.recv d

/-- The client is told to go on, if it may wait for that, and then more bytes are awaited. -/
theorem wp_Upload_receive (u reader w target : Loc) (c seconds : w64) (buf : Bytes) (n : Nat)
    (told waits : Bool) (more : Wandler.parseRequest config.words buf = .more)
    (may : waits = true → told = false ∧ Wandler.expectsContinue config.words buf = true) :
    {{ uploadInvAt config.words γ C ∗
        u ↦ Upload.mk c reader seconds config.MaxBody' waits (W64 0) w target ∗
        onLine config C γ c buf n told }}
      (App (Val (u @!! go.GoType.PointerType Upload.ty @!! go!"receive")) (Val #()))
    {{ (d : GoString) (ok : Bool), RET (PairV #d #ok);
        if ok then u ↦ Upload.mk c reader seconds config.MaxBody' false (W64 0) w target ∗
            ∃ told, onLine config C γ c (buf ++ d) n told
          else ∃ waits, u ↦ Upload.mk c reader seconds config.MaxBody' waits (W64 0) w target }} := by
  wp_start as ⟨#Hinv, Hu, Hline⟩
  unfold uploadSize
  wp_auto
  cases waits with
  | false =>
    wp_auto
    wp_apply wp_SetReadDeadline
    wp_apply wp_Read_onLine config C γ _ _ _ _ _ more $$ [$Hinv $Hline] as %d %ok Hline
    iapply HΦ
    cases ok with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; iexists false; iexact Hu
    | true => simp only [↓reduceIte]; iframe Hu; iexists told; iexact Hline
  | true =>
    obtain ⟨rfl, expects⟩ := may rfl
    wp_auto
    rw [show continueResponse = #(Wandler.continueResponse : GoString) by
      unfold continueResponse; congr 1]
    iunfold onLine at Hline
    icases Hline with ⟨%rs, %ss, Hc, Hpending, %Hspoken⟩
    wp_apply wp_upload_Write_continue config.words C γ c rs buf ss n Hspoken.sent expects
      $$ [$Hinv $Hc] as %ok Hc
    cases ok with
    | false =>
      wp_auto
      iapply HΦ $$ %(go!"") %false
      simp only [Bool.false_eq_true, ↓reduceIte]
      iexists false; iexact Hu
    | true =>
      simp only [↓reduceIte]
      wp_auto
      ihave Hline : iprop(onLine config C γ c buf n true) $$ [Hc Hpending]
      · unfold onLine
        iexists rs, _
        iframe
        ipureintro; exact Hspoken.tell expects
      wp_apply wp_SetReadDeadline
      wp_apply wp_Read_onLine config C γ _ _ _ _ _ more $$ [$Hinv $Hline] as %d %ok Hline
      iapply HΦ
      cases ok with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; iexists false; iexact Hu
      | true => simp only [↓reduceIte]; iframe Hu; iexists true; iexact Hline

/-! ## What the handler gets

These are about the request `n` of the connection `c`. Its head is that of `r`, and `u` is the
`Upload` and `w` the writer that the handler gets. `st` sends parts of the response, and `target` is
`st` if this is allowed. -/

variable (u reader w st dates target : Loc) (c seconds : w64) (n : Nat) (r : Wandler.Request)
  (closing : Bool)

/-- The handler has read `got` of the body, and the end has not been read. -/
def uploadReading (got : Bytes) : IProp GF :=
  iprop(∃ (buf : Bytes) (told waits : Bool),
    u ↦ Upload.mk c reader seconds config.MaxBody' waits (W64 0) w target ∗
    inParts config reader null buf r got ∗ onLine config C γ c buf n told ∗
    structFieldRef ResponseWriter go!"stream" w ↦ null ∗
    ownResponseStream st dates closing false false ∗
    ⌜waits = true → told = false ∧ r.expectsContinue = true⌝)

/-- What the server knows when the whole request has arrived: the bytes of the connection, and those
that follow the request. -/
structure Whole where
  rs : Bytes
  buf : Bytes
  ss : Bytes
  rest : Bytes
  told : Bool

/-- `got` is the whole body of the request. -/
def Whole.Is (x : Whole) (got : Bytes) : Prop :=
  Spoken config.words x.rs x.buf x.ss n x.told ∧
    Wandler.parseRequest config.words x.buf = .done { r with body := got } x.rest

/-- The handler has read the whole body, `got`. `taken` is what `Flush` has taken of the response. -/
def uploadTaken (got : Bytes) (taken : Option Response) : IProp GF :=
  iprop(∃ x : Whole, ⌜x.Is config n r got⌝ ∗
    ((∃ waits, u ↦ Upload.mk c reader seconds config.MaxBody' waits (W64 2) w target) ∗
      beforeHead config reader x.rest ∗
      pending config.words C.toStream (tcpConn GF c) x.rest (n + 1)) ∗
    streamTaken (Http1Conn.ofUpload config.words C γ) st dates c x.rs x.ss { r with body := got }
      closing taken)

/-- The rest of the request is refused because of `why`, and nothing of the response was sent. -/
def uploadRefused (why : Refusal) : IProp GF :=
  iprop(∃ (rs buf ss : Bytes) (told : Bool), ownUpload config.words γ (tcpConn GF c) rs ss ∗
    ⌜Spoken config.words rs buf ss n told ∧
      Wandler.parseRequest config.words buf = .bad why⌝)

/-- The handler is told to return: `Flush` has failed, or `Read` has. -/
def uploadLost : IProp GF :=
  iprop(ownResponseStream st dates closing true true ∨
    (ownResponseStream st dates closing false false ∗ ∃ (waits : Bool) (state : w64),
      u ↦ Upload.mk c reader seconds config.MaxBody' waits state w target ∗
      (⌜state = W64 1⌝ ∨ ∃ why, ⌜state = refusedWith why⌝ ∗ uploadRefused config γ c n why)))

theorem wp_Upload_Read (htarget : target =
      if r.method ≠ ascii "HEAD" ∧ r.proto = ascii "HTTP/1.1" then st else null)
    (notNull : st ≠ null) :
    ⊢ uploadInvAt config.words γ C -∗ isResponseStream st c dates -∗
      structFieldRef ResponseWriter go!"link" w ↦□ null -∗
      canRead C ⟨tcpConn GF c, n⟩ r
        (uploadReading config C γ u reader w st dates target c seconds n r closing)
        (uploadTaken config C γ u reader w st dates target c seconds n r closing)
        (uploadLost config γ u reader w st dates target c seconds n closing) w u := by
  iintro #Hinv #Hst #Hlink
  unfold canRead
  iintro !> %got
  wp_start as Hreading
  iapply wp_fupd
  unfold needMore complete cutOff
  wp_auto
  irename u => Hu_ptr
  ihave HI : ("Hu_ptr" ∷ u_ptr ↦ u ∗ "Hreading" ∷
      uploadReading config C γ u reader w st dates target c seconds n r closing got : IProp GF)
      $$ [Hu_ptr Hreading]
  · iframe
  wp_for HI
  iunfold uploadReading at Hreading
  icases Hreading with ⟨%buf, %told, %waits, Hu, Hparts, Hline, Hstream, Hst', %Hmay⟩
  icases inParts_head $$ Hparts with %Hhead
  wp_auto
  rw [loop_true]
  wp_auto
  wp_apply wp_requestReader_part config reader buf r got $$ Hparts as %verdict %part Hpart
  unfold partGiven
  icases Hpart with (⟨⟨%Hverdict, %Hpart⟩, Hparts⟩ | ⟨⟨%Hverdict, %Hpart, %Hmore⟩, Hparts⟩ |
    ⟨%why, %Hverdict, %Hpart, %Hbad⟩ | ⟨%rest, ⟨%Hverdict, %Hpart, %Hdone⟩, Hend⟩)
  · subst Hverdict
    rw [decide_false_of Hpart]
    wp_auto
    wp_for_post
    imodintro
    iapply HΦ
    ileft
    isplitr
    · ipureintro; exact ⟨rfl, Hpart⟩
    unfold uploadReading
    iexists buf, told, waits
    iframe
    ipureintro; exact Hmay
  · subst Hverdict Hpart
    rw [decide_true_of rfl]
    wp_auto
    wp_apply wp_Upload_receive config C γ u reader w target c seconds buf n told waits Hmore
      (fun h => ⟨(Hmay h).1, by
        obtain ⟨kind, rest, hread⟩ := Hhead
        exact hread.expects.trans (Hmay h).2⟩) $$ [$Hinv $Hu $Hline] as %data %ok Hdata
    cases ok with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      icases Hdata with ⟨%waits, Hu⟩
      wp_auto
      wp_for_post
      imodintro
      iapply HΦ
      iright; iright
      isplitr
      · ipureintro; rfl
      unfold uploadLost
      iright
      iframe Hst'
      iexists waits, W64 1
      iframe Hu
      ileft; ipureintro; rfl
    | true =>
    simp only [↓reduceIte]
    icases Hdata with ⟨Hu, ⟨%told, Hline⟩⟩
    wp_auto
    wp_apply wp_requestReader_passes config reader buf r got $$ Hparts as %passes Hparts
    cases passes with
    | true =>
      simp only [↓reduceIte]
      icases Hparts with ⟨%Hdata, Hparts⟩
      wp_auto
      wp_for_post
      imodintro
      iapply HΦ
      ileft
      isplitr
      · ipureintro; exact ⟨rfl, Hdata⟩
      unfold uploadReading
      iexists buf ++ data, told, false
      iframe
      ipureintro; intro h; cases h
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      wp_auto
      wp_apply wp_requestReader_add_parts config reader buf r got $$ Hparts as Hparts
      wp_for_post
      unfold uploadReading named
      iframe
      ipureintro; intro h; cases h
  · subst Hverdict Hpart
    rw [decide_true_of rfl]
    wp_auto
    rw [decide_false_of (refusedWith_ne_complete why)]
    wp_auto
    rw [decide_false_of (refusedWith_ne_needMore why)]
    wp_auto
    wp_for_post
    rw [decide_false_of (refusedWith_ne_complete why)]
    imodintro
    iapply HΦ
    iright; iright
    isplitr
    · ipureintro; rfl
    unfold uploadLost
    iright
    iframe Hst'
    iexists waits, refusedWith why
    iframe Hu
    iright
    iexists why
    isplitr
    · ipureintro; rfl
    unfold uploadRefused
    iunfold onLine at Hline
    icases Hline with ⟨%rs, %ss, Hc, -, %Hspoken⟩
    iexists rs, buf, ss, told
    iframe Hc
    ipureintro; exact ⟨Hspoken, Hbad⟩
  · subst Hverdict Hpart
    rw [decide_true_of rfl]
    wp_auto_lc 1
    iunfold onLine at Hline
    icases Hline with ⟨%rs, %ss, Hc, Hpending, %Hspoken⟩
    obtain ⟨Hmsg, Hnext⟩ := Hspoken.message Hdone
    have first := pending_done config.words C.toStream (tcpConn GF c) n Hdone
    rw [show C.toStream.queued = C.queued from rfl] at first
    icases first $$ Hpending with ⟨Hqueued, Hpending⟩
    imod upload_turn config.words C γ (tcpConn GF c) rs buf ss n told _ Hspoken.sent Hnext
      $$ Hinv Hc Hqueued Hlc1 with ⟨Hc, Hpre⟩
    wp_apply wp_requestReader_end config reader rest $$ Hend as Hreader
    wp_for_post
    ipersist Hstream
    imodintro
    iapply HΦ
    iright; ileft
    isplitr
    · ipureintro; exact ⟨rfl, rfl⟩
    iframe Hpre
    isplitl
    · unfold uploadTaken
      iexists ⟨rs, buf, ss, rest, told⟩
      rw [streamTaken_none, Http1Conn.ofUpload_own]
      iframe Hreader Hpending Hst' Hc
      isplitr
      · ipureintro; exact ⟨Hspoken, Hdone⟩
      iexists waits
      iexact Hu
    unfold uploadTaken
    iapply canFlush_some _ _ C.mayGive _ _ _ (ownResponseStream st dates closing true true)
    · unfold uploadLost
      iintro H
      ileft; iexact H
    iintro !> %x %hx
    obtain ⟨Hmsg, Hnext⟩ := hx.1.message hx.2
    have flush := wp_ResponseWriter_Flush (Http1Conn.ofUpload config.words C γ) st dates target w c
      x.rs x.buf x.ss n x.told { r with body := got } closing hx.1.sent Hnext Hmsg notNull htarget
    rw [Http1Conn.ofUpload_inv, show C.toStream.mayGive = C.mayGive from rfl] at flush
    iapply flush $$ Hinv Hst Hstream Hlink

end upload

end github_com.iasakura.wandler

end proof

end Perennial
