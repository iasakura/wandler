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
    icases inParts_length $$ Hparts with %Hlength
    rw [decide_false_of Hpart]
    wp_auto
    wp_for_post
    imodintro
    iapply HΦ
    ileft
    isplitr
    · ipureintro; exact ⟨rfl, Hpart, Hlength⟩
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
      icases inParts_length $$ Hparts with %Hlength
      wp_auto
      wp_for_post
      imodintro
      iapply HΦ
      ileft
      isplitr
      · ipureintro; exact ⟨rfl, Hdata, Hlength⟩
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

omit [HasExt tcpExt] in
/-- Nothing is read if the handler has read all that there is, or `Read` has failed. -/
theorem wp_Upload_drop_state (waits : Bool) (state : w64) (hs : state ≠ W64 0) :
    {{ (u ↦ Upload.mk c reader seconds config.MaxBody' waits state w target : IProp GF) }}
      (App (Val (u @!! go.GoType.PointerType Upload.ty @!! go!"drop")) (Val #()))
    {{ RET #state; True }} := by
  wp_start as Hu
  unfold needMore
  wp_auto
  rw [decide_false_of hs]
  wp_auto
  iapply HΦ; itrivial

/-- What the server knows when the handler has answered after it has read only `got`. `verdict` is
about all that has arrived of the request. -/
def uploadDropped (got : Bytes) (verdict : w64) : IProp GF :=
  iprop((⌜verdict = W64 0⌝ ∗ ∃ (rs buf ss : Bytes) (told : Bool) (now : Wandler.Request),
      ownUpload config.words γ (tcpConn GF c) rs ss ∗
      ⌜Spoken config.words rs buf ss n told ∧ Wandler.parseRequest config.words buf = .more ∧
        arriving config.words buf = some now ∧ { r with body := got }.Begins now⌝) ∨
    (∃ why, ⌜verdict = refusedWith why⌝ ∗ uploadRefused config γ c n why) ∨
    (⌜verdict = W64 2⌝ ∗ ∃ (x : Whole) (all : Bytes), ⌜x.Is config n r all ∧ got <+: all⌝ ∗
      ownUpload config.words γ (tcpConn GF c) x.rs x.ss ∗ beforeHead config reader x.rest ∗
      pending config.words C.toStream (tcpConn GF c) x.buf n))

/-- What has arrived of the body is read, and no more is awaited. -/
theorem wp_Upload_drop (got : Bytes) :
    {{ (uploadReading config C γ u reader w st dates target c seconds n r closing got : IProp GF) }}
      (App (Val (u @!! go.GoType.PointerType Upload.ty @!! go!"drop")) (Val #()))
    {{ (verdict : w64), RET #verdict; ownResponseStream st dates closing false false ∗
        uploadDropped config C γ reader c n r got verdict ∗ £ 1 }} := by
  wp_start as Hreading
  unfold needMore complete uploadReading
  icases Hreading with ⟨%buf, %told, %waits, Hu, Hparts, Hline, -, Hst', -⟩
  iunfold onLine at Hline
  icases Hline with ⟨%rs, %ss, Hc, Hpending, %Hspoken⟩
  wp_auto_lc 1
  irename u => Hu_ptr
  ihave HI : (∃ all : Bytes, "Hu_ptr" ∷ u_ptr ↦ u ∗
      "Hu" ∷ u ↦ Upload.mk c reader seconds config.MaxBody' waits (W64 0) w target ∗
      "Hparts" ∷ inParts config reader null buf r all ∗ "%Hall" ∷ ⌜got <+: all⌝ : IProp GF)
      $$ [Hu_ptr Hu Hparts]
  · iexists got
    iframe
    ipureintro; exact List.prefix_refl _
  wp_for HI
  wp_apply wp_requestReader_part config reader buf r all $$ Hparts as %verdict %part Hpart
  unfold partGiven
  icases Hpart with (⟨⟨%Hverdict, %Hpart⟩, Hparts⟩ | ⟨⟨%Hverdict, %Hpart, %Hmore⟩, Hparts⟩ |
    ⟨%why, %Hverdict, %Hpart, %Hbad⟩ | ⟨%rest, ⟨%Hverdict, %Hpart, %Hdone⟩, Hend⟩)
  · subst Hverdict
    rw [decide_false_of Hpart]
    wp_auto
    wp_for_post
    unfold named
    iframe
    ipureintro; exact Hall.trans (List.prefix_append _ _)
  · subst Hverdict Hpart
    rw [decide_true_of rfl]
    icases inParts_arriving _ _ _ _ _ _ Hmore $$ Hparts with %Harriving
    obtain ⟨now, Hnow, Hsame, Hbegins⟩ := Harriving
    wp_auto
    wp_for_post
    iapply HΦ
    iframe Hst' Hlc1
    unfold uploadDropped
    ileft
    isplitr
    · ipureintro; rfl
    iexists rs, buf, ss, told, now
    iframe Hc
    ipureintro
    exact ⟨Hspoken, Hmore, Hnow, Hsame, Hall.trans Hbegins⟩
  · subst Hverdict Hpart
    rw [decide_true_of rfl]
    wp_auto
    rw [decide_false_of (refusedWith_ne_complete why)]
    wp_auto
    wp_for_post
    iapply HΦ
    iframe Hst' Hlc1
    unfold uploadDropped uploadRefused
    iright; ileft
    iexists why
    isplitr
    · ipureintro; rfl
    iexists rs, buf, ss, told
    iframe Hc
    ipureintro; exact ⟨Hspoken, Hbad⟩
  · subst Hverdict Hpart
    rw [decide_true_of rfl]
    wp_auto
    wp_apply wp_requestReader_end config reader rest $$ Hend as Hreader
    wp_for_post
    iapply HΦ
    iframe Hst' Hlc1
    unfold uploadDropped
    iright; iright
    isplitr
    · ipureintro; rfl
    iexists ⟨rs, buf, ss, rest, told⟩, all
    iframe
    ipureintro; exact ⟨⟨Hspoken, Hdone⟩, Hall⟩

/-- What the server has when the handler has returned and nothing of the response was sent: the whole
response, which the handler gave after it had read all of the request or only a part of it, or none
if `Read` has failed. -/
def uploadUnsent : IProp GF :=
  iprop((∃ (got : Bytes) (v : Response), ⌜v.Valid⌝ ∗
      uploadReading config C γ u reader w st dates target c seconds n r closing got ∗
      ownWriter w v ∗ C.mayGiveEarly ⟨tcpConn GF c, n⟩ { r with body := got } v) ∨
    (∃ (got : Bytes) (v : Response) (flushed : Bool), ⌜v.Valid⌝ ∗
      uploadTaken config C γ u reader w st dates target c seconds n r closing got none ∗
      ownWriterAfter flushed w v ∗ C.mayGive ⟨tcpConn GF c, n⟩ { r with body := got } v true) ∨
    (ownResponseStream st dates closing false false ∗ ∃ (waits : Bool) (state : w64),
      u ↦ Upload.mk c reader seconds config.MaxBody' waits state w target ∗
      (⌜state = W64 1⌝ ∨ ∃ why, ⌜state = refusedWith why⌝ ∗ uploadRefused config γ c n why)))

/-- What the server does next, when it has looked at the rest of the request. -/
def uploadSettled (verdict : w64) : IProp GF :=
  iprop(⌜verdict = W64 1⌝ ∨
    (∃ why, ⌜verdict = refusedWith why⌝ ∗ uploadRefused config γ c n why) ∨
    ∃ (v : Response) (flushed : Bool), ⌜v.Valid⌝ ∗ ownWriterAfter flushed w v ∗
      ((⌜verdict = W64 0⌝ ∗ ∃ (rs buf ss got more : Bytes) (told : Bool),
          ownUpload config.words γ (tcpConn GF c) rs ss ∗
          ⌜Spoken config.words rs buf ss n told ∧
            Wandler.parseRequest config.words buf = .more ∧
            arriving config.words buf = some { r with body := got ++ more }⌝ ∗
          C.early ⟨tcpConn GF c, n⟩ { r with body := got } (v.onWire r.method)) ∨
        (⌜verdict = W64 2⌝ ∗ ∃ (x : Whole) (all : Bytes), ⌜x.Is config n r all⌝ ∗
          ownUpload config.words γ (tcpConn GF c) x.rs x.ss ∗ beforeHead config reader x.rest ∗
          pending config.words C.toStream (tcpConn GF c) x.rest (n + 1) ∗
          C.progress ⟨tcpConn GF c, n⟩ { r with body := all } (v.onWire r.method) true)))

theorem wp_Upload_settle :
    {{ uploadInvAt config.words γ C ∗
        uploadUnsent config C γ u reader w st dates target c seconds n r closing }}
      (App (Val (u @!! go.GoType.PointerType Upload.ty @!! go!"drop")) (Val #()))
    {{ (verdict : w64), RET #verdict; ownResponseStream st dates closing false false ∗
        uploadSettled config C γ reader w c n r verdict }} := by
  iintro %Φ ⟨#Hinv, Hunsent⟩ HΦ
  unfold uploadUnsent
  icases Hunsent with (⟨%got, %v, %valid, Hreading, Hw, Hearly⟩ |
    ⟨%got, %v, %flushed, %valid, Htaken, Hw, Hprogress⟩ | ⟨Hst, %waits, %state, Hu, Hwhy⟩)
  · iapply wp_fupd
    wp_apply wp_Upload_drop config C γ u reader w st dates target c seconds n r closing got
      $$ Hreading as %verdict ⟨Hst, Hdropped, Hlc⟩
    unfold uploadDropped
    icases Hdropped with (⟨%more, %rs, %buf, %ss, %told, %now, Hc, %known⟩ |
      ⟨%why, %refused, Hwhy⟩ | ⟨%done, %x, %all, %hx, Hc, Hreader, Hpending⟩)
    · subst more
      imodintro
      iapply HΦ
      iframe Hst
      unfold uploadSettled
      iright; iright
      iexists v, false
      isplitr
      · ipureintro; exact valid
      isplitl [Hw]
      · unfold ownWriter; iexact Hw
      ileft
      isplitr
      · ipureintro; rfl
      obtain ⟨spoken, more, now_eq, same, ⟨rest, body⟩⟩ := known
      iexists rs, buf, ss, got, rest, told
      iframe Hc
      isplitr
      · ipureintro
        refine ⟨spoken, more, now_eq.trans (congrArg some ?_)⟩
        rw [← same, ← body]
      · unfold UploadContract.mayGiveEarly
        iexact Hearly
    · subst refused
      imodintro
      iapply HΦ
      iframe Hst
      unfold uploadSettled
      iright; ileft
      iexists why
      iframe Hwhy
      ipureintro; rfl
    · -- the whole request had arrived, so this is its response
      subst done
      obtain ⟨⟨spoken, parsed⟩, begins⟩ := hx
      have first := pending_done config.words C.toStream (tcpConn GF c) n parsed
      rw [show C.toStream.queued = C.queued from rfl] at first
      icases first $$ Hpending with ⟨Hqueued, Hpending⟩
      iunfold UploadContract.mayGiveEarly at Hearly
      imod upload_decided config.words C γ (tcpConn GF c) x.rs x.buf x.ss n x.told _ _ _
        spoken.sent (spoken.message parsed).2 (show Request.Begins { r with body := got }
          { r with body := all } from ⟨rfl, begins⟩) $$ Hinv Hc Hqueued Hearly Hlc
        with ⟨Hc, Hprogress⟩
      imodintro
      iapply HΦ
      iframe Hst
      unfold uploadSettled
      iright; iright
      iexists v, false
      isplitr
      · ipureintro; exact valid
      isplitl [Hw]
      · unfold ownWriter; iexact Hw
      iright
      isplitr
      · ipureintro; rfl
      iexists x, all
      iframe Hc Hreader Hpending Hprogress
      ipureintro; exact ⟨spoken, parsed⟩
  · iunfold uploadTaken at Htaken
    icases Htaken with ⟨%x, %hx, ⟨⟨%waits, Hu⟩, Hreader, Hpending⟩, Htaken⟩
    rw [streamTaken_none, Http1Conn.ofUpload_own]
    icases Htaken with ⟨Hst, Hc⟩
    wp_apply wp_Upload_drop_state config u reader w target c seconds waits (W64 2) (by decide)
      $$ Hu
    iapply HΦ
    iframe Hst
    unfold uploadSettled
    iright; iright
    iexists v, flushed
    iframe Hw
    isplitr
    · ipureintro; exact valid
    iright
    isplitr
    · ipureintro; rfl
    iexists x, got
    iframe Hc Hreader Hpending
    isplitr
    · ipureintro; exact hx
    · rw [show C.progress ⟨tcpConn GF c, n⟩ { r with body := got } (v.onWire r.method) true =
        C.mayGive ⟨tcpConn GF c, n⟩ { r with body := got } v true from rfl]
      iexact Hprogress
  · icases Hwhy with (%cut | ⟨%why, %refused, Hwhy⟩)
    · subst cut
      wp_apply wp_Upload_drop_state config u reader w target c seconds waits (W64 1) (by decide)
        $$ Hu
      iapply HΦ
      iframe Hst
      unfold uploadSettled
      ileft; ipureintro; rfl
    · subst refused
      wp_apply wp_Upload_drop_state config u reader w target c seconds waits (refusedWith why)
        (refusedWith_ne_needMore why) $$ Hu
      iapply HΦ
      iframe Hst
      unfold uploadSettled
      iright; ileft
      iexists why
      iframe Hwhy
      ipureintro; rfl

end upload

/-! ## The answers that the server sends at once -/

omit [HasExt tcpExt] in
/-- `respond` sends the whole response `v` of the handler to `r`. `P` and `Q` are about the
connection. They are for the caller to say: it depends on whether all of `r` has arrived. -/
theorem wp_respond (P : IProp GF) (Q : Bytes → IProp GF) (c : w64) (log : GoFunc) (e : LogEntry)
    (w dates : Loc) (closing flushed : Bool) (r : Wandler.Request) (v : Response) (valid : v.Valid)
    (write : ∀ head body : GoString,
      Renders (questionOf (.ok r)) (v.onWire r.method) (head ++ body ++ []) →
      {{ P }}
        (App (App (App (App (Val (@! tcp.WriteParts)) (Val #c)) (Val #head)) (Val #body))
          (Val #go!""))
      {{ (ok : Bool), RET #ok; if ok then Q (head ++ body) else True }}) :
    {{ isLog log ∗ ownWriterAfter flushed w v ∗ ownDateCache dates ∗ P }}
      (App (App (App (App (App (App (App (Val (@! respond)) (Val #c)) (Val #log)) (Val #e))
        (Val #w)) (Val #closing)) (Val #(decide (r.method = go!"HEAD")))) (Val #dates))
    {{ (ok : Bool), RET #ok; ownDateCache dates ∗
        if ok then ∃ bytes, ⌜Renders (questionOf (.ok r)) (v.onWire r.method) bytes⌝ ∗ Q bytes
          else True }} := by
  wp_start as ⟨#Hlog, Hw, Hdates, HP⟩
  have Hstatus : v.status < 2 ^ 64 := by have := valid.1.2.1; omega
  unfold ownWriterAfter
  iNamed Hw
  wp_auto
  wp_apply wp_ResponseWriter_content $$ Hbody as Hbody
  wp_apply wp_unixTime as %now -
  wp_apply wp_dateCache_at $$ Hdates as Hdates
  wp_apply wp_renderResponse (uint.nat now) v fields _ closing
    (decide (r.method = go!"HEAD")) Hstatus $$ Hfields as %head %body ⟨%Hbytes, -⟩
  have Hrenders := renders_render (questionOf (.ok r)) (uint.nat now) closing valid
  rw [show (questionOf (.ok r)).method = r.method from rfl, show ascii "HEAD" = go!"HEAD" by decide,
    ← Hbytes] at Hrenders
  wp_apply write head body (by rw [List.append_nil]; exact Hrenders) $$ HP as %ok H
  wp_apply wp_ResponseWriter_size $$ Hbody as -
  wp_apply wp_sentBytes as %size -
  wp_apply wp_conclude $$ Hlog
  iapply HΦ
  iframe Hdates
  cases ok with
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
  | true =>
    simp only [↓reduceIte]
    iexists _
    iframe H
    ipureintro; exact Hrenders

/-- `refuse` answers bytes that `parseRequest` refuses. -/
theorem wp_refuse (config : Config) (C : UploadContract GF) (γ : GName) (c : w64) (log : GoFunc)
    (dates : Loc) (n : Nat) (why : Refusal) :
    {{ uploadInvAt config.words γ C ∗ isLog log ∗ ownDateCache dates ∗
        uploadRefused config γ c n why }}
      (App (App (App (App (Val (@! refuse)) (Val #c)) (Val #log)) (Val #(refusedWith why)))
        (Val #dates))
    {{ RET #(); ownDateCache dates }} := by
  wp_start as ⟨#Hinv, #Hlog, Hdates, Hrefused⟩
  iunfold uploadRefused at Hrefused
  icases Hrefused with ⟨%rs, %buf, %ss, %told, Hc, ⟨%Hspoken, %Hbad⟩⟩
  obtain ⟨Hmsg, Hnext⟩ := Hspoken.refused Hbad
  wp_auto
  wp_apply wp_refusedEntry as %e -
  wp_apply wp_refusal why
  unfold refusedWith
  -- `renderResponse` adds the type, so the server passes the response without it.
  let bare : Response := { Response.refusal why with fields := [] }
  ihave Hnil : (slice.nil ↦* bare.fields.map Wandler.Field.toGo : IProp GF) $$ []
  · rw [show bare.fields.map Wandler.Field.toGo = [] from rfl]; iapply ownSlice_nil
  wp_apply wp_unixTime as %now -
  wp_apply wp_dateCache_at $$ Hdates as Hdates
  wp_apply wp_renderResponse (uint.nat now) bare slice.nil _ true false
    (by cases why <;> decide) $$ Hnil as %head %body ⟨%Hbytes, -⟩
  have Hrefused : bare.render (uint.nat now) true =
      (Response.refusal why).render (uint.nat now) true := by cases why <;> rfl
  rw [Hrefused, ← List.append_nil (_ ++ _)] at Hbytes
  have write := (Http1Conn.ofUpload config.words C γ).wp_WriteParts c rs buf ss [] head body go!""
    [] n told (.error why) (.refusal why) true (fun _ => rfl) Hspoken.sent
    (by rw [List.append_nil, Hbytes]; exact renders_refusal why _) Hnext Hmsg
  rw [Http1Conn.ofUpload_inv] at write
  simp only [Http1Conn.ofUpload_own] at write
  wp_apply write $$ [$Hinv Hc] as %ok -
  · rw [List.append_nil]
    iframe
    unfold StreamContract.owed; ipureintro; rfl
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as -
  wp_apply wp_sentBytes as %size -
  wp_apply wp_conclude $$ Hlog
  iapply HΦ $$ Hdates

end github_com.iasakura.wandler

end proof

end Perennial
