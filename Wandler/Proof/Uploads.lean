/-
The proof of `ServeUploads` (`upload.go`): its specification is in `Wandler/Spec/Uploads.lean`.
-/
module

public import Wandler.Proof.Upload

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

omit [HasExt tcpExt] in
/-- A handler for `C` does not panic, so `callUpload` returns true, and never calls `logPanic`. -/
theorem wp_callUpload (R : Qp → IProp GF) (C : UploadContract GF) (h : GoInterfaceOk)
    (w p body : Loc) (i : ReqId) (r : Wandler.Request) (q : Qp) (reading : Bytes → IProp GF)
    (taken : Bytes → Option Response → IProp GF) (lost : IProp GF) :
    {{ isUploadHandler R C h ∗ ownRequest p r ∗ ⌜r.body = []⌝ ∗ ownWriter w .initial ∗
        reading [] ∗ canRead C i r reading taken lost w body ∗ R q }}
      (App (App (App (App (Val (@! callUpload)) (Val #(interface.ok h))) (Val #w)) (Val #p))
        (Val #body))
    {{ RET #true;
        ((∃ (got : Bytes) (response : Response) (flushed : Bool),
            ownStreamWriter (taken got) flushed w response ∗ ⌜response.Valid⌝ ∗
              C.mayGive i { r with body := got } response true) ∨
          (∃ (got : Bytes) (response : Response),
            reading got ∗ ownWriter w response ∗ ⌜response.Valid⌝ ∗
              C.mayGiveEarly i { r with body := got } response) ∨
          lost) ∗ R q }} := by
  wp_start as ⟨#Hh, Hr, %noBody, Hw, Hreading, #Hread, HR⟩
  unfold isUploadHandler
  wp_auto
  wp_apply wp_with_defer_recover as %defer %pnc defer pnc
  wp_apply Hh $$ [$Hr $Hw $Hreading $Hread $HR] as Hv
  · ipureintro; exact noBody
  wp_apply wp_recoverPanic $$ [$pnc] as pnc
  iapply HΦ $$ Hv

section after
variable (config : Config) (C : UploadContract GF) (γ : GName) (u reader w st dates target : Loc)
  (c seconds : w64) (n : Nat) (r : Wandler.Request) (closing : Bool)

/-- The field `started` can be read, and the rest is as before. -/
theorem uploadUnsent_stream :
    (uploadUnsent config C γ u reader w st dates target c seconds n r closing : IProp GF) ⊢
      ownResponseStream st dates closing false false ∗
        (ownResponseStream st dates closing false false -∗
          uploadUnsent config C γ u reader w st dates target c seconds n r closing) := by
  unfold uploadUnsent
  iintro (⟨%got, %v, %valid, Hreading, Hrest⟩ | ⟨%got, %v, %flushed, %valid, Htaken, Hrest⟩ |
    ⟨Hst, Hrest⟩)
  · iunfold uploadReading at Hreading
    icases Hreading with ⟨%buf, %told, %waits, Hu, Hparts, Hline, Hstream, Hst, %may⟩
    iframe Hst
    iintro Hst
    ileft
    iexists got, v
    iframe Hrest
    isplitr
    · ipureintro; exact valid
    unfold uploadReading
    iexists buf, told, waits
    iframe
    ipureintro; exact may
  · iunfold uploadTaken at Htaken
    icases Htaken with ⟨%x, %hx, Hu, Htaken⟩
    rw [streamTaken_none]
    icases Htaken with ⟨Hst, Hc⟩
    iframe Hst
    iintro Hst
    iright; ileft
    iexists got, v, flushed
    iframe Hrest
    isplitr
    · ipureintro; exact valid
    unfold uploadTaken
    iexists x
    rw [streamTaken_none]
    iframe
    ipureintro; exact hx
  · iframe Hst
    iintro Hst
    iright; iright
    iframe

/-- The handler has read the whole request and sent parts of the response. `written` is the rest of
it. -/
def uploadParts : IProp GF :=
  iprop(∃ (x : Whole) (got : Bytes) (v : Response) (flushed : Bool) (before written sent : Bytes),
    ⌜x.Is config n r got ∧ v.Valid ∧ sendsParts { r with body := got } v = true ∧
      PartsSent v closing true before sent ∧ v.body = before ++ written⌝ ∗
    ownResponseStream st dates closing true false ∗
    ownWriterAfter flushed w { v with body := written } ∗
    ownUpload config.words γ (tcpConn GF c) x.rs (x.ss ++ sent) ∗
    beforeHead config reader x.rest ∗
    pending config.words C.toStream (tcpConn GF c) x.rest (n + 1) ∗
    C.mayGive ⟨tcpConn GF c, n⟩ { r with body := got } v true)

/-- What the handler leaves, as the server distinguishes it. -/
theorem upload_after :
    ((∃ (got : Bytes) (response : Response) (flushed : Bool),
        ownStreamWriter (uploadTaken config C γ u reader w st dates target c seconds n r closing got)
          flushed w response ∗ ⌜response.Valid⌝ ∗
        C.mayGive ⟨tcpConn GF c, n⟩ { r with body := got } response true) ∨
      (∃ (got : Bytes) (response : Response),
        uploadReading config C γ u reader w st dates target c seconds n r closing got ∗
        ownWriter w response ∗ ⌜response.Valid⌝ ∗
        C.mayGiveEarly ⟨tcpConn GF c, n⟩ { r with body := got } response) ∨
      uploadLost config γ u reader w st dates target c seconds n closing : IProp GF) ⊢
    uploadUnsent config C γ u reader w st dates target c seconds n r closing ∨
      uploadParts config C γ reader w st dates c n r closing ∨
      ownResponseStream st dates closing true true := by
  iintro (⟨%got, %v, %flushed, Hw, %valid, Hprogress⟩ | ⟨%got, %v, Hreading, Hw, %valid, Hearly⟩ |
    Hlost)
  · unfold ownStreamWriter
    icases Hw with ⟨%before, %written, %whole, Hw, Htaken⟩
    cases flushed with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      icases Htaken with ⟨%none, Htaken⟩
      subst none
      rw [List.nil_append] at whole
      subst whole
      ileft
      unfold uploadUnsent
      iright; ileft
      iexists got, v, false
      iframe
      ipureintro; exact valid
    | true =>
      simp only [↓reduceIte]
      iunfold uploadTaken at Htaken
      icases Htaken with ⟨%x, %hx, Hserver, Htaken⟩
      rw [streamTaken_some]
      icases Htaken with ⟨%sent, %parts, Hst, Hc⟩
      cases sends : sendsParts { r with body := got } v with
      | true =>
        iright; ileft
        unfold uploadParts
        rw [sends] at parts
        iexists x, got, v, true, before, written, sent
        rw [Http1Conn.ofUpload_own]
        icases Hserver with ⟨-, Hreader, Hpending⟩
        iframe Hst Hw Hc Hreader Hpending
        isplitr
        · ipureintro; exact ⟨hx, valid, sends, parts, whole⟩
        · iexact Hprogress
      | false =>
        rw [sends] at parts
        obtain ⟨rfl, rfl⟩ := parts
        rw [List.nil_append] at whole
        subst whole
        ileft
        unfold uploadUnsent
        iright; ileft
        iexists got, v, true
        iframe Hw Hprogress
        isplitr
        · ipureintro; exact valid
        unfold uploadTaken
        iexists x
        rw [streamTaken_none, List.append_nil]
        iframe
        ipureintro; exact hx
  · ileft
    unfold uploadUnsent
    ileft
    iexists got, v
    iframe
    ipureintro; exact valid
  · unfold uploadLost
    icases Hlost with (Hlost | Hlost)
    · iright; iright; iexact Hlost
    · ileft
      unfold uploadUnsent
      iright; iright
      iexact Hlost

end after

/-- `serveUpload` answers a request whose head has arrived. If it returns true, the connection goes
on, and the next request is awaited. -/
theorem wp_serveUpload (R : Qp → IProp GF) (C : UploadContract GF) (γ : GName) (config : Config)
    (γs : ServerNames) (s conn : Loc) (c : w64) (q : Qp) (h : GoInterfaceOk)
    (reader st dates request : Loc) (r : Wandler.Request) (buf : Bytes) (n : Nat)
    (noBody : r.body = []) (notNull : st ≠ null) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler ∗
        uploadInvAt config.words γ C ∗ isUploadHandler R C h ∗ isLog config.Log' ∗
        isServer γs R s ∗ isConn conn c ∗ isResponseStream st c dates ∗ ownAnyStream st dates ∗
        ownRequest request r ∗ inParts config reader null buf r [] ∗
        onLine config C γ c buf n false ∗ R q }}
      (App (App (App (App (App (App (Val (s @!! go.GoType.PointerType server.ty @!! go!"serveUpload"))
        (Val #conn)) (Val #(interface.ok h))) (Val #config)) (Val #reader)) (Val #st))
        (Val #request))
    {{ (more : Bool), RET #more; R q ∗ if more then ∃ (rest : Bytes) (n : Nat),
        ownAnyStream st dates ∗ beforeHead config reader rest ∗ onLine config C γ c rest n false
          else True }} := by
  wp_start as ⟨#Hinv, #Hhandler, #Hlog, #Hserver, #Hnumber, #Hst, Hstream, Hr, Hparts, Hline, HR⟩
  unfold needMore complete cutOff isConn
  iunfold ownAnyStream at Hstream
  icases Hstream with ⟨%closing₀, %started₀, %lost₀, Hstream⟩
  wp_auto
  wp_apply wp_wantsClose $$ [$Hr] as Hr
  unfold ownRequest
  icases Hr with ⟨%reqFields, %addr, Hr, HreqFields⟩
  wp_auto
  wp_apply wp_startEntry as %e -
  irename «$r0» => Hw
  generalize «$r0_ptr» = w at *
  wp_apply wp_responseStream_start $$ Hstream as Hstream
  ihave Hr : iprop(ownRequest request r) $$ [Hr HreqFields]
  · unfold ownRequest
    iexists reqFields, addr
    iframe
  wp_apply wp_expectsContinue $$ [$Hr] as Hr
  irename «$r0» => Hu
  generalize «$r0_ptr» = u at *
  irename stream => Hstream_ptr
  irename u => Hu_ptr
  unfold ownRequest
  clear reqFields addr
  iStructNamed Hw
  irename: named "_" _ => Hempty
  iclear Hempty
  icases Hr with ⟨%reqFields, %addr, Hr, HreqFields⟩
  -- where `Flush` sends to
  have Hsends : decide (r.method ≠ ascii "HEAD" ∧ r.proto = ascii "HTTP/1.1") =
      (!decide (r.method = go!"HEAD") && decide (r.proto = go!"HTTP/1.1")) := by
    rw [show ascii "HEAD" = go!"HEAD" by decide, show ascii "HTTP/1.1" = go!"HTTP/1.1" by decide,
      Bool.decide_and, decide_not]
  wp_join (v := #(decide (r.method ≠ ascii "HEAD" ∧ r.proto = ascii "HTTP/1.1"))) at
    (if: _ then _ else #false) with [Hr r]
  · rw [Hsends]
    cases decide (r.method = go!"HEAD") with
    | true => wp_auto; iframe; ipureintro; rfl
    | false => wp_auto; iframe; ipureintro; rfl
  clear Hsends
  generalize htarget : (if r.method ≠ ascii "HEAD" ∧ r.proto = ascii "HTTP/1.1" then st else null) =
    target
  wp_join iprop("Hu" ∷ u ↦ Upload.mk c reader config.RequestSeconds' config.MaxBody'
      r.expectsContinue (W64 0) w target ∗
      "Hstream_ptr" ∷ stream_ptr ↦ st ∗ "Hu_ptr" ∷ u_ptr ↦ u)
    with [Hu Hstream_ptr Hu_ptr] as ⟨Hu, Hstream_ptr, Hu_ptr⟩
  · have sends : r.method ≠ ascii "HEAD" ∧ r.proto = ascii "HTTP/1.1" := by assumption
    rw [ite_eq_left sends] at htarget
    subst htarget
    iframe
  · have whole : ¬(r.method ≠ ascii "HEAD" ∧ r.proto = ascii "HTTP/1.1") := by assumption
    rw [ite_eq_right whole] at htarget
    subst htarget
    iframe
  ipersist link
  ihave #Hread := wp_Upload_Read config C γ u reader w st dates target c config.RequestSeconds' n r
    r.wantsClose htarget.symm notNull $$ Hinv Hst link
  wp_apply wp_callUpload R C h w request u ⟨tcpConn GF c, n⟩ r q _ _ _
    $$ [$Hhandler Hr HreqFields status fields first body flushed Hu stream Hstream Hparts Hline
      $Hread $HR] as ⟨Hafter, HR⟩
  · isplitl [Hr HreqFields]
    · unfold ownRequest
      iexists reqFields, addr
      iframe
    isplitr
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
    · unfold uploadReading
      iexists buf, false, r.expectsContinue
      iframe
      ipureintro; exact fun h => ⟨rfl, h⟩
  ihave Hafter := upload_after config C γ u reader w st dates target c config.RequestSeconds' n r
    r.wantsClose $$ Hafter
  icases Hafter with (Hunsent | Hparts | Hlost)
  rotate_left
  · -- the handler has sent parts of the response
    iunfold uploadParts at Hparts
    icases Hparts with ⟨%x, %got, %v, %flushed, %before, %written, %sent,
      ⟨%hx, %valid, %sends, %parts, %whole⟩, Hstream, Hw, Hc, Hreader, Hpending, Hprogress⟩
    obtain ⟨Hmsg, Hnext⟩ := hx.1.message hx.2
    have finish := wp_finish (Http1Conn.ofUpload config.words C γ) st dates w c x.rs x.buf x.ss n
      x.told _ v r.wantsClose flushed before written sent hx.1.sent Hnext Hmsg valid sends parts whole
    have give (i : ReqId) (r : Wandler.Request) :
        C.toStream.progress i r (v.onWire r.method) true = C.mayGive i r v true := rfl
    rw [Http1Conn.ofUpload_inv, give] at finish
    simp only [Http1Conn.ofUpload_own] at finish
    iunfold ownResponseStream at Hstream
    iNamed Hstream
    wp_auto
    wp_apply finish $$ [$Hinv $Hst Hclosing Hstarted Hlost Hcount Hdates $Hw $Hc $Hprogress]
      as %ok ⟨Hstream, Hc⟩
    · unfold ownResponseStream
      iframe
    iunfold ownResponseStream at Hstream
    iNamed Hstream
    iunfold ownCount at Hcount
    icases Hcount with ⟨%said, %count, Hsaid, Hcount⟩
    wp_auto
    wp_apply wp_conclude $$ Hlog
    cases ok with
    | false =>
      wp_auto
      iapply HΦ
      iframe HR
      simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    | true =>
    simp only [↓reduceIte]
    icases Hc with ⟨%bytes, %Hrenders, Hc⟩
    wp_auto
    cases Hclose : r.wantsClose with
    | true =>
      wp_auto
      iapply HΦ
      iframe HR
      simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    | false =>
    wp_auto
    wp_apply wp_server_isStopping γs R s $$ [$Hserver] as %stopping -
    iapply HΦ
    iframe HR
    cases stopping with
    | true => simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; itrivial
    | false =>
    simp only [Bool.not_false, ↓reduceIte]
    iexists x.rest, n + 1
    iframe Hreader
    ihave Hcount := ownCount_intro $$ [$Hsaid $Hcount]
    isplitr [Hc Hpending]
    · unfold ownAnyStream ownResponseStream
      iexists false, true, false
      iframe
    unfold onLine
    iexists x.rs, x.ss ++ bytes
    iframe
    ipureintro; exact hx.1.next hx.2 Hrenders
  · -- the client is gone
    iunfold ownResponseStream at Hlost
    iNamed Hlost
    wp_auto
    wp_apply wp_finish_lost st dates w r.wantsClose
      $$ [Hclosing Hstarted Hlost Hcount Hdates] as Hstream
    · unfold ownResponseStream; iframe
    iunfold ownResponseStream at Hstream
    iNamed Hstream
    iunfold ownCount at Hcount
    icases Hcount with ⟨%said, %count, Hsaid, Hcount⟩
    wp_auto
    wp_apply wp_conclude $$ Hlog
    iapply HΦ
    iframe HR
    simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
  -- nothing has been sent
  unfold isResponseStream
  iNamed Hst
  icases uploadUnsent_stream config C γ u reader w st dates target c config.RequestSeconds' n r
    r.wantsClose $$ Hunsent with ⟨Hstream, Hback⟩
  iunfold ownResponseStream at Hstream
  iNamed Hstream
  wp_auto
  ihave Hunsent := Hback $$ [Hclosing Hstarted Hlost Hcount Hdates]
  · unfold ownResponseStream; iframe
  wp_apply wp_Upload_settle config C γ u reader w st dates target c config.RequestSeconds' n r
    r.wantsClose $$ [$Hinv $Hunsent] as %verdict ⟨Hstream, Hsettled⟩
  iunfold ownResponseStream at Hstream
  iNamed Hstream
  unfold uploadSettled
  icases Hsettled with (%cut | ⟨%why, %refused, Hrefused⟩ | ⟨%v, %flushed, %valid, Hw, Hanswer⟩)
  · subst cut
    wp_auto
    iapply HΦ
    iframe HR
    simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
  · subst refused
    rw [decide_false_of (show refusedWith why ≠ W64 1 by cases why <;> decide)]
    wp_auto
    rw [decide_false_of (refusedWith_ne_needMore why)]
    wp_auto
    rw [decide_false_of (refusedWith_ne_complete why)]
    wp_auto
    wp_apply wp_refuse config C γ c config.Log' dates n why $$ [$Hinv $Hlog $Hdates $Hrefused] as -
    iapply HΦ
    iframe HR
    simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
  icases Hanswer with (⟨%more, %rs, %buf, %ss, %got, %later, %told, Hc, ⟨%spoken, %parsed, %now⟩,
    Hearly⟩ | ⟨%done, %x, %all, %hx, Hc, Hreader, Hpending, Hprogress⟩)
  · -- the answer to a request that is not complete
    subst more
    wp_auto
    wp_join (v := #true) at (if: (if: _ then _ else _) then _ else _) with [closing state]
    · cases r.wantsClose with
      | true => wp_auto; iframe; ipureintro; rfl
      | false => wp_auto; iframe; ipureintro; rfl
    obtain ⟨afterAll, count⟩ := spoken.waiting parsed
    wp_apply wp_respond
      iprop(uploadInvAt config.words γ C ∗ ownUpload config.words γ (tcpConn GF c) rs ss ∗
        C.early ⟨tcpConn GF c, n⟩ { r with body := got } (v.onWire r.method))
      (fun _ => iprop(True)) c config.Log' e w dates true flushed r v valid
      (fun head body renders => by
        iintro %Φ ⟨#Hinv, Hc, Hearly⟩ HΦ
        wp_apply wp_WriteParts_early config.words C γ c rs buf ss head body go!"" n told
          { r with body := got ++ later } { r with body := got } (v.onWire r.method) spoken.early
          afterAll count now ⟨rfl, List.prefix_append _ _⟩ renders $$ [$Hinv $Hc $Hearly]
          as %ok -
        iapply HΦ
        cases ok <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> itrivial)
      $$ [$Hlog $Hw $Hdates $Hinv $Hc $Hearly] as %ok -
    cases ok with
    | false =>
      wp_auto
      iapply HΦ
      iframe HR
      simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    | true =>
      wp_auto
      iapply HΦ
      iframe HR
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; itrivial
  · subst done
    wp_auto
    -- whether the connection closes after the response
    wp_bind (If (If (Val #r.wantsClose) _ _) _ _)
    iapply wp_wand (Φ := fun answer => iprop(∃ closing : Bool, ⌜answer = #closing⌝ ∗ s_ptr ↦ s))
      $$ [s state]
    · cases r.wantsClose with
      | true => wp_auto; iexists true; iframe; ipureintro; rfl
      | false =>
        wp_auto
        wp_apply wp_server_isStopping γs R s $$ [$Hserver] as %stopping -
        iexists stopping; iframe; ipureintro; rfl
    iintro %answer ⟨%closing, %Hanswer, s⟩
    subst Hanswer
    wp_auto
    obtain ⟨Hmsg, Hnext⟩ := hx.1.message hx.2
    wp_apply wp_respond
      iprop(uploadInvAt config.words γ C ∗ ownUpload config.words γ (tcpConn GF c) x.rs x.ss ∗
        C.progress ⟨tcpConn GF c, n⟩ { r with body := all } (v.onWire r.method) true)
      (fun bytes => ownUpload config.words γ (tcpConn GF c) x.rs (x.ss ++ bytes))
      c config.Log' e w dates closing flushed r v valid
      (fun head body renders => by
        have write := (Http1Conn.ofUpload config.words C γ).wp_WriteParts c x.rs x.buf x.ss [] head
          body go!"" [] n x.told (.ok { r with body := all }) (v.onWire r.method) true
          (fun _ => rfl) hx.1.sent (by rw [List.append_nil]; exact renders) Hnext Hmsg
        rw [Http1Conn.ofUpload_inv, show C.toStream.owed ⟨tcpConn GF c, n⟩ (v.onWire r.method) true
          (.ok { r with body := all }) = C.progress ⟨tcpConn GF c, n⟩ { r with body := all }
            (v.onWire r.method) true from rfl] at write
        simp only [Http1Conn.ofUpload_own, List.append_nil] at write
        iintro %Φ ⟨#Hinv, Hc, Hprogress⟩ HΦ
        wp_apply write $$ [$Hinv $Hc $Hprogress] as %ok Hc
        iapply HΦ
        cases ok with
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
        | true =>
          simp only [↓reduceIte]
          icases Hc with ⟨Hc, -⟩
          iexact Hc)
      $$ [$Hlog $Hw $Hdates $Hinv $Hc $Hprogress] as %ok ⟨Hdates, Hc⟩
    cases ok with
    | false =>
      wp_auto
      iapply HΦ
      iframe HR
      simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    | true =>
    simp only [↓reduceIte]
    icases Hc with ⟨%bytes, %Hrenders, Hc⟩
    wp_auto
    iapply HΦ
    iframe HR
    cases closing with
    | true => simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; itrivial
    | false =>
    simp only [Bool.not_false, ↓reduceIte]
    iexists x.rest, n + 1
    iframe Hreader
    isplitr [Hc Hpending]
    · unfold ownAnyStream ownResponseStream
      iexists r.wantsClose, false, false
      iframe
    unfold onLine
    iexists x.rs, x.ss ++ bytes
    iframe
    ipureintro; exact hx.1.next hx.2 Hrenders

end github_com.iasakura.wandler

end proof

end Perennial
