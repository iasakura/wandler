/-
The proof of `ServeUploads` (`upload.go`): its specification is in `Wandler/Spec/Uploads.lean`.
-/
module

public import Wandler.Proof.Upload
import Wandler.Http.Agree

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
variable (config : Config) (C : UploadContract GF) (V : Http1Uploads config.words C) (u reader w st dates target : Loc)
  (c seconds : w64) (n : Nat) (r : Wandler.Request) (closing : Bool)

/-- The field `started` can be read, and the rest is as before. -/
theorem uploadUnsent_stream :
    (uploadUnsent config C V u reader w st dates target c seconds n r closing : IProp GF) ⊢
      ownResponseStream st dates closing false false ∗
        (ownResponseStream st dates closing false false -∗
          uploadUnsent config C V u reader w st dates target c seconds n r closing) := by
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
    V.own c x.rs (x.ss ++ sent) ∗
    beforeHead config reader x.rest ∗
    pending config.words C.toStream (tcpConn GF c) x.rest (n + 1) ∗
    C.mayGive ⟨tcpConn GF c, n⟩ { r with body := got } v true)

/-- What the handler leaves, as the server distinguishes it. -/
theorem upload_after :
    ((∃ (got : Bytes) (response : Response) (flushed : Bool),
        ownStreamWriter (uploadTaken config C V u reader w st dates target c seconds n r closing got)
          flushed w response ∗ ⌜response.Valid⌝ ∗
        C.mayGive ⟨tcpConn GF c, n⟩ { r with body := got } response true) ∨
      (∃ (got : Bytes) (response : Response),
        uploadReading config C V u reader w st dates target c seconds n r closing got ∗
        ownWriter w response ∗ ⌜response.Valid⌝ ∗
        C.mayGiveEarly ⟨tcpConn GF c, n⟩ { r with body := got } response) ∨
      uploadLost config C V u reader w st dates target c seconds n closing : IProp GF) ⊢
    uploadUnsent config C V u reader w st dates target c seconds n r closing ∨
      uploadParts config C V reader w st dates c n r closing ∨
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
theorem wp_serveUpload (R : Qp → IProp GF) (C : UploadContract GF) (config : Config)
    (V : Http1Uploads config.words C)
    (γs : ServerNames) (s conn : Loc) (c : w64) (q : Qp) (h : GoInterfaceOk)
    (reader st dates request : Loc) (r : Wandler.Request) (buf : Bytes) (n : Nat)
    (noBody : r.body = []) (notNull : st ≠ null) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler ∗
        V.inv ∗ isUploadHandler R C h ∗ isLog config.Log' ∗
        isServer γs R s ∗ isConn conn c ∗ isResponseStream st c dates ∗ ownAnyStream st dates ∗
        ownRequest request r ∗ inParts config reader null buf r [] ∗
        onLine config C V c buf n false ∗ R q }}
      (App (App (App (App (App (App (Val (s @!! go.GoType.PointerType server.ty @!! go!"serveUpload"))
        (Val #conn)) (Val #(interface.ok h))) (Val #config)) (Val #reader)) (Val #st))
        (Val #request))
    {{ (more : Bool), RET #more; R q ∗ if more then ∃ (rest : Bytes) (n : Nat),
        ownAnyStream st dates ∗ beforeHead config reader rest ∗ onLine config C V c rest n false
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
  wp_join iprop("Hu" ∷ u ↦ uploadAt c reader config.RequestSeconds' config.MaxBody'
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
  ihave #Hread := wp_Upload_Read config C V u reader w st dates target c config.RequestSeconds' n r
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
  ihave Hafter := upload_after config C V u reader w st dates target c config.RequestSeconds' n r
    r.wantsClose $$ Hafter
  icases Hafter with (Hunsent | Hparts | Hlost)
  rotate_left
  · -- the handler has sent parts of the response
    iunfold uploadParts at Hparts
    icases Hparts with ⟨%x, %got, %v, %flushed, %before, %written, %sent,
      ⟨%hx, %valid, %sends, %parts, %whole⟩, Hstream, Hw, Hc, Hreader, Hpending, Hprogress⟩
    obtain ⟨Hmsg, Hnext⟩ := hx.1.message hx.2
    have finish := wp_finish V.toHttp1Conn st dates w c x.rs x.buf x.ss n
      x.told _ v r.wantsClose flushed before written sent hx.1.sent Hnext Hmsg valid sends parts whole
    have give (i : ReqId) (r : Wandler.Request) :
        C.toStream.progress i r (v.onWire r.method) true = C.mayGive i r v true := rfl
    rw [give] at finish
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
  icases uploadUnsent_stream config C V u reader w st dates target c config.RequestSeconds' n r
    r.wantsClose $$ Hunsent with ⟨Hstream, Hback⟩
  iunfold ownResponseStream at Hstream
  iNamed Hstream
  wp_auto
  ihave Hunsent := Hback $$ [Hclosing Hstarted Hlost Hcount Hdates]
  · unfold ownResponseStream; iframe
  wp_apply wp_Upload_settle config C V u reader w st dates target c config.RequestSeconds' n r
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
    wp_apply wp_refuse config C V c config.Log' dates n why $$ [$Hinv $Hlog $Hdates $Hrefused] as -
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
      iprop(V.inv ∗ V.own c rs ss ∗
        C.early ⟨tcpConn GF c, n⟩ { r with body := got } (v.onWire r.method))
      (fun _ => iprop(True)) c config.Log' e w dates true flushed r v valid
      (fun head body renders => by
        iintro %Φ ⟨#Hinv, Hc, Hearly⟩ HΦ
        wp_apply V.early c rs buf ss head body go!"" n told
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
      simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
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
      iprop(V.inv ∗ V.own c x.rs x.ss ∗
        C.progress ⟨tcpConn GF c, n⟩ { r with body := all } (v.onWire r.method) true)
      (fun bytes => V.own c x.rs (x.ss ++ bytes))
      c config.Log' e w dates closing flushed r v valid
      (fun head body renders => by
        have write := V.toHttp1Conn.wp_WriteParts c x.rs x.buf x.ss [] head
          body go!"" [] n x.told (.ok { r with body := all }) (v.onWire r.method) true
          (fun _ => rfl) hx.1.sent (by rw [List.append_nil]; exact renders) Hnext Hmsg
        rw [show C.toStream.owed ⟨tcpConn GF c, n⟩ (v.onWire r.method) true
          (.ok { r with body := all }) = C.progress ⟨tcpConn GF c, n⟩ { r with body := all }
            (v.onWire r.method) true from rfl] at write
        simp only [List.append_nil] at write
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

/-- `serveUploadRequests` serves the requests of a connection of HTTP/1.1 on which `first` has arrived, and on
which nothing was sent. -/
theorem wp_serveUploadRequests (R : Qp → IProp GF) (C : UploadContract GF) (config : Config)
    (V : Http1Uploads config.words C) (γs : ServerNames) (s conn : Loc) (c : w64) (q : Qp)
    (h : GoInterfaceOk) (reader : Loc) (first : Bytes) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler ∗
        V.inv ∗ isUploadHandler R C h ∗ isLog config.Log' ∗
        isServer γs R s ∗ ownStarted γs conn c q ∗ R q ∗
        V.own c first [] ∗ beforeHead config reader first ∗
        pending config.words C.toStream (tcpConn GF c) first 0 }}
      (App (App (App (App
        (Val (s @!! go.GoType.PointerType server.ty @!! go!"serveUploadRequests")) (Val #conn))
        (Val #(interface.ok h))) (Val #config)) (Val #reader))
    {{ RET #(); ownStarted γs conn c q ∗ R q }} := by
  wp_start as ⟨#Hinv, #Hhandler, #Hlog, #Hserver, Hstarted, HR, Hc, Hreader, Hpending⟩
  unfold needMore complete
  ihave #Hnumber : isConn conn c $$ [Hstarted]
  · unfold ownStarted; icases Hstarted with ⟨#H, -⟩; iexact H
  ihave #Hconn := Hnumber
  iunfold isConn at Hconn
  wp_auto
  wp_apply wp_RemoteAddr as %addr -
  ihave Hdates : (ownDateCache dates_ptr : IProp GF) $$ [dates]
  · unfold ownDateCache
    iexists _, _
    iframe
    ipureintro; exact .inl rfl
  irename «$r0» => Hstream
  generalize «$r0_ptr» = st at *
  icases typedPointsto_not_null_dup _ _ _ $$ Hstream with ⟨Hstream, %HstNull⟩
  iStructNamed Hstream
  irename: named "_" _ => Hempty
  iclear Hempty
  ipersist conn
  ipersist dates
  ihave #Hst : (isResponseStream st c dates_ptr : IProp GF) $$ []
  · unfold isResponseStream named; iframe #
  ihave Hcount := ownCount_intro $$ [$status $sent]
  ihave HI : (∃ (buf : Bytes) (n : Nat),
      "Hreader" ∷ beforeHead config reader buf ∗
      "Hline" ∷ onLine config C V c buf n false ∗
      "Hstream" ∷ ownAnyStream st dates_ptr ∗
      "Hstarted" ∷ ownStarted γs conn c q ∗
      "HR" ∷ R q : IProp GF)
      $$ [Hreader Hc Hpending closing started lost Hcount Hdates Hstarted HR]
  · iexists first, 0
    iframe
    isplitl [Hc Hpending]
    · unfold onLine
      iexists first, []
      iframe Hc Hpending
      ipureintro; exact Spoken.start _
    · unfold ownAnyStream ownResponseStream
      iexists false, false, false
      iframe
  wp_for HI
  wp_apply wp_requestReader_head config reader buf $$ Hreader as %verdict %request Hhead
  icases Hhead with (⟨⟨%Hverdict, %Hmore⟩, Hreader⟩ | ⟨%why, %Hverdict, %Hbad⟩ |
    ⟨%r, %Hverdict, Hr, Hparts⟩)
  · -- the head has not arrived
    subst Hverdict
    wp_auto
    wp_apply wp_requestReader_isEmpty_head config $$ Hreader as %empty Hreader
    wp_apply wp_server_read γs R iprop(V.inv ∗ onLine config C V c buf n false)
      (fun d ok => if ok then onLine config C V c (buf ++ d) n false
        else onLine config C V c buf n false) s conn c q empty
      (wp_Read_onLine config C V c _ buf n false Hmore) $$ [$Hserver $Hstarted $Hinv $Hline]
      as %d %ok ⟨Hstarted, Hread⟩
    cases ok with
    | false =>
      wp_auto
      wp_for_post
      iapply HΦ
      iframe
    | true =>
      simp only [↓reduceIte]
      wp_auto
      wp_apply wp_requestReader_add_head config $$ Hreader as Hreader
      wp_for_post
      unfold named
      iframe
  · -- it is refused
    subst Hverdict
    rw [decide_false_of (refusedWith_ne_needMore why)]
    wp_auto
    rw [decide_false_of (refusedWith_ne_complete why)]
    iunfold ownAnyStream at Hstream
    icases Hstream with ⟨%closing₀, %started₀, %lost₀, Hstream⟩
    iunfold ownResponseStream at Hstream
    irename Hstarted => Hconnected
    iNamed Hstream
    wp_auto
    wp_apply wp_refuse config C V c config.Log' dates_ptr n why $$ [$Hinv $Hlog $Hdates Hline]
      as -
    · unfold uploadRefused
      iunfold onLine at Hline
      icases Hline with ⟨%rs, %ss, Hc, -, %spoken⟩
      iexists rs, buf, ss, false
      iframe Hc
      ipureintro; exact ⟨spoken, Hbad⟩
    wp_for_post
    iapply HΦ
    iframe
  -- the request is served, while its body arrives
  subst Hverdict
  icases inParts_head $$ Hparts with %head
  have noBody : r.body = [] := by
    obtain ⟨kind, rest, bytes, -, -, read⟩ := head
    obtain ⟨_, _, _, _, _, _, -, -, -, -, -, -, noBody, -⟩ := readRequestHead_iff.1 read
    exact noBody
  iunfold ownRequest at Hr
  icases Hr with ⟨%reqFields, %oldAddr, Hr, HreqFields⟩
  wp_auto
  wp_apply wp_serveUpload R C config V γs s conn c q h reader st dates_ptr request r buf n noBody
    HstNull $$ [$Hinv $Hhandler $Hlog $Hserver $Hnumber $Hst $Hstream Hr HreqFields $Hparts $Hline
      $HR] as %more ⟨HR, Hnext⟩
  · unfold ownRequest
    iexists reqFields, addr
    iframe
  cases more with
  | false =>
    wp_auto
    wp_for_post
    iapply HΦ
    iframe
  | true =>
    simp only [↓reduceIte]
    icases Hnext with ⟨%rest, %next, Hstream, Hreader, Hline⟩
    wp_auto
    wp_apply wp_SetReadDeadline
    wp_for_post
    unfold named
    iframe

/-- `serveUploadConn` serves a connection on which nothing has arrived, and closes it. -/
theorem wp_serveUploadConn (R : Qp → IProp GF) (C : UploadContract GF) (config : Config)
    (V : Http1Uploads config.words C) (γs : ServerNames) (s conn : Loc) (c : w64) (q : Qp) (h : GoInterfaceOk) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler ∗
        V.inv ∗ isUploadHandler R C h ∗ isLog config.Log' ∗
        isServer γs R s ∗ ownStarted γs conn c q ∗ R q ∗
        V.own c [] [] }}
      (App (App (App (Val (s @!! go.GoType.PointerType server.ty @!! go!"serveUploadConn"))
        (Val #conn)) (Val #(interface.ok h))) (Val #config))
    {{ RET #(); (True : IProp GF) }} := by
  wp_start as ⟨#Hinv, #Hhandler, #Hlog, #Hserver, Hstarted, HR, Hc⟩
  ihave #Hnumber : isConn conn c $$ [Hstarted]
  · unfold ownStarted; icases Hstarted with ⟨#H, -⟩; iexact H
  wp_apply wp_with_defer as %defer defer
  have close := V.close c
  iunfold isConn at Hnumber
  wp_auto
  wp_apply wp_SetReadDeadline
  wp_apply wp_newReader_head as %reader Hreader
  wp_apply wp_serveUploadRequests R C config V γs s conn c q h reader []
    $$ [$Hinv $Hhandler $Hlog $Hserver $Hstarted $HR $Hc $Hreader] as ⟨Hstarted, HR⟩
  · iapply pending_more; exact parseRequest_nil
  wp_apply wp_server_finish γs R V.inv s conn c q close $$ [$Hinv $Hserver $Hstarted $HR]
  iapply HΦ; itrivial

/-- `ServeUploads` keeps the contract, whatever the application, and returns when no handler runs. -/
theorem wp_ServeUploads : ServeUploads.spec (GF := GF) := by
  intro R _ C l h config
  wp_start as ⟨#Hh, #Hlog, #Hinv, HR⟩
  unfold uploadInv
  icases Hinv with ⟨%γ, #Hinv⟩
  rw [← words_full]
  wp_auto
  wp_apply wp_withDefaults
  wp_apply wp_newServer R $$ [$HR] as %s %γs ⟨#Hserver, Hserving⟩
  ihave HI : ("Hserving" ∷ ownServing γs : IProp GF) $$ [Hserving]
  · iexact Hserving
  wp_for HI
  wp_apply wp_upload_Accept config.full.words C γ l _ $$ Hinv as %c %ok Hc
  cases ok with
  | false =>
    wp_auto
    wp_for_post
    wp_apply wp_server_stop γs R s $$ [$Hserver $Hserving] as HR
    iapply HΦ $$ HR
  | true =>
    simp only [↓reduceIte]
    wp_auto
    wp_apply wp_server_start γs R s c $$ [$Hserver $Hserving] as %conn %q ⟨Hserving, Hstarted, HR⟩
    wp_apply wp_fork $$ [Hc Hstarted HR]
    · have serves := wp_serveUploadConn R C config.full
        (Http1Uploads.ofUpload config.full.words C γ) γs s conn c q h
      rw [show config.full.Log' = config.Log' from rfl, Http1Uploads.ofUpload_inv,
        Http1Uploads.ofUpload_own] at serves
      wp_apply serves $$ [$Hinv $Hh $Hlog $Hserver $Hstarted $HR $Hc]
      ipureintro; simp
    wp_for_post
    iframe

end github_com.iasakura.wandler

end proof

end Perennial
