/-
`Serve` meets its specification (`Wandler/Spec/Serve.lean`).

`serveConn` owns its connection. At the start of each round of its loop, the reader has what follows
the requests that it has answered (`Left`), the bytes sent are the responses to those requests, and
`100 Continue` if the client of the next one was told to go on (`Sent`), and for each request in the
reader it has what the contract gives (`pending`). It also has a share of what the handlers use,
from `server.start` to `server.finish` (`Wandler/Proof/Server.lean`).
-/
module

public import Wandler.Http.Loop
public import Wandler.Proof.Conn
public import Wandler.Proof.Date
public import Wandler.Proof.Log
public import Wandler.Proof.Expect
public import Wandler.Proof.Flush
public import Wandler.Proof.Reader
public import Wandler.Proof.Render
public import Wandler.Proof.Server
public import Wandler.Proof.StreamHandler
public import Wandler.Spec.Serve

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

/-! ## Serving a connection -/

/-- What the contract gives for the messages of `buf`, the first of which is number `n`. -/
def pending (limits : Limits) (C : StreamContract GF) (c : Conn) (buf : Bytes) (n : Nat) :
    IProp GF :=
  iprop([∗list] k ↦ m ∈ requests limits buf, C.given ⟨c, n + k⟩ m)

omit [HasExt tcpExt] sem package_sem in
theorem pending_more (limits : Limits) (C : StreamContract GF) (c : Conn) {buf : Bytes} (n : Nat)
    (h : Wandler.parseRequest limits buf = .more) : ⊢ pending limits C c buf n := by
  rw [pending, show requests limits buf = [] from messages_more parseRequest_stable h]
  iapply BigSepL.bigSepL_nil.2
  itrivial

omit [HasExt tcpExt] sem package_sem in
theorem pending_done (limits : Limits) (C : StreamContract GF) (c : Conn) {buf rest : Bytes}
    {r : Wandler.Request} (n : Nat)
    (h : Wandler.parseRequest limits buf = .done r rest) :
    pending limits C c buf n ⊢ C.queued ⟨c, n⟩ r ∗ pending limits C c rest (n + 1) := by
  rw [pending, show requests limits buf = .ok r :: requests limits rest from
      messages_done parseRequest_stable h]
  iintro H
  icases BigSepL.bigSepL_cons.1 $$ H with ⟨Hr, Hrest⟩
  isplitl [Hr]
  · rw [Nat.add_zero, StreamContract.given]; iexact Hr
  · unfold pending
    iapply BigSepL.bigSepL_mono (fun {k m} _ => by
      rw [show n + 1 + k = n + (k + 1) by omega]) $$ Hrest

omit [HasExt tcpExt] in
/-- A handler for `C` does not panic, so `callHandler` returns true, and never calls `logPanic`. -/
theorem wp_callHandler (R : Qp → IProp GF) (C : OrderedContract GF) (h : GoInterfaceOk) (w p : Loc)
    (i : ReqId) (r : Wandler.Request) (q : Qp) :
    {{ isHandlerUsing R C.pre C.post h ∗ ownRequest p r ∗ ownWriter w .initial ∗ C.pre i r ∗ R q }}
      (App (App (App (Val (@! callHandler)) (Val #(interface.ok h))) (Val #w)) (Val #p))
    {{ (v : Response), RET #true; ownWriter w v ∗ ⌜v.Valid⌝ ∗ C.post i r v ∗ R q }} := by
  wp_start as ⟨#Hh, Hr, Hw, Hpre, HR⟩
  unfold isHandlerUsing
  wp_auto
  wp_apply wp_with_defer_recover as %defer %pnc defer pnc
  wp_apply Hh $$ [$Hr $Hw $Hpre $HR] as %v Hv
  wp_apply wp_recoverPanic $$ [$pnc] as pnc
  iapply HΦ $$ Hv

omit [HasExt tcpExt] in
/-- `wp_callHandler`, for a handler that may call `Flush`. -/
theorem wp_callHandler_stream (R : Qp → IProp GF) (pre : ReqId → Wandler.Request → IProp GF)
    (progress : ReqId → Wandler.Request → Response → Bool → IProp GF) (h : GoInterfaceOk)
    (w p : Loc) (i : ReqId) (r : Wandler.Request) (q : Qp) (taken : Option Response → IProp GF)
    (lost : IProp GF) :
    {{ isStreamHandler R pre progress h ∗ ownRequest p r ∗ ownStreamWriter taken false w .initial ∗
        canFlush progress i r taken lost w ∗ pre i r ∗ R q }}
      (App (App (App (Val (@! callHandler)) (Val #(interface.ok h))) (Val #w)) (Val #p))
    {{ RET #true;
        ((∃ (v : Response) (flushed : Bool), ownStreamWriter taken flushed w v ∗ ⌜v.Valid⌝ ∗
            progress i r v true) ∨ lost) ∗ R q }} := by
  wp_start as ⟨#Hh, Hr, Hw, #Hflush, Hpre, HR⟩
  unfold isStreamHandler
  wp_auto
  wp_apply wp_with_defer_recover as %defer %pnc defer pnc
  wp_apply Hh $$ [$Hr $Hw $Hflush $Hpre $HR] as Hv
  wp_apply wp_recoverPanic $$ [$pnc] as pnc
  iapply HΦ $$ Hv

omit [HasExt tcpExt] in
theorem wp_refusal (why : Refusal) :
    {{ (True : IProp GF) }}
      (App (Val (@! refusal)) (Val #(refusedWith why)))
    {{ RET #((Response.refusal why).body : GoString); (True : IProp GF) }} := by
  wp_start as -
  unfold headTooLong bodyTooLong
  wp_auto
  cases why with
  | malformed =>
    rw [decide_false_of (show refusedWith .malformed ≠ W64 431 by decide)]
    wp_auto
    rw [show (Response.refusal .malformed).body = go!"Bad Request\n" by decide]
    iapply HΦ; itrivial
  | headTooLong =>
    rw [decide_true_of (show refusedWith .headTooLong = W64 431 by decide)]
    wp_auto
    rw [show (Response.refusal .headTooLong).body = go!"Request Header Fields Too Large\n" by
      decide]
    iapply HΦ; itrivial
  | bodyTooLong =>
    rw [decide_false_of (show refusedWith .bodyTooLong ≠ W64 431 by decide)]
    wp_auto
    rw [show (Response.refusal .bodyTooLong).body = go!"Content Too Large\n" by decide]
    iapply HΦ; itrivial

/-- `serveRequests` lends the handler the share of the connection, and has it again when it returns.
The bytes `first` have arrived on the connection, the reader has them, and nothing was sent. `K` is
what the invariant of the server gives for a connection of HTTP/1.1. -/
theorem wp_serveRequests (R : Qp → IProp GF) (C : StreamContract GF) (config : Config)
    (K : Http1Conn config.words C) (γs : ServerNames) (s conn : Loc) (c : w64) (q : Qp)
    (h : GoInterfaceOk) (p : Loc) (first : Bytes) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler ∗ K.inv ∗
        isStreamHandler R C.pre C.mayGive h ∗ isLog config.Log' ∗ isServer γs R s ∗
        ownStarted γs conn c q ∗ R q ∗ K.own c first [] ∗ ownReader config p first ∗
        pending config.words C (tcpConn GF c) first 0 }}
      (App (App (App (App
        (Val (s @!! go.GoType.PointerType server.ty @!! go!"serveRequests")) (Val #conn))
        (Val #(interface.ok h))) (Val #config)) (Val #p))
    {{ RET #(); ownStarted γs conn c q ∗ R q }} := by
  wp_start as ⟨#Hinv, #Hhandler, #Hlog, #Hserver, Hstarted, HR, Hc, Hreader, Hpending⟩
  unfold needMore complete
  ihave #Hnumber : isConn conn c $$ [Hstarted]
  · unfold ownStarted; icases Hstarted with ⟨#H, -⟩; iexact H
  unfold isConn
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
  ihave HI : (∃ (buf rs ss : GoString) (n : Nat) (told checked : Bool),
      "checked" ∷ checked_ptr ↦ checked ∗
      "Hreader" ∷ ownReader config p buf ∗
      "Hstream" ∷ ownAnyStream st dates_ptr ∗
      "Hc" ∷ K.own c rs ss ∗
      "Hpending" ∷ pending config.words C (tcpConn GF c) buf n ∗
      "%Hleft" ∷ ⌜Left config.words rs buf n⌝ ∗
      "%Hss" ∷ ⌜Sent config.words rs buf ss n told⌝ ∗
      "%Htold" ∷ ⌜told = true → checked = true⌝ : IProp GF)
      $$ [checked Hreader closing started lost Hcount Hdates Hc Hpending]
  · iexists first, first, [], 0, false, false
    iframe
    isplitl
    · unfold ownAnyStream ownResponseStream
      iexists false, false, false
      iframe
    ipureintro
    exact ⟨⟨[], rfl, fun _ => rfl⟩, ⟨⟨[], rfl, fun _ _ => rfl, fun _ _ => rfl⟩, by simp⟩, by simp⟩
  wp_for HI
  iunfold ownAnyStream at Hstream
  icases Hstream with ⟨%closing₀, %started₀, %lost₀, Hstream⟩
  have Hnext := Hleft.next?
  wp_apply wp_requestReader_next config $$ Hreader as %verdict %request Hparsed
  cases Hparse : Wandler.parseRequest config.words buf with
  | more =>
    icases Hparsed with ⟨%Hverdict, Hreader⟩
    subst Hverdict
    wp_auto
    wp_apply wp_requestReader_waiting config $$ Hreader as %next Hwaiting
    -- the client is told to go on, if it may wait for that and has not been told yet
    wp_bind (If (If (Val _) _ _) _ _)
    iapply wp_wand (Φ := fun answer => iprop(⌜answer = breakVal⌝ ∨ (⌜answer = executeVal⌝ ∗
        ∃ (told checked : Bool) (ss : GoString),
          checked_ptr ↦ checked ∗ c_ptr ↦ conn ∗ ownReader config p buf ∗
          K.own c rs ss ∗
          ⌜Sent config.words rs buf ss n told ∧ (told = true → checked = true)⌝)))
      $$ [Hwaiting checked next c Hc]
    · cases checked with
      | true =>
        wp_auto
        iright
        isplitr
        · ipureintro; rfl
        iexists told, true, ss
        iframe checked c Hc
        isplitl
        · icases Hwaiting with (⟨-, Hreader⟩ | ⟨%r, -, Hr, Hback⟩)
          · iexact Hreader
          · iapply Hback $$ Hr
        ipureintro; exact ⟨Hss, Htold⟩
      | false =>
      icases Hwaiting with (⟨%Hnull, Hreader⟩ | ⟨%r, ⟨%Hnull, %Hexpects⟩, Hr, Hback⟩)
      · subst Hnull
        wp_auto
        iright
        isplitr
        · ipureintro; rfl
        iexists told, false, ss
        iframe checked c Hc Hreader
        ipureintro; exact ⟨Hss, Htold⟩
      wp_auto
      rw [decide_false_of Hnull]
      wp_auto
      wp_apply wp_expectsContinue $$ [$Hr] as Hr
      ihave Hreader := Hback $$ Hr
      cases Hwaits : r.expectsContinue with
      | false =>
        wp_auto
        iright
        isplitr
        · ipureintro; rfl
        iexists told, true, ss
        iframe checked c Hc Hreader
        ipureintro; exact ⟨Hss, fun _ => rfl⟩
      | true =>
        obtain rfl : told = false := by
          cases told with
          | false => rfl
          | true => exact (Htold rfl).symm
        wp_auto
        rw [show continueResponse = #(Wandler.continueResponse : GoString) by
          unfold continueResponse; congr 1]
        wp_apply K.writeContinue c rs buf ss n Hss (Hexpects.trans Hwaits) $$ [$Hinv $Hc]
          as %ok Hc
        cases ok with
        | false =>
          wp_auto
          ileft; ipureintro; rfl
        | true =>
          simp only [↓reduceIte]
          wp_auto
          iright
          isplitr
          · ipureintro; rfl
          iexists true, true, _
          iframe checked c Hc Hreader
          ipureintro; exact ⟨Hss.tell (Hexpects.trans Hwaits), fun _ => rfl⟩
    clear Hss Htold
    iintro %answer (%Hanswer | ⟨%Hanswer, %told, %checked, %ss, checked, c, Hreader, Hc,
      ⟨%Hss, %Htold⟩⟩)
    · subst Hanswer
      wp_auto
      wp_for_post
      iapply HΦ
      iframe
    subst Hanswer
    wp_auto
    wp_apply wp_requestReader_missing config $$ Hreader as %missing Hreader
    by_cases Hmany : 16384 < uint.nat missing
    · -- the rest of a body that is known to be long
      rw [decide_true_of (by word)]
      wp_auto
      wp_apply K.wp_ReadFull c _ rs ss $$ [$Hinv $Hc] as %d %ok Hread
      cases ok with
      | false =>
        wp_auto
        wp_for_post
        iapply HΦ
        iframe
      | true =>
      simp only [↓reduceIte]
      icases Hread with ⟨Hc, Hgiven⟩
      wp_auto
      wp_apply wp_requestReader_add config $$ Hreader as Hreader
      wp_for_post
      iframe
      obtain ⟨Hlen, Hnew⟩ := Hleft.newRequests Hparse d
      iexists buf ++ d, rs ++ d, ss, n, told, checked
      rw [Hnew, Hlen]
      unfold pending ownAnyStream
      iframe
      isplitl [Hstream]
      · iexists closing₀, started₀, lost₀
        iexact Hstream
      ipureintro; exact ⟨Hleft.recv d, Hss.recv d, Htold⟩
    rw [decide_false_of (by word)]
    wp_auto
    wp_apply wp_requestReader_isEmpty config $$ Hreader as Hreader
    wp_apply wp_server_read γs R _ _ s conn c q _ (K.wp_Read c _ rs ss)
      $$ [$Hinv $Hserver $Hstarted $Hc]
      as %d %ok ⟨Hstarted, Hread⟩
    cases ok with
    | false =>
      wp_auto
      wp_for_post
      iapply HΦ
      iframe
    | true =>
      simp only [↓reduceIte]
      icases Hread with ⟨Hc, Hgiven⟩
      wp_auto
      wp_apply wp_requestReader_add config $$ Hreader as Hreader
      wp_for_post
      iframe
      obtain ⟨Hlen, Hnew⟩ := Hleft.newRequests Hparse d
      iexists buf ++ d, rs ++ d, ss, n, told, checked
      rw [Hnew, Hlen]
      unfold pending ownAnyStream
      iframe
      isplitl [Hstream]
      · iexists closing₀, started₀, lost₀
        iexact Hstream
      ipureintro; exact ⟨Hleft.recv d, Hss.recv d, Htold⟩
  | bad why =>
    icases Hparsed with %Hverdict
    subst Hverdict
    rw [decide_false_of (refusedWith_ne_needMore why)]
    wp_auto
    rw [decide_false_of (refusedWith_ne_complete why)]
    wp_auto
    wp_apply wp_refusedEntry as %e -
    wp_apply wp_refusal why
    unfold refusedWith
    -- `renderResponse` adds the type, so the server passes the response without it.
    let bare : Response := { Response.refusal why with fields := [] }
    ihave Hnil : (slice.nil ↦* bare.fields.map Wandler.Field.toGo : IProp GF) $$ []
    · rw [show bare.fields.map Wandler.Field.toGo = [] from rfl]; iapply ownSlice_nil
    wp_apply wp_unixTime as %now -
    iunfold ownResponseStream at Hstream
    iNamed Hstream
    wp_apply wp_dateCache_at $$ Hdates as -
    wp_apply wp_renderResponse (uint.nat now) bare slice.nil _ true false
      (by cases why <;> decide) $$ Hnil as %head %body ⟨%Hbytes, -⟩
    have Hrefused : bare.render (uint.nat now) true =
        (Response.refusal why).render (uint.nat now) true := by cases why <;> rfl
    rw [Hrefused] at Hbytes
    have Hmsg : (requests config.words buf)[0]? = some (.error why) := by
      rw [show requests config.words buf = [.error why] from
        messages_bad parseRequest_stable Hparse]; rfl
    wp_apply K.wp_WriteBoth c rs buf ss [] head body [] n told
      (.error why) (.refusal why) true (fun _ => rfl) Hss
      (by rw [List.append_nil, Hbytes]; exact renders_refusal why _) (Hnext.trans Hmsg) Hmsg
      $$ [$Hinv Hc] as %ok -
    · rw [List.append_nil]
      iframe
      unfold StreamContract.owed; ipureintro; rfl
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as -
    wp_apply wp_sentBytes as %size -
    wp_apply wp_conclude $$ Hlog
    wp_for_post
    iapply HΦ
    iframe
  | done r rest =>
    icases Hparsed with ⟨%Hverdict, Hr, Hreader⟩
    subst Hverdict
    have Hmsg : (requests config.words buf)[0]? = some (.ok r) := by
      rw [show requests config.words buf = .ok r :: requests config.words rest from
        messages_done parseRequest_stable Hparse]; rfl
    wp_auto_lc 1
    wp_apply wp_wantsClose $$ [$Hr] as Hr
    unfold ownRequest
    icases Hr with ⟨%reqFields, %-, Hr, HreqFields⟩
    wp_auto
    wp_apply wp_startEntry as %e -
    icases pending_done config.words C (tcpConn GF c) n Hparse
      $$ Hpending with ⟨Hqueued, Hpending⟩
    imod K.turn c rs buf ss n told r Hss (Hnext.trans Hmsg) $$ Hinv Hc Hqueued Hlc1
      with ⟨Hc, Hpre⟩
    irename «$r0» => Hw
    generalize «$r0_ptr» = w at *
    wp_apply wp_responseStream_start $$ Hstream as Hstream
    irename stream => Hstream_ptr
    iStructNamed Hw
    irename: named "_" _ => Hempty
    iclear Hempty
    -- where `Flush` sends to
    have Hsends : decide (r.method ≠ ascii "HEAD" ∧ r.proto = ascii "HTTP/1.1") =
        (!decide (r.method = go!"HEAD") && decide (r.proto = go!"HTTP/1.1")) := by
      rw [show ascii "HEAD" = go!"HEAD" by decide, show ascii "HTTP/1.1" = go!"HTTP/1.1" by decide,
        Bool.decide_and, decide_not]
    wp_join (v := #(decide (r.method ≠ ascii "HEAD" ∧ r.proto = ascii "HTTP/1.1"))) at
      (if: _ then _ else #false) with [headOnly Hr r]
    · rw [Hsends]
      cases decide (r.method = go!"HEAD") with
      | true => wp_auto; iframe; ipureintro; rfl
      | false => wp_auto; iframe; ipureintro; rfl
    wp_join iprop("Htarget" ∷ structFieldRef ResponseWriter go!"stream" w ↦
        (if r.method ≠ ascii "HEAD" ∧ r.proto = ascii "HTTP/1.1" then st else null) ∗
        "Hstream_ptr" ∷ stream_ptr ↦ st ∗ "w" ∷ w_ptr ↦ w)
      with [stream Hstream_ptr w] as ⟨Htarget, Hstream_ptr, w⟩
    · have sends : r.method ≠ ascii "HEAD" ∧ r.proto = ascii "HTTP/1.1" := by assumption
      rw [ite_eq_left sends]
      iframe
    · have whole : ¬(r.method ≠ ascii "HEAD" ∧ r.proto = ascii "HTTP/1.1") := by assumption
      rw [ite_eq_right whole]
      iframe
    clear Hsends
    ipersist Htarget
    ipersist link
    let taken := streamTaken K st dates_ptr c rs ss r r.wantsClose
    let lost : IProp GF := ownResponseStream st dates_ptr r.wantsClose true true
    ihave #Hflush : canFlush C.mayGive ⟨tcpConn GF c, n⟩ r taken lost w $$ []
    · iapply wp_ResponseWriter_Flush K st dates_ptr _ w c rs buf ss n told r r.wantsClose Hss
        (Hnext.trans Hmsg) Hmsg HstNull rfl $$ Hinv Hst Htarget link
    wp_apply wp_callHandler_stream R C.pre C.mayGive h w request ⟨tcpConn GF c, n⟩ r q taken lost
      $$ [$Hhandler Hr HreqFields status fields first body flushed Hstream Hc $Hflush $Hpre $HR]
      as ⟨Hafter, HR⟩
    · isplitl [Hr HreqFields]
      · unfold ownRequest
        iexists reqFields, addr
        iframe
      unfold ownStreamWriter ownWriterAfter Response.initial
      iexists [], []
      isplitr
      · ipureintro; rfl
      isplitr [Hstream Hc]
      · iexists slice.nil
        iframe
        rw [List.map_nil]
        isplitl [first body]
        · unfold ownBody
          iexists go!"", slice.nil, []
          iframe
          isplitl []
          · iapply ownSlice_nil
          isplitl []
          · iapply ownSliceCap_nil
          ipureintro; rfl
        isplitl []
        · iapply ownSlice_nil
        · iapply ownSliceCap_nil
      · simp only [Bool.false_eq_true, ↓reduceIte]
        isplitr
        · ipureintro; trivial
        rw [show taken none = _ from streamTaken_none K st dates_ptr c rs ss r r.wantsClose]
        iframe
    icases Hafter with (⟨%v, %flushed, Hw, %Hvalid, Hprogress⟩ | Hlost)
    rotate_left
    · -- the client is gone
      unfold lost
      iunfold ownResponseStream at Hlost
      iNamed Hlost
      wp_auto
      wp_apply wp_finish_lost st dates_ptr w r.wantsClose
        $$ [Hclosing Hstarted Hlost Hcount Hdates] as Hstream
      · unfold ownResponseStream; iframe
      iunfold ownResponseStream at Hstream
      iNamed Hstream
      iunfold ownCount at Hcount
      icases Hcount with ⟨%said, %count, Hsaid, Hcount⟩
      wp_auto
      wp_apply wp_conclude $$ Hlog
      wp_for_post
      iapply HΦ
      iframe
    unfold ownStreamWriter taken
    icases Hw with ⟨%before, %written, %Hwhole, Hw, Htaken⟩
    ihave Htaken : iprop(∃ (started : Bool) (sent : Bytes),
        ⌜PartsSent v r.wantsClose started before sent ∧ (started = true → sendsParts r v = true)⌝ ∗
        ownResponseStream st dates_ptr r.wantsClose started false ∗ K.own c rs (ss ++ sent))
        $$ [Htaken]
    · cases flushed with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [streamTaken_none]
        icases Htaken with ⟨%none, Htaken⟩
        iexists false, []
        rw [List.append_nil]
        iframe
        ipureintro; exact ⟨⟨none, rfl⟩, fun h => by cases h⟩
      | true =>
        simp only [↓reduceIte]
        rw [streamTaken_some]
        icases Htaken with ⟨%sent, %Hsent, Htaken⟩
        iexists sendsParts r v, sent
        iframe
        ipureintro; exact ⟨Hsent, id⟩
    icases Htaken with ⟨%started, %sent, ⟨%Hsent, %Hparts⟩, Hstream, Hc⟩
    cases started with
    | true =>
      -- the handler has sent parts
      iunfold ownResponseStream at Hstream
      iNamed Hstream
      wp_auto
      wp_apply wp_finish K st dates_ptr w c rs buf ss n told r v r.wantsClose flushed before written
        sent Hss (Hnext.trans Hmsg) Hmsg Hvalid (Hparts rfl) Hsent Hwhole
        $$ [$Hinv $Hst Hclosing Hstarted Hlost Hcount Hdates $Hw $Hc Hprogress]
        as %ok ⟨Hstream, Hc⟩
      · unfold ownResponseStream StreamContract.mayGive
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
        wp_for_post
        iapply HΦ
        iframe
      | true =>
      simp only [↓reduceIte]
      icases Hc with ⟨%bytes, %Hrenders, Hc⟩
      wp_auto
      cases Hclose : r.wantsClose with
      | true =>
        wp_auto
        wp_for_post
        iapply HΦ
        iframe
      | false =>
      wp_auto
      wp_apply wp_server_isStopping γs R s $$ [$Hserver] as %stopping -
      cases stopping with
      | true =>
        wp_auto
        wp_for_post
        iapply HΦ
        iframe
      | false =>
      wp_auto
      wp_apply wp_SetReadDeadline
      wp_for_post
      iframe
      iexists rest, rs, ss ++ bytes, n + 1, false, false
      ihave Hcount := ownCount_intro $$ [$Hsaid $Hcount]
      iframe
      unfold ownAnyStream ownResponseStream
      isplitl
      · iexists false, true, false
        iframe
      ipureintro
      exact ⟨Hleft.done Hparse, Hss.next Hparse Hrenders, by simp⟩
    | false =>
      -- the whole response is sent now
      obtain ⟨rfl, rfl⟩ := Hsent
      rw [List.nil_append] at Hwhole
      subst Hwhole
      iunfold ownResponseStream at Hstream
      iNamed Hstream
      iunfold ownWriterAfter at Hw
      iNamed Hw
      have Hstatus : v.status < 2 ^ 64 := by have := Hvalid.1.2.1; omega
      wp_auto
      -- whether the connection closes after the response
      wp_bind (If (Val #r.wantsClose) _ _)
      iapply wp_wand (Φ := fun answer => iprop(∃ closing : Bool, ⌜answer = #closing⌝ ∗ s_ptr ↦ s))
        $$ [s]
      · cases r.wantsClose with
        | true => wp_auto; iexists true; iframe; ipureintro; rfl
        | false =>
          wp_auto
          wp_apply wp_server_isStopping γs R s $$ [$Hserver] as %stopping -
          iexists stopping; iframe; ipureintro; rfl
      iintro %answer ⟨%closing, %Hanswer, s⟩
      subst Hanswer
      wp_auto
      wp_apply wp_ResponseWriter_content $$ Hbody as Hbody
      wp_apply wp_unixTime as %now -
      wp_apply wp_dateCache_at $$ Hdates as Hdates
      wp_apply wp_renderResponse (uint.nat now) v fields _ closing
        (decide (r.method = go!"HEAD")) Hstatus $$ Hfields as %head %body ⟨%Hbytes, -⟩
      have Hrenders := renders_render (questionOf (.ok r)) (uint.nat now) closing Hvalid
      rw [show (questionOf (.ok r)).method = r.method from rfl] at Hrenders
      rw [show ascii "HEAD" = go!"HEAD" by decide] at Hrenders
      rw [← Hbytes] at Hrenders
      wp_apply K.wp_WriteBoth c rs buf ss [] head body [] n told (.ok r)
        (v.onWire r.method) true (fun _ => rfl) Hss (by rw [List.append_nil]; exact Hrenders)
        (Hnext.trans Hmsg) Hmsg $$ [$Hinv $Hc Hprogress] as %ok Hc
      · unfold StreamContract.owed StreamContract.mayGive
        iexact Hprogress
      wp_apply wp_ResponseWriter_size $$ Hbody as -
      wp_apply wp_sentBytes as %size -
      wp_apply wp_conclude $$ Hlog
      cases ok with
      | false =>
        wp_auto
        wp_for_post
        iapply HΦ
        iframe
      | true =>
      simp only [↓reduceIte]
      icases Hc with ⟨Hc, -⟩
      rw [List.append_nil]
      cases closing with
      | true =>
        wp_auto
        wp_for_post
        iapply HΦ
        iframe
      | false =>
      wp_auto
      wp_apply wp_SetReadDeadline
      wp_for_post
      iframe
      iexists rest, rs, ss ++ (head ++ body), n + 1,
        false, false
      iframe
      unfold ownAnyStream ownResponseStream
      isplitl
      · iexists r.wantsClose, false, false
        iframe
      ipureintro
      exact ⟨Hleft.done Hparse, Hss.next Hparse Hrenders, by simp⟩

/-- `serveConn` serves a connection on which nothing has arrived, and closes it. -/
theorem wp_serveConn (R : Qp → IProp GF) (C : StreamContract GF) (config : Config)
    (K : Http1Conn config.words C) (γs : ServerNames) (s conn : Loc) (c : w64) (q : Qp)
    (h : GoInterfaceOk) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler ∗ K.inv ∗
        isStreamHandler R C.pre C.mayGive h ∗ isLog config.Log' ∗ isServer γs R s ∗
        ownStarted γs conn c q ∗ R q ∗ K.own c [] [] }}
      (App (App (App (Val (s @!! go.GoType.PointerType server.ty @!! go!"serveConn")) (Val #conn))
        (Val #(interface.ok h))) (Val #config))
    {{ RET #(); (True : IProp GF) }} := by
  wp_start as ⟨#Hinv, #Hhandler, #Hlog, #Hserver, Hstarted, HR, Hc⟩
  ihave #Hnumber : isConn conn c $$ [Hstarted]
  · unfold ownStarted; icases Hstarted with ⟨#H, -⟩; iexact H
  unfold isConn
  wp_apply wp_with_defer as %defer defer
  wp_apply wp_SetReadDeadline
  wp_apply wp_newReader as %p Hreader
  wp_apply wp_serveRequests R C config K γs s conn c q h p [] $$
    [$Hinv $Hhandler $Hlog $Hserver $Hstarted $HR $Hc $Hreader] as ⟨Hstarted, HR⟩
  · iapply pending_more; exact parseRequest_nil
  wp_apply wp_server_finish γs R K.inv s conn c q (K.close c) $$ [$Hinv $Hserver $Hstarted $HR]
  iapply HΦ; itrivial

omit go_gctx [GooseSemantics] [GooseInterp] [HasExt tcpExt] in
/-- `withDefaults` computes the limits of the specification. -/
theorem words_full (config : Config) : config.full.words = limitsOf config := by
  unfold Config.full Config.words limitsOf
  congr 1 <;> dsimp only <;> split <;> rfl

/-- `Serve` keeps the contract, whatever the application, for handlers that may call `Flush`. -/
theorem wp_Serve_stream : Serve.stream_spec (GF := GF) := by
  intro R _ C l h config
  wp_start as ⟨#Hh, #Hlog, #Hinv, HR⟩
  unfold streamInv
  icases Hinv with ⟨%γ, #Hinv⟩
  rw [← words_full]
  wp_auto
  wp_apply wp_withDefaults
  wp_apply wp_newServer R $$ [$HR] as %s %γs ⟨#Hserver, Hserving⟩
  ihave HI : ("Hserving" ∷ ownServing γs : IProp GF) $$ [Hserving]
  · iexact Hserving
  wp_for HI
  wp_apply wp_Accept config.full.words C γ l _ $$ Hinv as %c %ok Hc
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
    · have serves := wp_serveConn R C config.full
        (Http1Conn.ofInv config.full.words C γ) γs s conn c q h
      rw [Http1Conn.ofInv_inv, Http1Conn.ofInv_own, show config.full.Log' = config.Log' from rfl]
        at serves
      wp_apply serves $$ [$Hinv $Hh $Hlog $Hserver $Hstarted $HR $Hc]
      ipureintro; simp
    wp_for_post
    iframe

/-- `Serve` keeps the contract, whatever the application, and returns when no handler runs. -/
theorem wp_Serve_returns : Serve.returns_spec (GF := GF) := by
  intro R _ C l h config
  iintro %Φ ⟨#Hpkg, #Hh, #Hlog, #Hinv, HR⟩ HΦ
  unfold httpInv
  iapply wp_Serve_stream R C.onWire.toStream l h config $$ [HR] HΦ
  ihave #Hh' := OrderedContract.isStreamHandler R C h $$ Hh
  iframe HR
  iframe #

/-- `Serve` keeps the contract, whatever the application. -/
theorem wp_Serve : Serve.spec (GF := GF) := by
  intro C l h config
  iintro %Φ ⟨#Hpkg, #Hh, #Hlog, #Hinv⟩ HΦ
  iapply wp_Serve_returns (fun _ => iprop(True)) C l h config $$ [] HΦ
  ihave #Hh' := isHandler_using C.pre C.post h $$ Hh
  iframe #

end github_com.iasakura.wandler

end proof

end Perennial
