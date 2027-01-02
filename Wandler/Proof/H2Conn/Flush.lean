/-
`Flush` on a connection of HTTP/2 (`h2flush.go`).

The goroutine of a handler sends what the handler has written, and waits until all of it has left.
Meanwhile the connection has what permits the server to send the response, because the goroutine that
reads sends more of it when a window grows. When `Flush` returns true, the handler has it back
(`Turn`, `Wandler/Proof/H2Conn/Turn.lean`).

* `partsTaken`: what the server has between two calls of `Flush`.
* `wp_h2Link_sendPart`: the handler gives a part.
* `wp_h2Link_drain`: the handler waits until it has left.
* `wp_ResponseWriter_Flush_http2`: `Flush` does what the handler expects (`canFlush`).
* `wp_h2Conn_end`: the handler has returned, and the rest of the response leaves.

The theorems say nothing of how long `Flush` waits. That it ends is shown by tests.
-/
module

public import Wandler.Proof.H2Conn.LinkInv
public import Wandler.Proof.Serve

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
variable (config : Config) (C : PartsContract GF)

namespace github_com.iasakura.wandler

variable (W : Http2Conn config.words H2.hpack C) (c : w64)

open github_com.mit_pdos.perennial.goose.model.strings (wp_string_len)

/-! ## The stream of a handler -/

/-- `answering` returns the stream that waits for the handler of `job`, if there is one. -/
theorem wp_h2Conn_answering (p job : Loc) (v : h2Conn) (stream : w64) (headOnly : Bool)
    (all : List H2.Kept) (heard : List (Nat × Except Refusal Wandler.Request)) :
    {{ p ↦ v ∗ ownStreams config C W c heard v.streams' all ∗ isJob job stream headOnly }}
      (App (Val (p @!! go.GoType.PointerType h2Conn.ty @!! go!"answering")) (Val #job))
    {{ (st : Loc), RET #st; p ↦ v ∗
        ((⌜st = null⌝ ∗ ownStreams config C W c heard v.streams' all) ∨
          ∃ (front : List H2.Kept) (kept : H2.Kept) (back : List H2.Kept) (sv : h2Stream),
            ⌜st ≠ null ∧ all = front ++ kept :: back ∧ kept.stream = uint.nat stream ∧
              KeepsStream sv kept ∧ sv.progress' = W64 4 ∧ sv.job' = job⌝ ∗
            st ↦ sv ∗ ownProgress config C W c heard sv kept kept.progress ∗
            ownOthers config C W c heard v.streams' st front back) }} := by
  wp_start as ⟨Hp, Hstreams, #HisJob⟩
  iunfold isJob at HisJob
  icases HisJob with ⟨#Hstream, -⟩
  unfold handling
  wp_auto
  wp_apply wp_h2Conn_find config C W c p v stream all heard $$ [$Hp $Hstreams] as %st ⟨Hp, Hfound⟩
  icases Hfound with (⟨%absent, Hstreams⟩ | ⟨%front, %kept, %back, %found, Hst, Hothers⟩)
  · obtain ⟨rfl, -⟩ := absent
    wp_auto
    iapply HΦ
    iframe Hp
    ileft
    iframe Hstreams
    ipureintro; rfl
  obtain ⟨notNull, rfl, isStream⟩ := found
  iunfold ownKept at Hst
  icases Hst with ⟨%sv, Hst, %keeps, Hmessage⟩
  rw [decide_false_of notNull]
  wp_auto
  -- The stream waits for another handler, or for none.
  have leave : ∀ sv' : h2Stream, sv' = sv →
      st ↦ sv' ∗ ownProgress config C W c heard sv kept kept.progress ∗
        ownOthers config C W c heard v.streams' st front back ⊢
      ownStreams config C W c heard v.streams' (front ++ kept :: back) := fun sv' isSv => by
    subst isSv
    iintro ⟨Hst, Hmessage, Hothers⟩
    iapply ownOthers_put config C W c heard v.streams' st front back kept
    iframe Hothers
    iapply ownKept_intro config C W c keeps
    iframe
  by_cases isHandling : sv.progress' = W64 4
  rotate_left
  · rw [decide_false_of isHandling]
    wp_auto
    iapply HΦ
    iframe Hp
    ileft
    isplitr
    · ipureintro; rfl
    iapply leave sv rfl
    iframe
  rw [decide_true_of isHandling]
  wp_auto
  by_cases mine : sv.job' = job
  rotate_left
  · rw [decide_false_of mine]
    wp_auto
    iapply HΦ
    iframe Hp
    ileft
    isplitr
    · ipureintro; rfl
    iapply leave sv rfl
    iframe
  rw [decide_true_of mine]
  wp_auto
  iapply HΦ
  iframe Hp
  iright
  iexists front, kept, back, sv
  iframe
  ipureintro
  exact ⟨notNull, rfl, isStream, keeps, isHandling, mine⟩

/-! ## A part leaves -/

omit [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] go_gctx names in
/-- What a client gets of a response of which the content `body` has been given. -/
theorem onWire_withBody {method : Bytes} (notHead : method ≠ ascii "HEAD") (response : Response)
    (body : Bytes) : ({ response with body } : Response).onWire method =
      { response.onWire method with body } := by
  rw [Response.onWire_of_ne notHead, Response.onWire_of_ne notHead]
  rfl

/-- `head` sends the header section of a response that does not say how long it is. -/
theorem wp_h2Conn_head (p st : Loc) (v : h2Stream) (kept : H2.Kept) (keeps : KeepsStream v kept)
    (streams : GoSlice) (receiving : Option H2.Unfinished) (octets : Bytes)
    (heard : List (Nat × Except Refusal Wandler.Request)) (front back : List H2.Kept)
    (request : Wandler.Request) (isHandling : kept.progress = .handling request)
    (mem : (kept.stream, .ok request) ∈ heard) (response : Response) (valid : response.Valid)
    (hasBody : response.noBody = false) (notHead : request.method ≠ ascii "HEAD")
    (fields : GoSlice) (ended : Bool) (calm : (H2.rawFrames octets).1 = []) :
    {{ W.inv ∗
        ownSerial config C W c p streams receiving octets heard (front ++ kept :: back) ∗ st ↦ v ∗
        fields ↦* response.fields.map Wandler.Field.toGo ∗
        C.progress ⟨tcpConn GF c, kept.stream⟩ request (response.onWire request.method) ended }}
      (App (App (App (Val (p @!! go.GoType.PointerType h2Conn.ty @!! go!"head")) (Val #st))
        (Val #(W64 (response.status : Int)))) (Val #fields))
    {{ (ok : Bool), RET #ok;
        if ok then
          ownSerial config C W c p streams receiving octets heard
            (front ++ { kept with
              progress := .streaming request
                (({ response with body := [] } : Response).onWire request.method) [] } :: back) ∗
          st ↦ v ∗
          fields ↦* response.fields.map Wandler.Field.toGo ∗
          C.progress ⟨tcpConn GF c, kept.stream⟩ request (response.onWire request.method) ended
        else True }} := by
  wp_start as ⟨#Hinv, Hserial, Hst, Hfields, Howed⟩
  iunfold ownSerial at Hserial
  icases Hserial with ⟨%seen, %serial, Hc, Hp, %agrees, %isReceiving, %isAll⟩
  iunfold ownConn at Hp
  icases Hp with ⟨%pv, Hp, %same, Hdecoder, Hdates⟩
  wp_auto
  wp_apply wp_unixTime as %now -
  iunfold ownNotes at Hdates
  icases Hdates with ⟨Hdates, #Hnotes⟩
  wp_apply wp_dateCache_at $$ Hdates as Hdates
  ihave Hdates : (ownNotes pv.dates' pv.log' pv.moved' : IProp GF) $$ [Hdates]
  · unfold ownNotes
    iframe Hdates Hnotes
  let bare : Response := { response with body := [] }
  wp_apply wp_h2ResponseFields (uint.nat now) bare false fields _
    (by have := valid.1.2.1; show response.status < _; omega)
    (by show 0 < _; decide) $$ [Hfields]
    as %section' ⟨Hsection, Hfields⟩
  · iexact Hfields
  wp_apply hpack.wp_Encode $$ Hsection as -
  have bareValid : bare.Valid := valid.withBody hasBody []
  have grows := H2.mayGrow_datedSection (method := request.method) (uint.nat now) bareValid
    hasBody notHead
  have isBare : bare.onWire request.method =
      { response.onWire request.method with body := [] } := onWire_withBody notHead response []
  rw [isBare] at grows
  rw [onWire_withBody notHead]
  obtain ⟨isNone, server, maySend, next⟩ := agrees.sendOpenHead isAll isHandling
    (Hpack.encode_ok seen.state.peer.headerTableSize seen.state.server.encoder
      (H2.datedSection (uint.nat now) bare false)) (Hpack.encode_signals _ _ _) grows
  have isStream := agrees.isStream (kept := kept) (by rw [isAll]; simp)
  have sizes := agrees.sizes
  rw [keeps.id, same.maxFrame]
  wp_apply h2.wp_EncodeBlock kept.stream false
    (Hpack.encode (H2.datedSection (uint.nat now) bare false)) serial.maxFrame isStream
    ⟨by omega, by omega⟩
  wp_apply wp_h2Conn_write_parts config C W c p pv same.number seen octets heard _ server _
    maySend (some ⟨kept.stream, .ok request, response.onWire request.method, ended⟩)
    ⟨mem, by rw [isNone]; exact nofun, by rw [isNone]; exact H2.mayLeaveAfter_openHead,
      fun ends => by simp at ends⟩ (fun _ _ _ => .inl calm)
    $$ [$Hinv $Hc $Hp Howed] as %ok ⟨Hp, Hc⟩
  · unfold PartsContract.owes StreamContract.owed PartsContract.toStream
    dsimp only
    iexact Howed
  iapply HΦ
  cases ok with
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
  | true =>
  simp only [↓reduceIte]
  icases Hc with ⟨Hc, Howed⟩
  iframe Hst Hfields
  isplitl [Hc Hp Hdecoder Hdates]
  · iapply ownSerial_intro config C W c (seen := seen.withServer server) (same.keep config c _) next
      isReceiving rfl
    iframe
  unfold PartsContract.owesAfter PartsContract.owes StreamContract.owed PartsContract.toStream
  dsimp only
  icases Howed with (%ends | Howed)
  · simp at ends
  iexact Howed

/-- What the server has given of the response `response` when `before` of its content has left. If
`begun`, its header section has left too. -/
def turnOf (method : Bytes) (response : Response) (before : Bytes) (begun : Bool) : Turn :=
  if begun then .runs (({ response with body := before } : Response).onWire method) else .whole

/-- Whether `Flush` sends a part of this response: not of one to a `HEAD` request, nor of one without
content (204 and 304). The handler cannot change the status after its first call. -/
def sentInParts (request : Wandler.Request) (response : Response) : Bool :=
  decide (request.method ≠ ascii "HEAD") && !response.noBody

/-- What the server has for the writer `w` of the handler of `job`. Before the first call of `Flush`
nothing has left. After it, all has left that the server has taken, which is `taken`. -/
def partsTaken (job w : Loc) (request : Wandler.Request) (taken : Option Response) : IProp GF :=
  match taken with
  | none =>
    iprop(structFieldRef ResponseWriter go!"begun" w ↦ false ∗
      structFieldRef ResponseWriter go!"lost" w ↦ false ∗ ownTurn job .whole)
  | some response =>
    iprop(⌜sentInParts request response = false → response.body = []⌝ ∗
      structFieldRef ResponseWriter go!"begun" w ↦ sentInParts request response ∗
      structFieldRef ResponseWriter go!"lost" w ↦ false ∗
      ownTurn job (turnOf request.method response response.body (sentInParts request response)))

/-- What the server has for a writer whose response does not become complete, because the client is
gone or the server has given up. It reads the status only if `begun` is false. -/
def partsLost (w : Loc) : IProp GF :=
  iprop(∃ begun : Bool, structFieldRef ResponseWriter go!"begun" w ↦ begun ∗
    structFieldRef ResponseWriter go!"lost" w ↦ true ∗
    (⌜begun = true⌝ ∨ ∃ status : w64, structFieldRef ResponseWriter go!"status" w ↦ status))

/-- `part` sends the rest of what the handler has written, as much of it as the windows allow. The
header section leaves with the first part. Then the handler waits, and the connection has what permits
the server to send the response. -/
theorem wp_h2Conn_part (p st w : Loc) (v : h2Stream) (kept : H2.Kept) (keeps : KeepsStream v kept)
    (isActive : v.progress' = W64 4)
    (streams : GoSlice) (receiving : Option H2.Unfinished) (octets : Bytes)
    (heard : List (Nat × Except Refusal Wandler.Request)) (front back : List H2.Kept)
    (request : Wandler.Request) (share : Qp) (mem : (kept.stream, .ok request) ∈ heard)
    (response : Response) (valid : response.Valid) (hasBody : response.noBody = false)
    (notHead : request.method ≠ ascii "HEAD") (begun ended : Bool) (before rest : Bytes)
    (whole : response.body = before ++ rest) (small : kept.sent + rest.length < 2 ^ 63)
    (isProgress : if begun then kept.progress = .streaming request
        (({ response with body := before } : Response).onWire request.method) []
      else kept.progress = .handling request ∧ before = [])
    (calm : (H2.rawFrames octets).1 = []) :
    {{ W.inv ∗ W.parts ⟨tcpConn GF c, kept.stream⟩ request ∗
        ownSerial config C W c p streams receiving octets heard (front ++ kept :: back) ∗ st ↦ v ∗
        ownWriterAfter true w { response with body := rest } ∗
        structFieldRef ResponseWriter go!"begun" w ↦ begun ∗ isHanded v.job' share request ∗
        ownTurn v.job' (.waits (response.onWire request.method) ended) ∗
        C.progress ⟨tcpConn GF c, kept.stream⟩ request (response.onWire request.method) ended }}
      (App (App (Val (p @!! go.GoType.PointerType h2Conn.ty @!! go!"part")) (Val #st)) (Val #w))
    {{ (ok : Bool), RET #ok;
        if ok then
          (∃ kept, ownSerial config C W c p streams receiving octets heard
              (front ++ kept :: back) ∗ ownKept config C W c heard st kept) ∗
            ownWriterAfter true w { response with body := [] } ∗
            structFieldRef ResponseWriter go!"begun" w ↦ true
        else ∃ (status : w64) (begun : Bool),
          structFieldRef ResponseWriter go!"status" w ↦ status ∗
          structFieldRef ResponseWriter go!"begun" w ↦ begun }} := by
  wp_start as ⟨#Hinv, #Hparts, Hserial, Hst, Hw, Hbegun, #Hhanded, Hturn, Howed⟩
  unfold ownWriterAfter
  iNamed Hw
  wp_auto
  -- the header section
  wp_bind (If _ _ _)
  iapply wp_wand (Φ := fun answer => iprop("p" ∷ p_ptr ↦ p ∗ "st" ∷ st_ptr ↦ st ∗
    "w" ∷ w_ptr ↦ w ∗ "Hstatus" ∷ structFieldRef ResponseWriter go!"status" w ↦ W64 response.status ∗
    ((⌜answer = executeVal⌝ ∗ "result" ∷ «$res0_ptr» ↦ false ∗
        "Hserial" ∷ ownSerial config C W c p streams receiving octets heard
        (front ++ { kept with
          progress := .streaming request
            (({ response with body := before } : Response).onWire request.method) [] } :: back) ∗
        "Hst" ∷ st ↦ v ∗
        "HfieldsAt" ∷ structFieldRef ResponseWriter go!"fields" w ↦ fields ∗
        "Hfields" ∷ fields ↦* response.fields.map Wandler.Field.toGo ∗
        "Hbegun" ∷ structFieldRef ResponseWriter go!"begun" w ↦ true ∗
        "Howed" ∷ C.progress ⟨tcpConn GF c, kept.stream⟩ request (response.onWire request.method)
          ended) ∨
      (⌜answer = returnVal #()⌝ ∗ «$res0_ptr» ↦ false ∗
        structFieldRef ResponseWriter go!"begun" w ↦ begun))))
    $$ [p st w Hserial Hst HfieldsAt Hfields Hbegun Howed Hstatus «$res0»]
  · cases begun with
    | true =>
      simp only [↓reduceIte] at isProgress
      wp_auto
      iframe p st w Hstatus
      ileft
      isplitr
      · ipureintro; rfl
      rw [← isProgress]
      iframe
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at isProgress
      obtain ⟨isHandling, rfl⟩ := isProgress
      wp_auto
      wp_apply wp_h2Conn_head config C W c p st v kept keeps streams receiving octets heard front
        back request isHandling mem response valid hasBody notHead fields ended
        calm $$ [$Hinv $Hserial $Hst $Hfields $Howed] as %ok Hafter
      cases ok with
      | false =>
        wp_auto
        iframe p st w Hstatus
        iright
        iframe
        ipureintro; rfl
      | true =>
        simp only [↓reduceIte]
        icases Hafter with ⟨Hserial, Hst, Hfields, Howed⟩
        wp_auto
        iframe p st w Hstatus
        ileft
        iframe
        ipureintro; rfl
  iintro %answer ⟨p, st, w, Hstatus, (⟨%isAnswer, Hafter⟩ | ⟨%isAnswer, result, Hbegun⟩)⟩
  rotate_left
  · subst isAnswer
    wp_auto
    iapply HΦ $$ %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    iexists _, begun
    iframe
  subst isAnswer
  iNamed Hafter
  wp_auto
  wp_apply wp_ResponseWriter_take $$ Hbody as Hbody
  -- the handler gives the rest
  iunfold ownSerial at Hserial
  icases Hserial with ⟨%seen, %serial, Hc, Hp, %agrees, %isReceiving, %isAll⟩
  iunfold ownConn at Hp
  icases Hp with ⟨%pv, Hp, %same, Hdecoder, Hdates⟩
  have next := agrees.give isAll rfl rest
  rw [onWire_withBody notHead] at next
  have isResponse : ({ response.onWire request.method with body := before ++ rest } : Response) =
      response.onWire request.method := by
    rw [Response.onWire_of_ne notHead, ← whole]
  dsimp only at next
  rw [isResponse] at next
  ihave Hserial : (ownSerial config C W c p streams receiving octets heard
      (front ++ { kept with progress := .streaming request (response.onWire request.method) rest } ::
        back) : IProp GF) $$ [Hc Hp Hdecoder Hdates]
  · iapply ownSerial_intro config C W c (same.keep config c _) next isReceiving rfl
    iframe
  ihave Hserial := (ownAhead_nothing config C W c p streams receiving octets heard _ { kept with
      progress := .streaming request (response.onWire request.method) rest }).1 $$ Hserial
  wp_apply wp_h2Conn_send config C W c p st streams receiving octets heard front back _ _
    (fun _ => .inl calm) $$ [$Hinv $Hserial Hst Hturn Howed] as %ok Hafter
  · iapply ownKept_intro config C W c (kept := { kept with
      progress := .streaming request (response.onWire request.method) rest })
      (v := { v with rest' := rest }) { keeps with early := nofun }
    iframe Hst
    unfold ownProgress
    dsimp only
    isplitr
    · ipureintro; exact ⟨isActive, small, mem, rfl⟩
    isplitr
    · iexists share; iexact Hhanded
    iframe Hparts
    iright
    iexists ended
    iframe
  iapply HΦ
  cases ok with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    iexists _, true
    iframe
  | true =>
    simp only [↓reduceIte]
    iframe Hafter Hbegun
    iexists fields
    iframe

/-! ## The link -/

variable (R : Qp → IProp GF) (total : Qp)

omit [HasExt tcpExt] names in
/-- `pause` may return at any time (`Wandler/TrustedCode/github_com/iasakura/wandler.lean`). -/
theorem wp_pause :
    {{ (True : IProp GF) }} (App (Val (@! pause)) (Val #())) {{ RET #(); (True : IProp GF) }} := by
  wp_start
  iapply HΦ
  itrivial

/-- After `fail`, the connection is dead. -/
theorem wp_h2Link_fail (mu : internal.sync.LockNames) (l s conn p reader jobs ended : Loc)
    (maxBlock : Nat) (dead : Bool) :
    {{ isLink config C W c R total mu l s conn p reader jobs ended maxBlock ∗
        structFieldRef h2Link go!"dead" l ↦ dead }}
      (App (Val (l @!! go.GoType.PointerType h2Link.ty @!! go!"fail")) (Val #()))
    {{ RET #(); structFieldRef h2Link go!"dead" l ↦ true }} := by
  wp_start as ⟨#Hlink, Hdead⟩
  iunfold isLink at Hlink
  iNamed Hlink
  wp_auto
  wp_apply wp_SetReadDeadline
  iapply HΦ $$ Hdead

/-- `giveUp` ends a stream whose response does not become complete. -/
theorem wp_h2Link_giveUp (mu : internal.sync.LockNames) (l s conn p reader jobs ended st : Loc)
    (maxBlock : Nat) (v : h2Stream) (kept : H2.Kept) (keeps : KeepsStream v kept)
    (streams : GoSlice) (receiving : Option H2.Unfinished) (octets : Bytes)
    (heard : List (Nat × Except Refusal Wandler.Request)) (front back : List H2.Kept)
    (calm : (H2.rawFrames octets).1 = []) :
    {{ W.inv ∗
        isLink config C W c R total mu l s conn p reader jobs ended maxBlock ∗
        structFieldRef h2Link go!"dead" l ↦ false ∗
        ownSerial config C W c p streams receiving octets heard (front ++ kept :: back) ∗ st ↦ v ∗
        ownOthers config C W c heard streams st front back ∗
        h2.ownReader reader maxBlock receiving octets }}
      (App (Val (l @!! go.GoType.PointerType h2Link.ty @!! go!"giveUp")) (Val #st))
    {{ RET #(); ∃ dead : Bool, structFieldRef h2Link go!"dead" l ↦ dead ∗
        if dead then True else ownAlive config C W c p reader maxBlock }} := by
  wp_start as ⟨#Hinv, #Hlink, Hdead, Hserial, Hst, Hothers, Hreader⟩
  ihave #Hfields : (isLink config C W c R total mu l s conn p reader jobs ended maxBlock :
      IProp GF) $$ []
  · iexact Hlink
  iunfold isLink at Hfields
  iNamed Hfields
  wp_auto
  wp_apply wp_h2Conn_reset config C W c p st v kept keeps (W64 2) (by decide)
    (fun refused => absurd refused (by decide)) (fun none => absurd none (by decide)) streams
    receiving octets heard front back $$ [$Hinv $Hserial $Hst] as %ok Hafter
  cases ok with
  | false =>
    wp_auto
    wp_apply wp_h2Link_fail config C W c R total mu l s conn p reader jobs ended maxBlock
      $$ [$Hlink $Hdead] as Hdead
    iapply HΦ
    iexists true
    iframe Hdead
    simp only [↓reduceIte]
    itrivial
  | true =>
  simp only [↓reduceIte]
  icases Hafter with ⟨Hserial, Hst⟩
  wp_auto
  wp_apply wp_h2Conn_advance config C W c p receiving octets $$ [$Hinv Hserial Hst Hothers]
    as %ok Hafter
  · iapply ownKeeping_put config C W c receiving p st octets streams heard front back
    iframe
  cases ok with
  | false =>
    wp_auto
    wp_apply wp_h2Link_fail config C W c R total mu l s conn p reader jobs ended maxBlock
      $$ [$Hlink $Hdead] as Hdead
    iapply HΦ
    iexists true
    iframe Hdead
    simp only [↓reduceIte]
    itrivial
  | true =>
    simp only [↓reduceIte]
    wp_auto
    iapply HΦ
    iexists false
    iframe Hdead
    simp only [Bool.false_eq_true, ↓reduceIte]
    iapply ownAlive_intro config C W c calm receiving
    iframe

/-- `tick` changes nothing but the count of the time. -/
theorem wp_h2Link_tick (mu : internal.sync.LockNames) (l s conn p reader jobs ended : Loc)
    (maxBlock : Nat) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler ∗
        isLink config C W c R total mu l s conn p reader jobs ended maxBlock }}
      (App (Val (l @!! go.GoType.PointerType h2Link.ty @!! go!"tick")) (Val #()))
    {{ RET #(); (True : IProp GF) }} := by
  wp_start as #Hlink
  iunfold isLink at Hlink
  iNamed Hlink
  icases HisMoved with ⟨%moved, #moved, #HisMoved⟩
  wp_auto
  wp_apply sync.Mutex.wp_Lock $$ [$Hmu] as ⟨Hlocked, Hinside⟩
  ihave HI : ("Hlocked" ∷ sync.ownMutex mu (structFieldRef h2Link go!"mu" l) ∗
      "Hinside" ∷ linkInv config C W c R total l p reader jobs maxBlock : IProp GF)
      $$ [Hlocked Hinside]
  · iframe
  wp_for HI
  iunfold linkInv at Hinside
  iNamed Hinside
  iunfold ownWaits at Hwaits
  iNamed Hwaits
  wp_auto
  by_cases some : uint.Z (W64 0) < uint.Z waiting
  · rw [decide_true_of some, loop_true]
    wp_auto
    wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlocked Hdead Hstate Hdeaf Hwaiting Hticking Hticks
      Hheld]
    · inext
      unfold linkInv
      iexists dead
      iframe Hdead Hstate
      unfold ownWaits
      iexists deaf, ticking, waiting, ticks
      iframe
    wp_apply wp_pause
    wp_apply sync.Mutex.wp_Lock $$ [$Hmu] as ⟨Hlocked, Hinside⟩
    clear some
    iunfold linkInv at Hinside
    icases Hinside with ⟨%dead', Hdead, Hwaits, Hstate⟩
    iunfold ownWaits at Hwaits
    icases Hwaits with
      ⟨%deaf', %ticking', %waiting', %ticks', Hdeaf, Hwaiting, Hticking, Hticks, Hheld⟩
    wp_auto
    wp_apply sync.Cond.wp_Broadcast $$ HisMoved
    wp_for_post
    iframe HΦ l
    isplitl [Hlocked]
    · iexact Hlocked
    unfold linkInv
    iexists dead'
    iframe Hdead Hstate
    unfold ownWaits
    iexists deaf', ticking', waiting', _
    iframe
  · rw [decide_false_of some, loop_false]
    wp_auto
    wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlocked Hdead Hstate Hdeaf Hwaiting Hticking Hticks
      Hheld]
    · inext
      unfold linkInv
      iexists dead
      iframe Hdead Hstate
      unfold ownWaits
      iexists deaf, false, waiting, ticks
      iframe
    iapply HΦ
    itrivial

/-- `wait` gives up the lock while it waits. -/
theorem wp_h2Link_wait (mu : internal.sync.LockNames) (l s conn p reader jobs ended : Loc)
    (maxBlock : Nat) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler ∗
        isLink config C W c R total mu l s conn p reader jobs ended maxBlock ∗
        sync.ownMutex mu (structFieldRef h2Link go!"mu" l) ∗
        linkInv config C W c R total l p reader jobs maxBlock }}
      (App (Val (l @!! go.GoType.PointerType h2Link.ty @!! go!"wait")) (Val #()))
    {{ RET #(); sync.ownMutex mu (structFieldRef h2Link go!"mu" l) ∗
        linkInv config C W c R total l p reader jobs maxBlock }} := by
  wp_start as ⟨#Hlink, Hlocked, Hinside⟩
  ihave #Hfields : (isLink config C W c R total mu l s conn p reader jobs ended maxBlock :
      IProp GF) $$ []
  · iexact Hlink
  iunfold isLink at Hfields
  iNamed Hfields
  icases HisMoved with ⟨%moved, #moved, #HisMoved⟩
  iunfold linkInv at Hinside
  iNamed Hinside
  iunfold ownWaits at Hwaits
  iNamed Hwaits
  wp_auto
  generalize isNew : (!ticking) = new
  wp_join iprop("l" ∷ l_ptr ↦ l ∗ "Hticking" ∷ structFieldRef h2Link go!"ticking" l ↦ true)
    with [l Hticking] as Hnext
  · obtain rfl : ticking = true := by cases ticking <;> simp_all
    iframe
  · wp_apply wp_fork
    · wp_apply wp_h2Link_tick config C W c R total mu l s conn p reader jobs ended maxBlock
        $$ [$Hlink]
      itrivial
    iframe
    ipureintro; rfl
  clear isNew new
  iNamed Hnext
  wp_auto
  ihave #Hlocker := sync.Mutex_is_Locker mu _
    (linkInv config C W c R total l p reader jobs maxBlock) $$ [] Hmu
  · iPkgInit
  wp_apply sync.Cond.wp_Wait moved _
    iprop(sync.ownMutex mu _ ∗ linkInv config C W c R total l p reader jobs maxBlock)
    $$ [$HisMoved $Hlocker $Hlocked Hdead Hstate Hdeaf Hwaiting Hticking Hticks Hheld]
    as ⟨Hlocked, Hinside⟩
  · unfold linkInv
    iexists dead
    iframe Hdead Hstate
    unfold ownWaits
    iexists deaf, true, _, ticks
    iframe
  iunfold linkInv at Hinside
  icases Hinside with ⟨%dead', Hdead, Hwaits, Hstate⟩
  iunfold ownWaits at Hwaits
  icases Hwaits with
    ⟨%deaf', %ticking', %waiting', %ticks', Hdeaf, Hwaiting, Hticking, Hticks, Hheld⟩
  wp_auto
  iapply HΦ
  iframe Hlocked
  unfold linkInv
  iexists dead'
  iframe Hdead Hstate
  unfold ownWaits
  iexists deaf', ticking', _, ticks'
  iframe

/-! ## The handler gives a part, and waits -/

omit [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] go_gctx names in
theorem sum_small (sent rest : Nat) (sentSmall : sent < 2 ^ 63) (restSmall : rest < 2 ^ 64) :
    decide (uint.Z (W64 (2 ^ 63 : Int) - W64 (sent : Int)) ≤ uint.Z (W64 (rest : Int))) =
      decide (2 ^ 63 ≤ sent + rest) := decide_eq_decide.2 (by word)

/-- The stream is as far as the handler knows. -/
theorem ownProgress_turn (heard : List (Nat × Except Refusal Wandler.Request)) (v : h2Stream)
    (kept : H2.Kept) (isActive : v.progress' = W64 4) (job : Loc) (mine : v.job' = job) (share : Qp)
    (request : Wandler.Request) (response : Response) (before : Bytes) (begun : Bool)
    (isNone : begun = false → before = []) :
    ownProgress config C W c heard v kept kept.progress ∗
        ownTurn job (turnOf request.method response before begun) ∗ isHanded job share request ⊢
      ⌜(kept.stream, .ok request) ∈ heard ∧
        (if begun then kept.progress = .streaming request
            (({ response with body := before } : Response).onWire request.method) []
          else kept.progress = .handling request ∧ kept.sent = 0)⌝ ∗
      ownTurn job (turnOf request.method response before begun) ∗
      ownTurn job (turnOf request.method response before begun) := by
  iintro ⟨Hmessage, Hturn, #Hhanded⟩
  ihave %which := ownProgress_handling config C W c heard v kept isActive $$ Hmessage
  rcases which with ⟨request', isProgress⟩ | ⟨request', soFar, left, isProgress⟩
  · rw [isProgress]
    iunfold ownProgress at Hmessage
    rw [mine]
    icases Hmessage with ⟨%right, ⟨%share', #Hhanded'⟩, Hturn'⟩
    ihave %agree := isHanded_agree job share' share request' request $$ Hhanded' Hhanded
    obtain ⟨-, rfl⟩ := agree
    ihave %isTurn := ownTurn_agree job _ _ $$ Hturn Hturn'
    rw [isTurn]
    iframe Hturn Hturn'
    obtain rfl : begun = false := by
      cases begun with
      | false => rfl
      | true => unfold turnOf at isTurn; cases isTurn
    ipureintro
    exact ⟨right.2.2.1, rfl, right.2.1⟩
  · rw [isProgress]
    iunfold ownProgress at Hmessage
    rw [mine]
    icases Hmessage with ⟨%right, ⟨%share', #Hhanded'⟩, -, (⟨%none, Hturn'⟩ | ⟨%e, Hturn', -⟩)⟩
    rotate_left
    · ihave %isTurn := ownTurn_agree job _ _ $$ Hturn Hturn'
      unfold turnOf at isTurn
      cases begun <;> cases isTurn
    subst none
    ihave %agree := isHanded_agree job share' share request' request $$ Hhanded' Hhanded
    obtain ⟨-, rfl⟩ := agree
    ihave %isTurn := ownTurn_agree job _ _ $$ Hturn Hturn'
    rw [isTurn]
    iframe Hturn Hturn'
    obtain rfl : begun = true := by
      cases begun with
      | true => rfl
      | false => unfold turnOf at isTurn; cases isTurn
    unfold turnOf at isTurn
    cases isTurn
    ipureintro
    exact ⟨right.2.2.1, rfl⟩

/-- `sendPart` gives the connection what the handler has written. Afterwards the connection has what
permits the server to send the response. -/
theorem wp_h2Link_sendPart (mu : internal.sync.LockNames) (l s conn p reader jobs ended : Loc)
    (maxBlock : Nat) (dead : Bool) (job w : Loc) (stream : w64) (headOnly : Bool)
    (request : Wandler.Request) (share : Qp) (response : Response) (valid : response.Valid)
    (hasBody : response.noBody = false) (notHead : request.method ≠ ascii "HEAD")
    (begun ended' : Bool) (before rest : Bytes) (whole : response.body = before ++ rest)
    (isNone : begun = false → before = []) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler ∗
        W.inv ∗
        isLink config C W c R total mu l s conn p reader jobs ended maxBlock ∗
        isJob job stream headOnly ∗ isHanded job share request ∗
        W.parts ⟨tcpConn GF c, uint.nat stream⟩ request ∗
        structFieldRef h2Link go!"dead" l ↦ dead ∗
        (if dead then True else ownAlive config C W c p reader maxBlock) ∗
        ownWriterAfter true w { response with body := rest } ∗
        structFieldRef ResponseWriter go!"begun" w ↦ begun ∗
        ownTurn job (turnOf request.method response before begun) ∗
        C.progress ⟨tcpConn GF c, uint.nat stream⟩ request (response.onWire request.method)
          ended' }}
      (App (App (Val (l @!! go.GoType.PointerType h2Link.ty @!! go!"sendPart")) (Val #job))
        (Val #w))
    {{ (ok : Bool), RET #ok;
        (∃ dead' : Bool, ⌜dead = true → dead' = true⌝ ∗
          structFieldRef h2Link go!"dead" l ↦ dead' ∗
          if dead' then True else ownAlive config C W c p reader maxBlock) ∗
        if ok then
          ownWriterAfter true w { response with body := [] } ∗
          structFieldRef ResponseWriter go!"begun" w ↦ true ∗
          ownTurn job (.waits (response.onWire request.method) ended')
        else ∃ (status : w64) (begun : Bool),
          structFieldRef ResponseWriter go!"status" w ↦ status ∗
          structFieldRef ResponseWriter go!"begun" w ↦ begun }} := by
  wp_start as ⟨#Hinv, #Hlink, #HisJob, #Hhanded, #Hparts, Hdead, Halive, Hw, Hbegun, Hturn, Howed⟩
  ihave #Hfields : (isLink config C W c R total mu l s conn p reader jobs ended maxBlock :
      IProp GF) $$ []
  · iexact Hlink
  iunfold isLink at Hfields
  iNamed Hfields
  icases Hrecord with ⟨%log, #log, #Hlog⟩
  ihave #Hjob : (isJob job stream headOnly : IProp GF) $$ []
  · iexact HisJob
  iunfold isJob at Hjob
  icases Hjob with ⟨#Hstream, -, %entry, #Hentry⟩
  unfold maxSent
  wp_auto
  have lost : ∀ status : w64, structFieldRef ResponseWriter go!"status" w ↦ status ∗
      structFieldRef ResponseWriter go!"begun" w ↦ begun ⊢
      (∃ (status : w64) (begun : Bool), structFieldRef ResponseWriter go!"status" w ↦ status ∗
        structFieldRef ResponseWriter go!"begun" w ↦ begun : IProp GF) := fun status => by
    iintro H
    iexists status, begun
    iexact H
  cases dead with
  | true =>
    wp_auto
    iapply HΦ $$ %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    isplitl [Hdead]
    · iexists true
      iframe Hdead
      simp only [↓reduceIte]
      isplitl
      · ipureintro; exact id
      · itrivial
    iunfold ownWriterAfter at Hw
    iNamed Hw
    iapply lost
    iframe
  | false =>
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
  wp_apply wp_h2Conn_answering config C W c p job pv stream headOnly all heard
    $$ [$Hp $Hstreams $HisJob] as %st ⟨Hp, Hfound⟩
  ihave Hserial : (ownSerial config C W c p pv.streams' receiving octets heard all : IProp GF)
    $$ [Hc Hp Hdecoder Hdates]
  · iapply ownSerial_intro config C W c same agrees isReceiving isAll
    iframe
  icases Hfound with (⟨%isNull, Hstreams⟩ | ⟨%front, %kept, %back, %v, %found, Hst, Hmessage, Hothers⟩)
  · subst isNull
    wp_auto
    iapply HΦ $$ %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    isplitr [Hw Hbegun]
    · iexists false
      iframe Hdead
      isplitr
      · ipureintro; exact nofun
      simp only [Bool.false_eq_true, ↓reduceIte]
      iapply ownAlive_intro config C W c calm receiving
      unfold ownKeeping
      iframe Hreader
      iexists pv.streams', heard, all
      iframe
    iunfold ownWriterAfter at Hw
    iNamed Hw
    iapply lost
    iframe
  obtain ⟨notNull, rfl, isStream, keeps, isActive, mine⟩ := found
  rw [decide_false_of notNull]
  wp_auto
  iunfold ownWriterAfter at Hw
  iNamed Hw
  wp_apply wp_ResponseWriter_size $$ Hbody as ⟨Hbody, %Hlen⟩
  rw [keeps.sent]
  have sentSmall := keeps.sentSmall
  rw [show W64 9223372036854775808 = W64 (2 ^ 63 : Int) from rfl,
    sum_small kept.sent rest.length sentSmall Hlen]
  by_cases tooMuch : 2 ^ 63 ≤ kept.sent + rest.length
  · rw [decide_true_of tooMuch]
    wp_auto
    wp_apply wp_h2Link_giveUp config C W c R total mu l s conn p reader jobs ended st maxBlock v
      kept keeps pv.streams' receiving octets heard front back calm
      $$ [$Hinv $Hlink $Hdead $Hserial $Hst $Hothers $Hreader] as ⟨%dead, Hdead, Halive⟩
    iapply HΦ $$ %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    isplitl [Hdead Halive]
    · iexists dead
      iframe
      ipureintro; exact nofun
    iapply lost
    iframe
  rw [decide_false_of tooMuch]
  wp_auto
  generalize isFirst : (!begun) = first
  wp_join iprop("l" ∷ l_ptr ↦ l ∗ "w" ∷ w_ptr ↦ w ∗ "job" ∷ job_ptr ↦ job ∗
      "Hstatus" ∷ structFieldRef ResponseWriter go!"status" w ↦ W64 response.status)
    with [l w job Hstatus] as Hnext
  · wp_apply wp_h2Log_begin $$ Hlog
    iframe
    ipureintro; rfl
  iNamed Hnext
  wp_auto
  ihave Hw : (ownWriterAfter true w { response with body := rest } : IProp GF)
    $$ [Hstatus HfieldsAt Hflushed Hfields HfieldsCap Hbody]
  · unfold ownWriterAfter
    iexists fields
    iframe
  -- How far the handler is with its response, and the stream.
  icases ownProgress_turn config C W c heard v kept isActive job mine share request response before
    begun isNone $$ [$Hmessage $Hturn $Hhanded] with ⟨%known, Hturn, Hturn'⟩
  obtain ⟨mem, isProgress⟩ := known
  replace isProgress : if begun then kept.progress = .streaming request
      (({ response with body := before } : Response).onWire request.method) []
      else kept.progress = .handling request ∧ before = [] := by
    cases begun with
    | true => exact isProgress
    | false => exact ⟨isProgress.1, isNone rfl⟩
  imod ownTurn_update job _ _ (.waits (response.onWire request.method) ended')
    $$ Hturn Hturn' with ⟨Hturn, Hturn'⟩
  rw [← isStream]
  wp_apply wp_h2Conn_part config C W c p st w v kept keeps isActive pv.streams' receiving octets
    heard front back request share mem response valid hasBody notHead begun ended' before rest
    whole (by omega) isProgress calm
    $$ [$Hinv $Hparts $Hserial $Hst $Hw $Hbegun Hturn' $Howed] as %ok Hafter
  · rw [mine]
    iframe Hturn' Hhanded
  cases ok with
  | false =>
    wp_auto
    wp_apply wp_h2Link_fail config C W c R total mu l s conn p reader jobs ended maxBlock
      $$ [$Hlink $Hdead] as Hdead
    iapply HΦ $$ %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    iframe Hafter
    iexists true
    iframe Hdead
    simp only [↓reduceIte]
    isplitl
    · ipureintro; exact nofun
    · itrivial
  | true =>
    simp only [↓reduceIte]
    icases Hafter with ⟨⟨%after, Hserial, Hst⟩, Hw, Hbegun⟩
    wp_auto
    iapply HΦ $$ %true
    simp only [↓reduceIte]
    iframe Hw Hbegun Hturn
    iexists false
    iframe Hdead
    isplitr
    · ipureintro; exact nofun
    simp only [Bool.false_eq_true, ↓reduceIte]
    iapply ownAlive_intro config C W c calm receiving
    iframe Hreader
    iapply ownKeeping_put config C W c receiving p st octets pv.streams' heard front back after
    iframe

/-- `drain` waits until all has left that the handler has given. Then the handler has back what
permits the server to send the response, as far as it goes. -/
theorem wp_h2Link_drain (mu : internal.sync.LockNames) (l s conn p reader jobs ended : Loc)
    (maxBlock : Nat) (job : Loc) (stream : w64) (headOnly : Bool) (request : Wandler.Request)
    (share : Qp) (response : Response) (ended' : Bool) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler ∗
        W.inv ∗
        isLink config C W c R total mu l s conn p reader jobs ended maxBlock ∗
        isJob job stream headOnly ∗ isHanded job share request ∗
        sync.ownMutex mu (structFieldRef h2Link go!"mu" l) ∗
        linkInv config C W c R total l p reader jobs maxBlock ∗
        ownTurn job (.waits response ended') }}
      (App (Val (l @!! go.GoType.PointerType h2Link.ty @!! go!"drain")) (Val #job))
    {{ (ok : Bool), RET #ok; sync.ownMutex mu (structFieldRef h2Link go!"mu" l) ∗
        linkInv config C W c R total l p reader jobs maxBlock ∗
        if ok then ownTurn job (.runs response) ∗
          C.progress ⟨tcpConn GF c, uint.nat stream⟩ request response ended'
        else True }} := by
  wp_start as ⟨#Hinv, #Hlink, #HisJob, #Hhanded, Hlocked, Hinside, Hturn⟩
  ihave #Hfields : (isLink config C W c R total mu l s conn p reader jobs ended maxBlock :
      IProp GF) $$ []
  · iexact Hlink
  iunfold isLink at Hfields
  iNamed Hfields
  unfold stallTicks
  iunfold linkInv at Hinside
  icases Hinside with ⟨%dead₀, Hdead, Hwaits, Hstate⟩
  iunfold ownWaits at Hwaits
  icases Hwaits with ⟨%deaf, %ticking, %waiting, %ticks, Hdeaf, Hwaiting, Hticking, Hticks, Hheld⟩
  wp_auto
  ihave HI : (∃ left since : w64, "left" ∷ left_ptr ↦ left ∗ "since" ∷ since_ptr ↦ since ∗
      "Hlocked" ∷ sync.ownMutex mu (structFieldRef h2Link go!"mu" l) ∗
      "Hinside" ∷ linkInv config C W c R total l p reader jobs maxBlock : IProp GF)
      $$ [left since Hlocked Hdead Hstate Hdeaf Hwaiting Hticking Hticks Hheld]
  · iexists _, _
    iframe left since Hlocked
    unfold linkInv
    iexists dead₀
    iframe Hdead Hstate
    unfold ownWaits
    iexists deaf, ticking, waiting, ticks
    iframe
  clear dead₀ deaf ticking waiting ticks
  wp_for HI
  iunfold linkInv at Hinside
  icases Hinside with ⟨%dead, Hdead, Hwaits, Hstate⟩
  wp_auto
  cases dead with
  | true =>
    rw [Bool.not_true, loop_false]
    wp_auto
    iapply HΦ $$ %false
    iframe Hlocked
    isplitl
    · unfold linkInv
      iexists true
      iframe
    · simp only [Bool.false_eq_true, ↓reduceIte]
      itrivial
  | false =>
  icases Hstate with (⟨Hjobs, Halive⟩ | ⟨%no, -⟩)
  rotate_left
  · cases no
  rw [Bool.not_false, loop_true]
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
  wp_apply wp_h2Conn_answering config C W c p job pv stream headOnly all heard
    $$ [$Hp $Hstreams $HisJob] as %st ⟨Hp, Hfound⟩
  ihave Hserial : (ownSerial config C W c p pv.streams' receiving octets heard all : IProp GF)
    $$ [Hc Hp Hdecoder Hdates]
  · iapply ownSerial_intro config C W c same agrees isReceiving isAll
    iframe
  icases Hfound with (⟨%isNull, Hstreams⟩ | ⟨%front, %kept, %back, %v, %found, Hst, Hmessage, Hothers⟩)
  · subst isNull
    wp_auto
    wp_for_post
    iapply HΦ $$ %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    iframe Hlocked
    isplitl
    · unfold linkInv
      iexists false
      iframe Hdead Hwaits
      ileft
      iframe Hjobs
      simp only [Bool.false_eq_true, ↓reduceIte]
      iapply ownAlive_intro config C W c calm receiving
      unfold ownKeeping
      iframe Hreader
      iexists pv.streams', heard, all
      iframe
    · itrivial
  obtain ⟨notNull, rfl, isStream, keeps, isActive, mine⟩ := found
  rw [decide_false_of notNull]
  wp_auto
  -- The connection is as it was.
  have back' : ∀ v' : h2Stream, KeepsStream v' kept →
      ownSerial config C W c p pv.streams' receiving octets heard (front ++ kept :: back) ∗
        st ↦ v' ∗ ownProgress config C W c heard v' kept kept.progress ∗
        ownOthers config C W c heard pv.streams' st front back ∗
        h2.ownReader reader maxBlock receiving octets ⊢
      ownAlive config C W c p reader maxBlock := fun v' keeps => by
    iintro ⟨Hserial, Hst, Hmessage, Hothers, Hreader⟩
    iapply ownAlive_intro config C W c calm receiving
    iframe Hreader
    iapply ownKeeping_put config C W c receiving p st octets pv.streams' heard front back kept
    iframe Hserial Hothers
    iapply ownKept_intro config C W c keeps
    iframe
  by_cases gone : v.rest' = []
  · -- The handler takes back what the connection had.
    ihave Hknown : (|==> (ownTurn job (.runs response) ∗
        C.progress ⟨tcpConn GF c, uint.nat stream⟩ request response ended' ∗
        ownProgress config C W c heard v kept kept.progress) : IProp GF) $$ [Hmessage Hturn]
    · ihave %which := ownProgress_handling config C W c heard v kept isActive $$ Hmessage
      rcases which with ⟨request', isProgress⟩ | ⟨request', soFar, left', isProgress⟩
      · rw [isProgress]
        iunfold ownProgress at Hmessage
        rw [mine]
        icases Hmessage with ⟨-, -, Hturn'⟩
        ihave %isTurn := ownTurn_agree job _ _ $$ Hturn Hturn'
        cases isTurn
      · rw [isProgress]
        iunfold ownProgress at Hmessage
        rw [mine]
        icases Hmessage with ⟨%right, ⟨%share', #Hhanded'⟩, #Hparts, (⟨-, Hturn'⟩ | ⟨%e, Hturn', Howed⟩)⟩
        · ihave %isTurn := ownTurn_agree job _ _ $$ Hturn Hturn'
          cases isTurn
        ihave %agree := isHanded_agree job share' share request' request $$ Hhanded' Hhanded
        obtain ⟨-, rfl⟩ := agree
        ihave %isTurn := ownTurn_agree job _ _ $$ Hturn Hturn'
        cases isTurn
        imod ownTurn_update job _ _ (.runs response) $$ Hturn Hturn' with ⟨Hturn, Hturn'⟩
        imodintro
        iframe Hturn
        rw [isStream]
        iframe Howed
        rw [← isStream]
        unfold ownProgress
        rw [mine]
        isplitr
        · ipureintro; exact right
        isplitr
        · iexists share'; iexact Hhanded'
        iframe Hparts
        ileft
        iframe Hturn'
        ipureintro; rw [← right.2.2.2, gone]
    imod Hknown with ⟨Hturn, Howed, Hmessage⟩
    rw [decide_true_of gone]
    wp_auto
    wp_for_post
    iapply HΦ $$ %true
    simp only [↓reduceIte]
    iframe Hlocked Hturn Howed
    unfold linkInv
    iexists false
    iframe Hdead Hwaits
    ileft
    iframe Hjobs
    simp only [Bool.false_eq_true, ↓reduceIte]
    iapply back' v keeps
    iframe
  rw [decide_false_of gone]
  wp_auto
  iunfold ownWaits at Hwaits
  icases Hwaits with ⟨%deaf, %ticking, %waiting, %ticks, Hdeaf, Hwaiting, Hticking, Hticks, Hheld⟩
  wp_apply wp_string_len as -
  generalize isNew : (!decide (W64 (v.rest'.length : Int) = left)) = new
  wp_join iprop(∃ left since : w64, "left" ∷ left_ptr ↦ left ∗ "since" ∷ since_ptr ↦ since ∗
      "st" ∷ st_ptr ↦ st ∗ "l" ∷ l_ptr ↦ l ∗ "Hst" ∷ st ↦ v ∗
      "Hticks" ∷ structFieldRef h2Link go!"ticks" l ↦ ticks)
    with [left since st l Hst Hticks] as Hnext
  · wp_apply wp_string_len as -
    isplitr
    · ipureintro; rfl
    iexists _, _
    iframe
  clear isNew new left since
  iNamed Hnext
  wp_auto
  -- Whether the handler has waited long enough.
  wp_bind (If (Val #deaf) _ _)
  iapply wp_wand (Φ := fun answer => iprop(∃ enough : Bool, ⌜answer = #enough⌝ ∗
      "since" ∷ since_ptr ↦ since ∗ "l" ∷ l_ptr ↦ l ∗
      "Hticks" ∷ structFieldRef h2Link go!"ticks" l ↦ ticks))
    $$ [since l Hticks]
  · cases deaf
    · wp_auto
      iexists _
      iframe
      ipureintro; rfl
    · wp_auto
      iexists _
      iframe
      ipureintro; rfl
  iintro %answer ⟨%enough, %isAnswer, since, l, Hticks⟩
  subst isAnswer
  cases enough with
  | true =>
    wp_auto
    wp_apply wp_h2Link_giveUp config C W c R total mu l s conn p reader jobs ended st maxBlock v
      kept keeps pv.streams' receiving octets heard front back calm
      $$ [$Hinv $Hlink $Hdead $Hserial $Hst $Hothers $Hreader] as ⟨%dead, Hdead, Halive⟩
    wp_for_post
    iapply HΦ $$ %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    iframe Hlocked
    isplitl
    · unfold linkInv
      iexists dead
      iframe Hdead
      isplitl [Hdeaf Hwaiting Hticking Hticks Hheld]
      · unfold ownWaits
        iexists deaf, ticking, waiting, ticks
        iframe
      ileft
      iframe
    · itrivial
  | false =>
    wp_auto
    wp_apply wp_h2Link_wait config C W c R total mu l s conn p reader jobs ended maxBlock
      $$ [$Hlink $Hlocked Hdead Hjobs Hserial Hst Hmessage Hothers Hreader Hdeaf Hwaiting Hticking
        Hticks Hheld] as ⟨Hlocked, Hinside⟩
    · unfold linkInv
      iexists false
      iframe Hdead
      isplitl [Hdeaf Hwaiting Hticking Hticks Hheld]
      · unfold ownWaits
        iexists deaf, ticking, waiting, ticks
        iframe
      ileft
      iframe Hjobs
      simp only [Bool.false_eq_true, ↓reduceIte]
      iapply back' v keeps
      iframe
    wp_for_post
    iframe HΦ Hturn «$res0» l job
    iexists left, since
    iframe

/-- `flush` sends what the handler has written since the last call, and returns when all has left. -/
theorem wp_h2Link_flush (mu : internal.sync.LockNames) (l s conn p reader jobs ended : Loc)
    (maxBlock : Nat) (job w : Loc) (stream : w64) (headOnly : Bool)
    (request : Wandler.Request) (share : Qp) (response : Response) (valid : response.Valid)
    (hasBody : response.noBody = false) (notHead : request.method ≠ ascii "HEAD")
    (begun ended' : Bool) (before rest : Bytes) (whole : response.body = before ++ rest)
    (isNone : begun = false → before = []) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler ∗
        W.inv ∗
        isLink config C W c R total mu l s conn p reader jobs ended maxBlock ∗
        isJob job stream headOnly ∗ isHanded job share request ∗
        W.parts ⟨tcpConn GF c, uint.nat stream⟩ request ∗
        ownWriterAfter true w { response with body := rest } ∗
        structFieldRef ResponseWriter go!"begun" w ↦ begun ∗
        structFieldRef ResponseWriter go!"lost" w ↦ false ∗
        ownTurn job (turnOf request.method response before begun) ∗
        C.progress ⟨tcpConn GF c, uint.nat stream⟩ request (response.onWire request.method)
          ended' }}
      (App (App (Val (l @!! go.GoType.PointerType h2Link.ty @!! go!"flush")) (Val #job)) (Val #w))
    {{ (ok : Bool), RET #ok;
        if ok then
          ownWriterAfter true w { response with body := [] } ∗
          structFieldRef ResponseWriter go!"begun" w ↦ true ∗
          structFieldRef ResponseWriter go!"lost" w ↦ false ∗
          ownTurn job (.runs (response.onWire request.method)) ∗
          C.progress ⟨tcpConn GF c, uint.nat stream⟩ request (response.onWire request.method) ended'
        else partsLost w }} := by
  wp_start as ⟨#Hinv, #Hlink, #HisJob, #Hhanded, #Hparts, Hw, Hbegun, Hlost, Hturn, Howed⟩
  ihave #Hfields : (isLink config C W c R total mu l s conn p reader jobs ended maxBlock :
      IProp GF) $$ []
  · iexact Hlink
  iunfold isLink at Hfields
  iNamed Hfields
  icases Hrecord with ⟨%log, #log, #Hlog⟩
  wp_auto
  wp_apply sync.Mutex.wp_Lock $$ [$Hmu] as ⟨Hlocked, Hinside⟩
  iunfold linkInv at Hinside
  icases Hinside with ⟨%dead, Hdead, Hwaits, Hstate⟩
  ihave Hstate : ((if dead then True else ownAlive config C W c p reader maxBlock) ∗
      (∀ dead' : Bool, ⌜dead = true → dead' = true⌝ -∗
        (if dead' then True else ownAlive config C W c p reader maxBlock) -∗
        ((ownJobs W.body R total jobs ∗
            if dead' then True else ownAlive config C W c p reader maxBlock) ∨
          (⌜dead' = true⌝ ∗ jobs ↦$ (∅ : GMap Loc Bool) ∗ ownReading))) : IProp GF) $$ [Hstate]
  · icases Hstate with (⟨Hjobs, Halive⟩ | ⟨%isDead, Hjobs, Hreading⟩)
    · iframe Halive
      iintro %dead' - Halive
      ileft
      iframe
    · subst isDead
      simp only [↓reduceIte]
      isplitr
      · itrivial
      iintro %dead' %still -
      iright
      iframe
      ipureintro; exact still trivial
  icases Hstate with ⟨Halive, Hback⟩
  wp_apply wp_h2Link_sendPart config C W c R total mu l s conn p reader jobs ended maxBlock dead job
    w stream headOnly request share response valid hasBody notHead begun ended' before rest whole
    isNone $$ [$Hinv $Hlink $HisJob $Hhanded $Hparts $Hdead $Halive $Hw $Hbegun $Hturn $Howed]
    as %given ⟨⟨%dead', %still, Hdead, Halive⟩, Hafter⟩
  ihave Hstate := Hback $$ %dead' %still Halive
  ihave Hinside : (linkInv config C W c R total l p reader jobs maxBlock : IProp GF)
    $$ [Hdead Hwaits Hstate]
  · unfold linkInv
    iexists dead'
    iframe
  cases given with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    icases Hafter with ⟨%status, %begun', Hstatus, Hbegun⟩
    wp_auto
    wp_apply wp_h2Log_take $$ Hlog as %over Hover
    wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlocked $Hinside]
    wp_apply wp_h2Log_tell $$ [$Hlog $Hover]
    iapply HΦ $$ %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold partsLost
    iexists begun'
    iframe Hbegun Hlost
    iright
    iexists status
    iexact Hstatus
  | true =>
  simp only [↓reduceIte]
  icases Hafter with ⟨Hw, Hbegun, Hturn⟩
  wp_auto
  wp_apply wp_h2Link_drain config C W c R total mu l s conn p reader jobs ended maxBlock job stream
    headOnly request share (response.onWire request.method) ended'
    $$ [$Hinv $Hlink $HisJob $Hhanded $Hlocked $Hinside $Hturn] as %ok ⟨Hlocked, Hinside, Hafter⟩
  cases ok with
  | false =>
    wp_apply wp_h2Log_take $$ Hlog as %over Hover
    wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlocked $Hinside]
    wp_apply wp_h2Log_tell $$ [$Hlog $Hover]
    iapply HΦ $$ %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold partsLost
    iexists true
    iframe
    ileft; ipureintro; rfl
  | true =>
    simp only [↓reduceIte]
    wp_apply wp_h2Log_take $$ Hlog as %over Hover
    wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlocked $Hinside]
    wp_apply wp_h2Log_tell $$ [$Hlog $Hover]
    iapply HΦ $$ %true
    simp only [↓reduceIte]
    iframe

/-- `w.Flush()`, for the handler of `job`. To a `HEAD` request nothing is sent in parts, and nothing
of a response without content (204 and 304). -/
theorem wp_ResponseWriter_Flush_http2 (mu : internal.sync.LockNames)
    (l s conn p reader jobs ended : Loc) (maxBlock : Nat) (job w target job' : Loc) (stream : w64)
    (headOnly : Bool) (request : Wandler.Request) (share : Qp) (notNull : l ≠ null)
    (isTarget : target = if request.method ≠ ascii "HEAD" then l else null)
    (isJob' : request.method ≠ ascii "HEAD" → job' = job) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler -∗
      W.inv -∗
      isLink config C W c R total mu l s conn p reader jobs ended maxBlock -∗
      isJob job stream headOnly -∗ isHanded job share request -∗
      W.parts ⟨tcpConn GF c, uint.nat stream⟩ request -∗
      structFieldRef ResponseWriter go!"stream" w ↦□ null -∗
      structFieldRef ResponseWriter go!"link" w ↦□ target -∗
      structFieldRef ResponseWriter go!"job" w ↦□ job' -∗
      canFlush C.toStream.mayGive ⟨tcpConn GF c, uint.nat stream⟩ request
        (partsTaken job w request) (partsLost w) w := by
  iintro #Hpkg #Hinv #Hlink #HisJob #Hhanded #Hparts #Hstream #Htarget #HjobOf
  unfold canFlush StreamContract.mayGive PartsContract.toStream
  dsimp only
  iintro !> %v %flushed %ended'
  wp_start as ⟨Hw, %valid, Howed⟩
  unfold ownStreamWriter
  icases Hw with ⟨%before, %rest, %whole, Hw, Htaken⟩
  -- what the server knows, whether this is the first call or not
  ihave Htaken : iprop(∃ begun : Bool,
      ⌜(begun = false → before = []) ∧ (sentInParts request v = false → begun = false)⌝ ∗
      structFieldRef ResponseWriter go!"begun" w ↦ begun ∗
      structFieldRef ResponseWriter go!"lost" w ↦ false ∗
      ownTurn job (turnOf request.method v before begun)) $$ [Htaken]
  · cases flushed with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      unfold partsTaken
      icases Htaken with ⟨%none, Hbegun, Hlost, Hturn⟩
      iexists false
      unfold turnOf
      simp only [Bool.false_eq_true, ↓reduceIte]
      iframe
      ipureintro; exact ⟨fun _ => none, fun _ => trivial⟩
    | true =>
      simp only [↓reduceIte]
      unfold partsTaken
      icases Htaken with ⟨%none, Hbegun, Hlost, Hturn⟩
      iexists sentInParts request v
      iframe
      ipureintro; exact ⟨none, id⟩
  icases Htaken with ⟨%begun, ⟨%isNone, %isWhole⟩, Hbegun, Hlost, Hturn⟩
  have Hstatus : v.status < 2 ^ 64 := by have := valid.1.2.1; omega
  unfold ownWriterAfter
  iNamed Hw
  wp_auto
  wp_join (v := #(sentInParts request v)) at (if: _ then _ else #false) with [w Hstatus]
  · by_cases notHead : request.method ≠ ascii "HEAD"
    · rw [ite_eq_left notHead] at isTarget
      rw [isTarget, decide_false_of notNull]
      wp_auto
      wp_apply wp_noBody
      rw [noBody_eq v Hstatus]
      iframe
      ipureintro
      rw [sentInParts, decide_true_of notHead, Bool.true_and]
    · rw [ite_eq_right notHead] at isTarget
      rw [isTarget, decide_true_of rfl]
      wp_auto
      iframe
      ipureintro
      rw [sentInParts, decide_false_of notHead, Bool.false_and]
  cases parts : sentInParts request v with
  | false =>
    wp_auto
    obtain rfl := isWhole parts
    obtain rfl := isNone rfl
    iapply HΦ $$ %true
    simp only [↓reduceIte]
    iframe Howed
    iexists [], rest
    isplitr
    · ipureintro; exact whole
    isplitr [Hbegun Hlost Hturn]
    · iexists fields
      iframe
    unfold partsTaken
    dsimp only
    rw [show sentInParts request { v with body := [] } = false from parts]
    iframe
    ipureintro; exact fun _ => rfl
  | true =>
    obtain ⟨notHead, hasBody⟩ : request.method ≠ ascii "HEAD" ∧ v.noBody = false := by
      simpa [sentInParts] using parts
    rw [ite_eq_left notHead] at isTarget
    obtain rfl := isJob' notHead
    rw [isTarget]
    wp_auto
    wp_apply wp_h2Link_flush config C W c R total mu l s conn p reader jobs ended maxBlock _ w
      stream headOnly request share v valid hasBody notHead begun ended' before rest whole isNone
      $$ [$Hinv $Hlink $HisJob $Hhanded $Hparts Hstatus HfieldsAt Hflushed Hfields HfieldsCap
        Hbody $Hbegun $Hlost $Hturn $Howed] as %ok Hafter
    · unfold ownWriterAfter
      iexists fields
      iframe
    iapply HΦ $$ %ok
    cases ok with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; iexact Hafter
    | true =>
      simp only [↓reduceIte]
      icases Hafter with ⟨Hw, Hbegun, Hlost, Hturn, Howed⟩
      iframe Howed
      iexists v.body, []
      isplitr
      · ipureintro; rw [List.append_nil]
      unfold ownWriterAfter
      iframe Hw
      unfold partsTaken turnOf
      dsimp only
      rw [show sentInParts request { v with body := v.body } = true from parts]
      simp only [↓reduceIte]
      iframe
      ipureintro; exact nofun

/-! ## The handler has returned -/

/-- `end` sends the rest of a response of which parts have left. -/
theorem wp_h2Conn_end (p st w : Loc) (v : h2Stream) (kept : H2.Kept) (keeps : KeepsStream v kept)
    (streams : GoSlice) (receiving : Option H2.Unfinished) (octets : Bytes)
    (heard : List (Nat × Except Refusal Wandler.Request)) (front back : List H2.Kept)
    (request : Wandler.Request) (mem : (kept.stream, .ok request) ∈ heard) (response : Response)
    (notHead : request.method ≠ ascii "HEAD") (flushed : Bool) (before rest : Bytes)
    (whole : response.body = before ++ rest)
    (isProgress : kept.progress = .streaming request
      (({ response with body := before } : Response).onWire request.method) [])
    (calm : (H2.rawFrames octets).1 = []) :
    {{ W.inv ∗
        ownSerial config C W c p streams receiving octets heard (front ++ kept :: back) ∗ st ↦ v ∗
        ownWriterAfter flushed w { response with body := rest } ∗
        C.progress ⟨tcpConn GF c, kept.stream⟩ request (response.onWire request.method) true }}
      (App (App (App (Val (p @!! go.GoType.PointerType h2Conn.ty @!! go!"end")) (Val #st))
        (Val #w)) (Val #true))
    {{ (ok : Bool), RET #ok;
        if ok then ∃ kept,
          ownSerial config C W c p streams receiving octets heard (front ++ kept :: back) ∗
          ownKept config C W c heard st kept
        else True }} := by
  wp_start as ⟨#Hinv, Hserial, Hst, Hw, Howed⟩
  unfold maxSent sending
  unfold ownWriterAfter
  iNamed Hw
  wp_auto
  wp_apply wp_ResponseWriter_size $$ Hbody as ⟨Hbody, %Hlen⟩
  rw [keeps.sent]
  have sentSmall := keeps.sentSmall
  rw [show W64 9223372036854775808 = W64 (2 ^ 63 : Int) from rfl,
    sum_small kept.sent rest.length sentSmall Hlen]
  by_cases tooMuch : 2 ^ 63 ≤ kept.sent + rest.length
  · rw [decide_true_of tooMuch]
    wp_auto
    wp_apply wp_h2Conn_reset config C W c p st v kept keeps (W64 2) (by decide)
      (fun refused => absurd refused (by decide)) (fun none => absurd none (by decide)) streams
      receiving octets heard front back $$ [$Hinv $Hserial $Hst] as %ok Hafter
    iapply HΦ $$ %ok
    cases ok with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    | true =>
      simp only [↓reduceIte]
      iexists _
      iexact Hafter
  rw [decide_false_of tooMuch]
  wp_auto
  wp_apply wp_ResponseWriter_content $$ Hbody as -
  iunfold ownSerial at Hserial
  icases Hserial with ⟨%seen, %serial, Hc, Hp, %agrees, %isReceiving, %isAll⟩
  have isResponse : ({ response.onWire request.method with body := before ++ rest } : Response) =
      response.onWire request.method := by
    rw [Response.onWire_of_ne notHead, ← whole]
  rw [onWire_withBody notHead] at isProgress
  by_cases some : rest = []
  rotate_left
  · rw [decide_false_of some]
    wp_auto
    have next := agrees.giveLast isAll isProgress some
    dsimp only at next
    rw [isResponse] at next
    iunfold ownConn at Hp
    icases Hp with ⟨%pv, Hp, %same, Hdecoder, Hdates⟩
    ihave Hserial : (ownSerial config C W c p streams receiving octets heard
        (front ++ { kept with
          progress := .sending (.ok request) (response.onWire request.method) rest } :: back) :
        IProp GF) $$ [Hc Hp Hdecoder Hdates]
    · iapply ownSerial_intro config C W c (same.keep config c _) next isReceiving rfl
      iframe
    ihave Hserial := (ownAhead_nothing config C W c p streams receiving octets heard _
      { kept with progress := .sending (.ok request) (response.onWire request.method) rest }).1 $$ Hserial
    wp_apply wp_h2Conn_send config C W c p st streams receiving octets heard front back _ _
      (fun _ => .inl calm) $$ [$Hinv $Hserial Hst Howed] as %ok Hafter
    · iapply ownKept_intro config C W c (kept := { kept with
        progress := .sending (.ok request) (response.onWire request.method) rest })
        (v := { v with progress' := W64 1, rest' := rest, job' := null })
        { keeps with
          consumedSmall := fun is => absurd (show W64 1 = W64 4 from is) (by decide)
          early := nofun }
      iframe Hst
      unfold ownProgress owesAnswer
      dsimp only
      isplitr
      · ipureintro; exact ⟨rfl, rfl, by omega⟩
      iexists .ok request
      isplitr
      · ipureintro; exact mem
      unfold StreamContract.owed PartsContract.toStream
      dsimp only
      iexact Howed
    iapply HΦ $$ Hafter
  subst some
  rw [decide_true_of rfl]
  wp_auto
  rw [List.append_nil] at isResponse
  rw [isResponse] at isProgress
  obtain ⟨⟨sentFields, isStarted, isWhole⟩, server, maySend, next⟩ := agrees.sendEnd isAll isProgress
  have isStream := agrees.isStream (kept := kept) (by rw [isAll]; simp)
  iunfold ownConn at Hp
  icases Hp with ⟨%pv, Hp, %same, Hdecoder, Hdates⟩
  wp_apply h2.wp_Encode_plain (.data kept.stream true [] none) rfl
    ⟨isStream.1, isStream.2, trivial⟩ rfl (by
      unfold H2.Frame.toGo
      dsimp only
      rw [keeps.id]
      simp [H2.dataLength])
  wp_apply wp_h2Conn_write_parts config C W c p pv same.number seen octets heard _ server _
    maySend (some ⟨kept.stream, .ok request, response.onWire request.method, true⟩)
    ⟨mem, by rw [isStarted]; exact nofun, by rw [isStarted]; exact H2.mayLeaveAfter_end isWhole,
      fun _ => rfl⟩ (fun _ _ _ => .inl calm)
    $$ [$Hinv $Hc $Hp Howed] as %ok ⟨Hp, Hc⟩
  · unfold PartsContract.owes StreamContract.owed PartsContract.toStream
    dsimp only
    iexact Howed
  cases ok with
  | false =>
    wp_auto
    iapply HΦ $$ %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    itrivial
  | true =>
  simp only [↓reduceIte]
  icases Hc with ⟨Hc, -⟩
  wp_auto
  ihave Hserial : (ownSerial config C W c p streams receiving octets heard
      (front ++ { kept with progress := .answered (.ok request) } :: back) : IProp GF)
    $$ [Hc Hp Hdecoder Hdates]
  · iapply ownSerial_intro config C W c (seen := seen.withServer server) (same.keep config c _) next
      isReceiving rfl
    iframe
  wp_apply wp_h2Conn_finish config C W c p st
    { v with progress' := W64 1, rest' := [], job' := null } { kept with progress := .answered (.ok request) }
    { keeps with
      consumedSmall := fun is => absurd (show W64 1 = W64 4 from is) (by decide)
      early := nofun } ⟨_, rfl⟩ streams receiving
    octets heard front back $$ [$Hinv $Hserial $Hst] as %ok Hafter
  iapply HΦ $$ %ok
  cases ok with
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
  | true =>
    simp only [↓reduceIte]
    iexists _
    iexact Hafter

end github_com.iasakura.wandler

end proof

end Perennial
