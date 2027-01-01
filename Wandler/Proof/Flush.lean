/-
`w.Flush()` does what the handler expects of it (`canFlush` in `Wandler/Framework/Contract.lean`).

Between two calls, the bytes sent for the response are its head and a chunk for each part of the
body that has left (`PartsSent`). They are the beginning of the bytes of the response as it is so
far: the last chunk would complete them (`PartsSent.renders`). So a call may send the next part
whenever the application permits the response that the handler has given so far.
-/
module

public import Wandler.Http.Chunks
public import Wandler.Proof.Conn
public import Wandler.Proof.Date
public import Wandler.Proof.Writer
public import Wandler.Spec.Serve

@[expose] public section

noncomputable section

namespace Wandler

/-! ## The bytes of the parts -/

/-- `sent` is what the server has sent of the response `v`, when its content `before` has left. If
it has not started the response, that is nothing. -/
def PartsSent (v : Response) (closing started : Bool) (before sent : Bytes) : Prop :=
  if started then ∃ (now : Nat) (chunks : List Bytes), (∀ data ∈ chunks, data ≠ []) ∧
    chunks.flatten = before ∧ sent = v.renderChunkedHead now closing ++ chunks.flatMap chunk
  else before = [] ∧ sent = []

/-- The chunk with the content `rest`. An empty one would end the body, so there is none. -/
def nextChunk (rest : Bytes) : Bytes := if rest = [] then [] else chunk rest

/-- The head leaves. -/
theorem PartsSent.start {v : Response} {closing : Bool} {before sent : Bytes} (now : Nat)
    (h : PartsSent v closing false before sent) :
    PartsSent v closing true before (sent ++ v.renderChunkedHead now closing) := by
  unfold PartsSent at h ⊢
  rw [ite_eq_right (by decide)] at h
  rw [ite_eq_left rfl]
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨now, [], by simp, rfl, by simp⟩

/-- The content `rest` leaves. -/
theorem PartsSent.more {v : Response} {closing : Bool} {before sent : Bytes} (rest : Bytes)
    (h : PartsSent v closing true before sent) :
    PartsSent v closing true (before ++ rest) (sent ++ nextChunk rest) := by
  unfold nextChunk
  by_cases empty : rest = []
  · subst empty; simpa using h
  unfold PartsSent at h ⊢
  rw [ite_eq_left rfl] at h ⊢
  obtain ⟨now, chunks, notEmpty, rfl, rfl⟩ := h
  refine ⟨now, chunks ++ [rest], ?_, by simp, by simp [empty]⟩
  intro data hdata
  rcases List.mem_append.1 hdata with h | h
  · exact notEmpty data h
  · rw [List.mem_singleton.1 h]; exact empty

/-- With the last chunk, they are all of the response. -/
theorem PartsSent.renders {v : Response} {closing : Bool} {sent : Bytes} {question : Question}
    (h : PartsSent v closing true v.body sent) (valid : v.Valid) (hasBody : v.noBody = false)
    (notHead : question.method ≠ ascii "HEAD") (version : question.version = ascii "HTTP/1.1") :
    Renders question (v.onWire question.method) (sent ++ lastChunk) := by
  unfold PartsSent at h
  rw [ite_eq_left rfl] at h
  obtain ⟨now, chunks, notEmpty, whole, rfl⟩ := h
  exact renders_chunks valid hasBody notHead version now closing notEmpty whole

theorem PartsSent.body {v : Response} {closing started : Bool} {before sent : Bytes}
    (h : PartsSent v closing started before sent) (body : Bytes) :
    PartsSent { v with body := body } closing started before sent := h

/-- Whether the server can send the response `v` to `r` in parts. -/
def sendsParts (r : Request) (v : Response) : Bool :=
  decide (r.method ≠ ascii "HEAD") && decide (r.proto = ascii "HTTP/1.1") && !v.noBody

end Wandler

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.Assumptions]

namespace github_com.iasakura.wandler

/-- `st` sends on the connection with the number `c`, with the cache `dates` of the line of `Date`.
This does not change. -/
def isResponseStream (st : Loc) (c : w64) (dates : Loc) : IProp GF :=
  iprop("#Hconn" ∷ structFieldRef responseStream go!"conn" st ↦□ c ∗
    "#HdatesAt" ∷ structFieldRef responseStream go!"dates" st ↦□ dates)

instance isResponseStream_persistent (st : Loc) (c : w64) (dates : Loc) :
    Persistent (isResponseStream (GF := GF) st c dates) := by
  unfold isResponseStream named; infer_instance

/-- What `st` has for `Config.Log`. Nothing is said of it. -/
def ownCount (st : Loc) : IProp GF :=
  iprop(∃ status sent : w64, structFieldRef responseStream go!"status" st ↦ status ∗
    structFieldRef responseStream go!"sent" st ↦ sent)

omit package_sem [HasExt tcpExt] in
theorem ownCount_intro (st : Loc) (status sent : w64) :
    structFieldRef responseStream go!"status" st ↦ status ∗
      structFieldRef responseStream go!"sent" st ↦ sent ⊢ (ownCount st : IProp GF) := by
  unfold ownCount
  iintro H
  iexists status, sent
  iexact H

/-- What `st` says of the response that is being sent. -/
def ownResponseStream (st dates : Loc) (closing started lost : Bool) : IProp GF :=
  iprop("Hclosing" ∷ structFieldRef responseStream go!"closing" st ↦ closing ∗
    "Hstarted" ∷ structFieldRef responseStream go!"started" st ↦ started ∗
    "Hlost" ∷ structFieldRef responseStream go!"lost" st ↦ lost ∗
    "Hcount" ∷ ownCount st ∗
    "Hdates" ∷ ownDateCache dates)

/-- `st` between two responses. -/
def ownAnyStream (st dates : Loc) : IProp GF :=
  iprop(∃ closing started lost : Bool, ownResponseStream st dates closing started lost)

omit [HasExt tcpExt] in
theorem wp_responseStream_start (st dates : Loc) (closing : Bool) (closing₀ started₀ lost₀ : Bool) :
    {{ (ownResponseStream st dates closing₀ started₀ lost₀ : IProp GF) }}
      (App (Val (st @!! go.GoType.PointerType responseStream.ty @!! go!"start")) (Val #closing))
    {{ RET #(); ownResponseStream st dates closing false false }} := by
  wp_start as Hst
  unfold ownResponseStream
  iNamed Hst
  iunfold ownCount at Hcount
  icases Hcount with ⟨%said, %count, Hsaid, Hcount⟩
  wp_auto
  ihave Hcount := ownCount_intro $$ [$Hsaid $Hcount]
  iapply HΦ
  iframe

section connection
variable {limits : Limits} {D : StreamContract GF} (K : Http1Conn limits D)

/-- `sendPart` for a connection on which nothing is lost. `v` is what the handler has given so far.
Of its content, `before` has left and the writer holds `rest`. The handler keeps what permits it to
send the response, as the response is not complete. -/
theorem wp_sendPart (st dates w : Loc) (c : w64) (rs buf ss : Bytes) (n : Nat) (told : Bool)
    (r : Wandler.Request) (v : Response) (closing started ended : Bool) (before rest sent : Bytes)
    (hss : Sent limits rs buf ss n told) (hm : (requests limits rs)[n]? = some (.ok r))
    (hbuf : (requests limits buf)[0]? = some (.ok r)) (valid : v.Valid)
    (parts : sendsParts r v = true) (hsent : PartsSent v closing started before sent)
    (whole : v.body = before ++ rest) :
    {{ K.inv ∗ isResponseStream st c dates ∗ ownResponseStream st dates closing started false ∗
        ownWriterAfter true w { v with body := rest } ∗ K.own c rs (ss ++ sent) ∗
        D.progress ⟨tcpConn GF c, n⟩ r (v.onWire r.method) ended }}
      (App (Val (st @!! go.GoType.PointerType responseStream.ty @!! go!"sendPart")) (Val #w))
    {{ (ok : Bool), RET #ok;
        if ok then ownResponseStream st dates closing true false ∗
          ownWriterAfter true w { v with body := [] } ∗
          (∃ sent, ⌜PartsSent v closing true v.body sent⌝ ∗ K.own c rs (ss ++ sent)) ∗
          D.progress ⟨tcpConn GF c, n⟩ r (v.onWire r.method) ended
        else ownResponseStream st dates closing true true }} := by
  wp_start as ⟨#Hinv, #Hst, Hstream, Hw, Hc, Hprogress⟩
  unfold isResponseStream ownResponseStream ownWriterAfter
  iNamed Hst
  iNamed Hstream
  iunfold ownCount at Hcount
  icases Hcount with ⟨%said, %count, Hsaid, Hcount⟩
  iNamed Hw
  obtain ⟨⟨notHead, version⟩, hasBody⟩ :
      (r.method ≠ ascii "HEAD" ∧ r.proto = ascii "HTTP/1.1") ∧ v.noBody = false := by
    simpa [sendsParts] using parts
  have Hstatus : v.status < 2 ^ 64 := by have := valid.1.2.1; omega
  wp_auto
  generalize Hnew : (!started) = new
  -- the head
  wp_join iprop(∃ (head sent' : Bytes) (said : w64), "head" ∷ head_ptr ↦ (head : GoString) ∗
      "%Hsent'" ∷ ⌜sent' = sent ++ head ∧ PartsSent v closing true before sent' ∧
        (head = [] → started = true)⌝ ∗
      "Hstarted" ∷ structFieldRef responseStream go!"started" st ↦ true ∗
      "Hdates" ∷ ownDateCache dates ∗ "Hfields" ∷ fields ↦* v.fields.map Wandler.Field.toGo ∗
      "w" ∷ w_ptr ↦ w ∗ "st" ∷ st_ptr ↦ st ∗
      "Hstatus" ∷ structFieldRef ResponseWriter go!"status" w ↦ W64 v.status ∗
      "HfieldsAt" ∷ structFieldRef ResponseWriter go!"fields" w ↦ fields ∗
      "Hclosing" ∷ structFieldRef responseStream go!"closing" st ↦ closing ∗
      "Hsaid" ∷ structFieldRef responseStream go!"status" st ↦ said)
    with [head Hstarted Hdates Hfields w st Hstatus HfieldsAt Hclosing Hsaid] as Hhead
  · obtain rfl : started = true := by cases started <;> simp_all
    iexists [], sent, said
    iframe
    ipureintro; exact ⟨by simp, hsent, fun _ => rfl⟩
  · obtain rfl : started = false := by cases started <;> simp_all
    wp_apply wp_unixTime as %now -
    wp_apply wp_dateCache_at $$ Hdates as Hdates
    wp_apply wp_renderHead (uint.nat now) v fields _ (go!"\r\nTransfer-Encoding: chunked") closing
      Hstatus $$ Hfields as Hfields
    isplitr
    · ipureintro; rfl
    iexists v.renderChunkedHead (uint.nat now) closing, _, _
    rw [Response.renderChunkedHead_eq]
    iframe
    ipureintro
    refine ⟨rfl, ?_, ?_⟩
    · rw [← Response.renderChunkedHead_eq]; exact hsent.start _
    · intro h; simp [ascii] at h
  clear Hnew new
  clear said
  icases Hhead with ⟨%head, %sent', %said, Hhead_ptr, ⟨%Hsent', %Hhead, %Hempty⟩, Hstarted, Hdates,
    Hfields, w, st, Hstatus, HfieldsAt, Hclosing, Hsaid⟩
  wp_auto
  -- the content
  wp_apply wp_ResponseWriter_size $$ Hbody as ⟨Hbody, %Hlen⟩
  have Hzero : decide (W64 (rest.length : Int) = W64 0) = decide (rest = []) := by
    rw [decide_eq_decide, ← List.length_eq_zero_iff]
    constructor <;> intro h <;> word
  rw [Hzero]
  wp_join iprop(∃ first data tail : GoString, "head" ∷ head_ptr ↦ first ∗
      "data" ∷ data_ptr ↦ data ∗ "tail" ∷ tail_ptr ↦ tail ∗
      "%Hpart" ∷ ⌜first ++ data ++ tail = head ++ nextChunk rest ∧
        (first = [] → head ++ nextChunk rest = [])⌝ ∗
      "size" ∷ size_ptr ↦ W64 (rest.length : Int) ∗ "Hbody" ∷ ownBody w [] ∗ "w" ∷ w_ptr ↦ w)
    with [Hhead_ptr data tail size Hbody w]
    as ⟨%first, %data, %tail, Hhead_ptr, data, tail, ⟨%Hpart, %Hnone⟩, size, Hbody, w⟩
  · iexists head, [], []
    rw [nextChunk, ite_eq_left rfl]
    iframe
    ipureintro; simp
  · have more : rest ≠ [] := by assumption
    wp_apply wp_hexDigits
    wp_apply wp_ResponseWriter_take $$ Hbody as Hbody
    isplitr
    · ipureintro; rfl
    iexists _, rest, go!"\r\n"
    iframe
    ipureintro
    rw [show uint.nat (W64 (rest.length : Int)) = rest.length by word, nextChunk, ite_eq_right more,
      chunk, show crlf = go!"\r\n" by decide]
    exact ⟨by simp only [List.append_assoc], fun h => by simp at h⟩
  have Hsent := Hhead.more rest
  rw [← whole] at Hsent
  by_cases Hfirst : first = []
  · -- the handler has written nothing since the last call
    have nothing := Hnone Hfirst
    rw [decide_true_of Hfirst]
    wp_auto
    obtain rfl : started = true := Hempty (List.append_eq_nil_iff.1 nothing).1
    rw [Hsent', List.append_assoc, nothing, List.append_nil] at Hsent
    ihave Hcount := ownCount_intro $$ [$Hsaid $Hcount]
    iapply HΦ $$ %true
    simp only [↓reduceIte]
    iframe
    ipureintro; exact Hsent
  rw [decide_false_of Hfirst]
  wp_auto
  have Hrenders : Renders (questionOf (.ok r)) (v.onWire r.method)
      (sent ++ (first ++ data ++ tail) ++ Wandler.lastChunk) := by
    rw [Hpart]
    have := Hsent.renders (question := questionOf (.ok r)) valid hasBody notHead version
    rwa [Hsent', List.append_assoc sent] at this
  wp_apply K.wp_WriteParts c rs buf ss sent first data tail Wandler.lastChunk n told (.ok r)
    (v.onWire r.method) ended (fun h => absurd h (by decide)) hss Hrenders hm hbuf
    $$ [$Hinv $Hc Hprogress] as %ok Hwritten
  · unfold StreamContract.owed; iexact Hprogress
  cases ok with
  | false =>
    wp_auto
    ihave Hcount := ownCount_intro $$ [$Hsaid $Hcount]
    iapply HΦ $$ %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    iframe
  | true =>
    simp only [↓reduceIte]
    icases Hwritten with ⟨Hc, (%h | Hprogress)⟩
    · exact absurd h (by decide)
    wp_auto
    ihave Hcount := ownCount_intro $$ [$Hsaid $Hcount]
    iapply HΦ $$ %true
    simp only [↓reduceIte]
    unfold StreamContract.owed
    rw [List.append_assoc, Hpart]
    iframe
    ipureintro; rwa [Hsent', List.append_assoc sent] at Hsent

/-- `finish` for a response that has started. The handler has given all of it, `v`. -/
theorem wp_finish (st dates w : Loc) (c : w64) (rs buf ss : Bytes) (n : Nat) (told : Bool)
    (r : Wandler.Request) (v : Response) (closing flushed : Bool) (before rest sent : Bytes)
    (hss : Sent limits rs buf ss n told) (hm : (requests limits rs)[n]? = some (.ok r))
    (hbuf : (requests limits buf)[0]? = some (.ok r)) (valid : v.Valid)
    (parts : sendsParts r v = true) (hsent : PartsSent v closing true before sent)
    (whole : v.body = before ++ rest) :
    {{ K.inv ∗ isResponseStream st c dates ∗ ownResponseStream st dates closing true false ∗
        ownWriterAfter flushed w { v with body := rest } ∗ K.own c rs (ss ++ sent) ∗
        D.progress ⟨tcpConn GF c, n⟩ r (v.onWire r.method) true }}
      (App (Val (st @!! go.GoType.PointerType responseStream.ty @!! go!"finish")) (Val #w))
    {{ (ok : Bool), RET #ok; ownResponseStream st dates closing true false ∗
        if ok then ∃ bytes, ⌜Renders (questionOf (.ok r)) (v.onWire r.method) bytes⌝ ∗
          K.own c rs (ss ++ bytes) else True }} := by
  wp_start as ⟨#Hinv, #Hst, Hstream, Hw, Hc, Hprogress⟩
  unfold isResponseStream ownResponseStream ownWriterAfter
  iNamed Hst
  iNamed Hstream
  iunfold ownCount at Hcount
  icases Hcount with ⟨%said, %count, Hsaid, Hcount⟩
  iNamed Hw
  obtain ⟨⟨notHead, version⟩, hasBody⟩ :
      (r.method ≠ ascii "HEAD" ∧ r.proto = ascii "HTTP/1.1") ∧ v.noBody = false := by
    simpa [sendsParts] using parts
  unfold lastChunk
  wp_auto
  wp_apply wp_ResponseWriter_size $$ Hbody as ⟨Hbody, %Hlen⟩
  have Hzero : decide (W64 (rest.length : Int) = W64 0) = decide (rest = []) := by
    rw [decide_eq_decide, ← List.length_eq_zero_iff]
    constructor <;> intro h <;> word
  rw [Hzero]
  wp_join iprop(∃ head data tail : GoString, "head" ∷ head_ptr ↦ head ∗
      "data" ∷ data_ptr ↦ data ∗ "tail" ∷ tail_ptr ↦ tail ∗
      "%Hpart" ∷ ⌜head ++ data ++ tail = nextChunk rest ++ Wandler.lastChunk⌝ ∗
      "size" ∷ size_ptr ↦ W64 (rest.length : Int))
    with [head data tail size Hbody w]
    as ⟨%head, %data, %tail, Hhead_ptr, data, tail, %Hpart, size⟩
  · iexists [], [], Wandler.lastChunk
    rw [nextChunk, ite_eq_left rfl]
    iframe
    ipureintro; rfl
  · have more : rest ≠ [] := by assumption
    wp_apply wp_hexDigits
    wp_apply wp_ResponseWriter_content $$ Hbody as -
    isplitr
    · ipureintro; rfl
    iexists _, rest, _
    iframe
    ipureintro
    rw [show uint.nat (W64 (rest.length : Int)) = rest.length by word, nextChunk, ite_eq_right more,
      chunk, show crlf = go!"\r\n" by decide, show Wandler.lastChunk = go!"0\r\n\r\n" by decide]
    simp only [List.append_assoc]
    rfl
  have Hsent := hsent.more rest
  rw [← whole] at Hsent
  have Hrenders : Renders (questionOf (.ok r)) (v.onWire r.method)
      (sent ++ (head ++ data ++ tail) ++ []) := by
    rw [Hpart]
    have := Hsent.renders (question := questionOf (.ok r)) valid hasBody notHead version
    rwa [List.append_nil, ← List.append_assoc]
  wp_apply K.wp_WriteParts c rs buf ss sent head data tail [] n told (.ok r)
    (v.onWire r.method) true (fun _ => rfl) hss Hrenders hm hbuf
    $$ [$Hinv $Hc Hprogress] as %ok Hwritten
  · unfold StreamContract.owed; iexact Hprogress
  cases ok with
  | false =>
    wp_auto
    ihave Hcount := ownCount_intro $$ [$Hsaid $Hcount]
    iapply HΦ $$ %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    iframe
  | true =>
    wp_auto
    ihave Hcount := ownCount_intro $$ [$Hsaid $Hcount]
    iapply HΦ $$ %true
    iframe
    simp only [↓reduceIte]
    icases Hwritten with ⟨Hc, -⟩
    rw [List.append_nil] at Hrenders
    iexists _
    rw [← List.append_assoc ss]
    iframe
    ipureintro; exact Hrenders

omit [HasExt tcpExt] in
/-- `finish` when the client is gone. -/
theorem wp_finish_lost (st dates w : Loc) (closing : Bool) :
    {{ (ownResponseStream st dates closing true true : IProp GF) }}
      (App (Val (st @!! go.GoType.PointerType responseStream.ty @!! go!"finish")) (Val #w))
    {{ RET #false; ownResponseStream st dates closing true true }} := by
  wp_start as Hstream
  unfold ownResponseStream
  iNamed Hstream
  wp_auto
  iapply HΦ
  iframe

/-! ## What the handler gets -/

/-- What the server needs to go on with the response to the request `n` of the connection, when
`Flush` has taken the response `taken` from the handler (`ownStreamWriter`). -/
def streamTaken (st dates : Loc) (c : w64) (rs ss : Bytes) (r : Wandler.Request) (closing : Bool) :
    Option Response → IProp GF
  | none => iprop(ownResponseStream st dates closing false false ∗ K.own c rs ss)
  | some v => iprop(∃ sent, ⌜PartsSent v closing (sendsParts r v) v.body sent⌝ ∗
      ownResponseStream st dates closing (sendsParts r v) false ∗ K.own c rs (ss ++ sent))

omit package_sem in
theorem streamTaken_none (st dates : Loc) (c : w64) (rs ss : Bytes) (r : Wandler.Request)
    (closing : Bool) : streamTaken K st dates c rs ss r closing none =
      iprop(ownResponseStream st dates closing false false ∗ K.own c rs ss) := rfl

omit package_sem in
/-- It does not depend on what the handler writes later. -/
theorem streamTaken_some (st dates : Loc) (c : w64) (rs ss : Bytes) (r : Wandler.Request)
    (closing : Bool) (v : Response) (body : Bytes) :
    streamTaken K st dates c rs ss r closing (some { v with body := body }) =
      iprop(∃ sent, ⌜PartsSent v closing (sendsParts r v) body sent⌝ ∗
        ownResponseStream st dates closing (sendsParts r v) false ∗ K.own c rs (ss ++ sent)) := rfl

/-- `w.Flush()` for the handler of the request `r` on a connection of HTTP/1.1, when the field `stream`
of `w` is `target`. -/
theorem wp_ResponseWriter_Flush (st dates target w : Loc) (c : w64) (rs buf ss : Bytes) (n : Nat)
    (told : Bool) (r : Wandler.Request) (closing : Bool)
    (hss : Sent limits rs buf ss n told) (hm : (requests limits rs)[n]? = some (.ok r))
    (hbuf : (requests limits buf)[0]? = some (.ok r)) (notNull : st ≠ null)
    (htarget : target =
      if r.method ≠ ascii "HEAD" ∧ r.proto = ascii "HTTP/1.1" then st else null) :
    ⊢ K.inv -∗ isResponseStream st c dates -∗
      structFieldRef ResponseWriter go!"stream" w ↦□ target -∗
      structFieldRef ResponseWriter go!"link" w ↦□ null -∗
      canFlush D.mayGive ⟨tcpConn GF c, n⟩ r
        (streamTaken K st dates c rs ss r closing) (ownResponseStream st dates closing true true)
        w := by
  iintro #Hinv #Hst #Htarget #Hlink
  unfold canFlush StreamContract.mayGive
  iintro !> %v %flushed %ended
  wp_start as ⟨Hw, %valid, Hprogress⟩
  unfold ownStreamWriter
  icases Hw with ⟨%before, %rest, %whole, Hw, Htaken⟩
  -- what the server knows, whether this is the first call or not
  ihave Htaken : iprop(∃ (started : Bool) (sent : Bytes),
      ⌜PartsSent v closing started before sent ∧ (sendsParts r v = false → started = false)⌝ ∗
      ownResponseStream st dates closing started false ∗ K.own c rs (ss ++ sent)) $$ [Htaken]
  · cases flushed with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [streamTaken_none]
      icases Htaken with ⟨%none, Htaken⟩
      iexists false, []
      rw [List.append_nil]
      iframe
      ipureintro; exact ⟨⟨none, rfl⟩, fun _ => rfl⟩
    | true =>
      simp only [↓reduceIte]
      rw [streamTaken_some]
      icases Htaken with ⟨%sent, %Hsent, Htaken⟩
      iexists sendsParts r v, sent
      iframe
      ipureintro; exact ⟨Hsent, id⟩
  icases Htaken with ⟨%started, %sent, ⟨%Hsent, %Hnot⟩, Hstream, Hc⟩
  have Hstatus : v.status < 2 ^ 64 := by have := valid.1.2.1; omega
  unfold ownWriterAfter
  iNamed Hw
  wp_auto
  wp_join (v := #(!sendsParts r v)) at (if: _ then #true else _) with [w Hstatus]
  · by_cases allowed : r.method ≠ ascii "HEAD" ∧ r.proto = ascii "HTTP/1.1"
    · rw [ite_eq_left allowed] at htarget
      rw [htarget, decide_false_of notNull]
      wp_auto
      wp_apply wp_noBody
      rw [noBody_eq v Hstatus]
      iframe
      ipureintro
      rw [sendsParts, decide_true_of allowed.1, decide_true_of allowed.2]
      simp
    · rw [ite_eq_right allowed] at htarget
      rw [htarget, decide_true_of rfl]
      wp_auto
      iframe
      ipureintro
      have : sendsParts r v = false := by
        rw [sendsParts, Bool.and_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not,
          decide_eq_false_iff_not]
        exact .inl (Classical.not_and_iff_not_or_not.1 allowed)
      rw [this]; rfl
  cases parts : sendsParts r v with
  | false =>
    wp_auto
    obtain rfl := Hnot parts
    iapply HΦ $$ %true
    simp only [↓reduceIte]
    iframe Hprogress
    iexists before, rest
    isplitr
    · ipureintro; exact whole
    isplitr [Hstream Hc]
    · iexists fields
      iframe
    rw [streamTaken_some, parts]
    iexists sent
    iframe
    ipureintro; exact Hsent
  | true =>
    wp_auto
    obtain ⟨allowed, -⟩ : (r.method ≠ ascii "HEAD" ∧ r.proto = ascii "HTTP/1.1") ∧
        v.noBody = false := by simpa [sendsParts] using parts
    rw [ite_eq_left allowed] at htarget
    rw [htarget]
    wp_apply wp_sendPart K st dates w c rs buf ss n told r v closing started ended before rest sent
      hss hm hbuf valid parts Hsent whole
      $$ [$Hinv $Hst $Hstream $Hc $Hprogress Hstatus HfieldsAt Hflushed Hfields HfieldsCap
        Hbody] as %ok Hafter
    · unfold ownWriterAfter
      iexists fields
      iframe
    iapply HΦ $$ %ok
    cases ok with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; iexact Hafter
    | true =>
      simp only [↓reduceIte]
      icases Hafter with ⟨Hstream, Hw, ⟨%sent', %Hsent', Hc⟩, Hprogress⟩
      iframe Hprogress
      iexists v.body, []
      isplitr
      · ipureintro; rw [List.append_nil]
      unfold ownWriterAfter
      iframe Hw
      rw [streamTaken_some, parts]
      iexists sent'
      iframe
      ipureintro; exact Hsent'

end connection

end github_com.iasakura.wandler

end proof

end Perennial
