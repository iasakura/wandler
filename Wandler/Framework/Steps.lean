/-
The framework's ghost steps: what `httpInv` gives and takes at each operation of the network.

These are the parts of the proof of `Serve` that are not about Go code. They show that the invariant
has the right shape: with `ownConn`, the goroutine of a connection can receive its requests
(`http_recv`, which gives it their `queued`), take the next one to the handler (`http_turn`, which
turns `queued` into `pre`) and send its responses (`http_send`), whatever the other connections do.
To send a response, or the beginning of one that the handler goes on with, it needs the `progress`
of the handler. It can also send `100 Continue`, which takes and gives nothing (`http_continue`).
The last section applies them to the operations of the network (`wp_httpAccept`, `wp_httpRead`,
`wp_httpContinue`, `wp_httpSend`, `wp_httpClose`). `Wandler/Proof/Serve.lean` uses them for the Go
code: the loop, the parser, and the call of the handler.
-/
module

public import Wandler.Framework.Contract

@[expose] public section

noncomputable section

namespace Wandler

open Perennial Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

/-! ## The table of connections -/

theorem Tracks.other {M : GMap Conn (Bytes × Bytes)} {h : List NetEvent} {e : NetEvent}
    {x : Bytes × Bytes} (ht : Tracks M h)
    (hx : x = (received e.conn (h ++ [e]), sent e.conn (h ++ [e]))) :
    Tracks (M.insert e.conn x) (h ++ [e]) := by
  intro c
  have hins : (M.insert e.conn x).lookup c = if e.conn = c then some x else M.lookup c :=
    GMap.lookup_insert_eq_iff M e.conn c x
  by_cases hc : e.conn = c
  · right
    rw [hins, ite_eq_left hc, hx, hc]
    exact ⟨fun hf => hf e (by simp) hc, rfl⟩
  · rw [hins, ite_eq_right hc]
    have hr : received c (h ++ [e]) = received c h := by
      rw [received_append]; cases e <;> simp_all [received, NetEvent.conn]
    have hs : sent c (h ++ [e]) = sent c h := by
      rw [sent_append]; cases e <;> simp_all [sent, NetEvent.conn]
    have hf : Fresh (h ++ [e]) c ↔ Fresh h c := by simp [Fresh, or_imp, forall_and, hc]
    rw [hf, hr, hs]
    exact ht c

section steps
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable (limits : Limits)

/-- What the connection's goroutine gets for the message `m`, received as `i`. -/
def OrderedContract.given (C : OrderedContract GF) (i : ReqId) : Except Refusal Request → IProp GF
  | .ok r => C.queued i r
  | .error _ => iprop(True)

/-- What it owes for the response `v` to it. -/
def OrderedContract.owed (C : OrderedContract GF) (i : ReqId) (v : Response) :
    Except Refusal Request → IProp GF
  | .ok r => C.post i r v
  | .error why => iprop(⌜v = .refusal why⌝)

/-- What the connection's goroutine gets for the message `m`, received as `i`. -/
def StreamContract.given (C : StreamContract GF) (i : ReqId) : Except Refusal Request → IProp GF
  | .ok r => C.queued i r
  | .error _ => iprop(True)

theorem OrderedContract.toStream_given (C : OrderedContract GF) : C.toStream.given = C.given := by
  funext i m; cases m <;> rfl

/-- What it needs to send `response`, the response to `m` as far as it is known. If `ended`, this is
the whole response. -/
def StreamContract.owed (C : StreamContract GF) (i : ReqId) (response : Response) (ended : Bool) :
    Except Refusal Request → IProp GF
  | .ok r => C.progress i r response ended
  | .error why => iprop(⌜response = .refusal why⌝)

theorem OrderedContract.toStream_owed (C : OrderedContract GF) (i : ReqId) (response : Response)
    (m : Except Refusal Request) :
    C.toStream.owed i response true m ⊢ C.owed i response m := by
  cases m with
  | ok r =>
    show iprop(⌜true = true⌝ ∗ C.post i r response) ⊢ C.post i r response
    iintro ⟨-, Hpost⟩
    iexact Hpost
  | error why => exact .rfl

variable (C : StreamContract GF)

theorem inv_requests (c : Conn) (l : List (Except Refusal Request)) (stream : List StreamEvent)
    (n : Nat) (wf : Wf (wholeOf stream ++ l.mapIdx fun k m => inEvent c (n + k) m))
    (order : InOrder (wholeOf stream ++ l.mapIdx fun k m => inEvent c (n + k) m)) :
    ⊢ C.inv stream ={⊤ ∖ ↑httpN}=∗
      C.inv (stream ++ (l.mapIdx fun k m => inEvent c (n + k) m).map .whole) ∗
        [∗list] k ↦ m ∈ l, C.given ⟨c, n + k⟩ m := by
  induction l generalizing stream n with
  | nil =>
    iintro HC
    imodintro
    rw [List.mapIdx_nil, List.map_nil, List.append_nil]
    iframe HC
    iapply BigSepL.bigSepL_nil.2
    itrivial
  | cons m l ih =>
    have shift : (l.mapIdx fun k m => inEvent c (n + (k + 1)) m) =
        l.mapIdx fun k m => inEvent c (n + 1 + k) m := by
      congr 1; funext k m; congr 1; omega
    rw [List.mapIdx_cons, shift, List.append_cons] at wf order
    rw [List.mapIdx_cons, shift, List.map_cons, List.append_cons]
    have wf1 : Wf (wholeOf stream ++ [inEvent c (n + 0) m]) := ((wf_append _ _).1 wf).1
    have order1 : InOrder (wholeOf stream ++ [inEvent c (n + 0) m]) :=
      ((inOrder_append _ _).1 order).1
    rw [← wholeOf_snoc_whole] at wf order
    have ih := ih _ (n + 1) wf order
    iintro HC
    ihave Hstep : iprop(|={⊤ ∖ ↑httpN}=> C.inv (stream ++ [.whole (inEvent c (n + 0) m)]) ∗
      C.given ⟨c, n + 0⟩ m) $$ [HC]
    · cases m with
      | ok r =>
        iapply (show ⊢ C.inv stream ={⊤ ∖ ↑httpN}=∗
          C.inv (stream ++ [.whole (inEvent c (n + 0) (.ok r))]) ∗ C.given ⟨c, n + 0⟩ (.ok r) from
            C.on_req stream ⟨c, n + 0⟩ r wf1 order1) $$ HC
      | error why =>
        imod (show ⊢ C.inv stream ={⊤ ∖ ↑httpN}=∗
          C.inv (stream ++ [.whole (inEvent c (n + 0) (.error why))]) from
            C.on_bad stream ⟨c, n + 0⟩ why wf1 order1) $$ HC with HC
        imodintro
        iframe HC
        unfold StreamContract.given; itrivial
    imod Hstep with ⟨HC, Hm⟩
    imod ih $$ HC with ⟨HC, Hl⟩
    imodintro
    iframe HC
    iapply BigSepL.bigSepL_cons.2
    iframe Hm
    iapply BigSepL.bigSepL_mono (fun {k m'} _ => by
      rw [show n + 1 + k = n + (k + 1) by omega]) $$ Hl

/-- A part of the response to `m` leaves. -/
theorem inv_part {stream : List StreamEvent} {c : Conn} {n : Nat} {response : Response}
    {ended : Bool} {part : StreamEvent} (m : Except Refusal Request)
    (wf : Wf (wholeOf stream ++ [.resp ⟨c, n⟩ response]))
    (order : InOrder (wholeOf stream ++ [.resp ⟨c, n⟩ response]))
    (arrived : inEvent c n m ∈ wholeOf stream) (next : NextPart stream ⟨c, n⟩ response part) :
    ⊢ C.inv stream -∗ C.owed ⟨c, n⟩ response ended m ={⊤ ∖ ↑httpN}=∗
      C.inv (stream ++ [part]) ∗ C.owed ⟨c, n⟩ response ended m := by
  cases m with
  | ok r => exact C.on_part stream ⟨c, n⟩ r response ended part wf order arrived next
  | error why =>
    iintro HC Howed
    unfold StreamContract.owed
    icases Howed with %refused
    subst refused
    imod C.on_refuse_part stream ⟨c, n⟩ why part wf order arrived next $$ HC with HC
    imodintro
    iframe HC
    ipureintro; rfl

/-- The response to `m` is complete. -/
theorem inv_response {stream : List StreamEvent} {c : Conn} {n : Nat} {response : Response}
    (m : Except Refusal Request)
    (wf : Wf (wholeOf stream ++ [.resp ⟨c, n⟩ response]))
    (order : InOrder (wholeOf stream ++ [.resp ⟨c, n⟩ response]))
    (arrived : inEvent c n m ∈ wholeOf stream) (left : AllLeft stream ⟨c, n⟩ response) :
    ⊢ C.inv stream -∗ C.owed ⟨c, n⟩ response true m ={⊤ ∖ ↑httpN}=∗
      C.inv (stream ++ [.whole (.resp ⟨c, n⟩ response)]) := by
  cases m with
  | ok r => exact C.on_resp stream ⟨c, n⟩ r response wf order arrived left
  | error why =>
    iintro HC Howed
    unfold StreamContract.owed
    icases Howed with %refused
    subst refused
    iapply C.on_refuse stream ⟨c, n⟩ why wf order arrived left $$ HC

/-- The parts that leave as what is read of `response` grows from `old` to `new`, one after the
other. If the response is then complete, this takes what is owed for it. -/
theorem inv_parts {stream : List StreamEvent} {c : Conn} {n : Nat} {response : Response}
    {ended : Bool} (m : Except Refusal Request)
    (wf : Wf (wholeOf stream ++ [.resp ⟨c, n⟩ response]))
    (order : InOrder (wholeOf stream ++ [.resp ⟨c, n⟩ response]))
    (arrived : inEvent c n m ∈ wholeOf stream) {old : Option Seen} {new : Seen}
    (head : headOf stream ⟨c, n⟩ = old.map Seen.head)
    (shown : shownOf stream ⟨c, n⟩ = (old.map Seen.content).getD [])
    (going : ∀ seen, old = some seen → seen.ended = false)
    (sameHead : new.head = response.head) (begins : new.content <+: response.body)
    (grows : ∀ seen, old = some seen → new.head = seen.head ∧ seen.content <+: new.content)
    (whole : new.ended = true → ended = true ∧ new.content = response.body) :
    ⊢ C.inv stream -∗ C.owed ⟨c, n⟩ response ended m ={⊤ ∖ ↑httpN}=∗
      C.inv (stream ++ partsOf ⟨c, n⟩ old new) ∗
        (⌜new.ended = true⌝ ∨ C.owed ⟨c, n⟩ response ended m) := by
  have grown : shownOf stream ⟨c, n⟩ ++ new.content.drop ((old.map Seen.content).getD []).length =
      new.content := by
    rw [shown]
    cases old with
    | none => rfl
    | some seen => exact List.prefix_iff_eq_append.1 (grows seen rfl).2
  have before : (old.map Seen.ended).getD false = false := by
    cases old with
    | none => rfl
    | some seen => exact going seen rfl
  unfold partsOf
  simp only [before, Bool.not_false, Bool.and_true, ← List.append_assoc]
  iintro HC HP
  -- the head, if it is new
  ihave Hhead : iprop(|={⊤ ∖ ↑httpN}=> ∃ stream', ⌜stream' = stream ++
      (if old.isNone then [StreamEvent.head ⟨c, n⟩ new.head] else []) ∧
      wholeOf stream' = wholeOf stream ∧ headOf stream' ⟨c, n⟩ = some response.head ∧
      shownOf stream' ⟨c, n⟩ = shownOf stream ⟨c, n⟩⌝ ∗ C.inv stream' ∗
        C.owed ⟨c, n⟩ response ended m) $$ [HC HP]
  · cases old with
    | none =>
      have next : NextPart stream ⟨c, n⟩ response (.head ⟨c, n⟩ response.head) := .head head
      imod inv_part C m wf order arrived next $$ HC HP with ⟨HC, HP⟩
      imodintro
      iexists stream ++ [.head ⟨c, n⟩ response.head]
      iframe HC HP
      ipureintro
      refine ⟨by rw [sameHead]; rfl, next.wholeOf_snoc, ?_, by simp [shownOf]⟩
      rw [headOf_append, head]; simp [headOf]
    | some seen =>
      imodintro
      iexists stream
      iframe HC HP
      ipureintro
      exact ⟨by simp, rfl, by rw [head, ← sameHead, (grows seen rfl).1]; rfl, rfl⟩
  imod Hhead with ⟨%stream', ⟨%added, %same, %head', %shown'⟩, HC, HP⟩
  rw [← added]
  clear added
  rw [← same] at wf order arrived
  -- the new content
  ihave Hdata : iprop(|={⊤ ∖ ↑httpN}=> ∃ all, ⌜all = stream' ++
      (if ((old.map Seen.content).getD []).length < new.content.length then
        [StreamEvent.data ⟨c, n⟩ (new.content.drop ((old.map Seen.content).getD []).length)]
        else []) ∧
      wholeOf all = wholeOf stream' ∧ headOf all ⟨c, n⟩ = some response.head ∧
      shownOf all ⟨c, n⟩ = new.content⌝ ∗ C.inv all ∗ C.owed ⟨c, n⟩ response ended m) $$ [HC HP]
  · by_cases more : ((old.map Seen.content).getD []).length < new.content.length
    · have next : NextPart stream' ⟨c, n⟩ response (.data ⟨c, n⟩
          (new.content.drop ((old.map Seen.content).getD []).length)) :=
        .data _ (by simpa using more) head' (by rw [shown', grown]; exact begins)
      imod inv_part C m wf order arrived next $$ HC HP with ⟨HC, HP⟩
      imodintro
      iexists _
      iframe HC HP
      ipureintro
      refine ⟨by rw [ite_eq_left more], next.wholeOf_snoc, by rw [headOf_append, head']; rfl, ?_⟩
      rw [shownOf_append, shown']
      simpa [shownOf] using grown
    · imodintro
      iexists stream'
      iframe HC HP
      ipureintro
      refine ⟨by rw [ite_eq_right more, List.append_nil], rfl, head', ?_⟩
      rw [shown', ← grown, List.drop_eq_nil_iff.2 (by omega), List.append_nil]
  imod Hdata with ⟨%all, ⟨%added, %same', %head'', %shown''⟩, HC, HP⟩
  rw [← added]
  clear added
  rw [← same'] at wf order arrived
  -- the whole response, if it is complete
  cases done : new.ended with
  | false =>
    imodintro
    rw [ite_eq_right (by simp), List.append_nil]
    iframe HC
    iright; iexact HP
  | true =>
    obtain ⟨isEnded, all'⟩ := whole done
    subst isEnded
    imod inv_response C m wf order arrived ⟨head'', by rw [shown'', all']⟩ $$ HC HP with HC
    imodintro
    have same : new.response = response := by
      unfold Seen.response
      rw [sameHead, all']; rfl
    rw [ite_eq_left rfl, same]
    iframe HC
    ileft; ipureintro; rfl

variable (γ : GName)

/-- Accepting a connection: whoever accepts it owns it. If it fails, nothing happens. -/
theorem http_accept :
    ⊢ httpInvAt limits γ C ={⊤,∅}=∗ ∃ h, tcpHist h ∗
      ((tcpHist h ={∅,⊤}=∗ True) ∧
       (∀ c, ⌜Fresh h c⌝ -∗ tcpHist (h ++ [.accept c]) ={∅,⊤}=∗
         ownConn (GF := GF) γ c [] [])) := by
  unfold httpInvAt httpState
  iintro #Hinv
  imod inv_acc (E := ⊤) (N := httpN) (fun _ _ => CoPset.mem_full) $$ Hinv
    with ⟨⟨%h, %M, >Hh, >HM, >%Ht, >%Hwf, HC⟩, Hclose⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  iexists h
  iframe Hh
  isplit
  · iintro Hh
    imod Hmask
    imod Hclose $$ [Hh HM HC] with -
    · inext
      iexists h, M
      iframe Hh HM HC
      ipureintro; exact ⟨Ht, Hwf⟩
    imodintro
    itrivial
  iintro %c %Hc Hh
  have hM : M.lookup c = none := by
    rcases Ht c with ⟨-, h1⟩ | ⟨h1, -⟩
    · exact h1
    · exact absurd Hc h1
  imod Hmask
  imod Perennial.ghost_map_insert c (([], []) : Bytes × Bytes) hM $$ HM with ⟨HM, Hc⟩
  imod Hclose $$ [Hh HM HC] with -
  · inext
    iexists h ++ [.accept c], M.insert c ([], [])
    iframe Hh HM
    isplitr
    · ipureintro
      exact Ht.other (e := .accept c) (by
        simp [NetEvent.conn, received_append, sent_append, received, sent, Hc.received, Hc.sent])
    isplitr
    · ipureintro; exact wf_accept c Hwf
    · rw [streamOf_snoc, show streamAt limits h (.accept c) = [] from rfl, List.append_nil]
      iexact HC
  imodintro
  unfold ownConn
  iexact Hc

/-- The table agrees with the owner of `c`. -/
theorem tracks_owned {M : GMap Conn (Bytes × Bytes)} {h : List NetEvent} {c : Conn}
    {rs ss : Bytes} (ht : Tracks M h) (hM : M.lookup c = some (rs, ss)) :
    received c h = rs ∧ sent c h = ss := by
  rcases ht c with ⟨-, h1⟩ | ⟨-, h1⟩
  · rw [h1] at hM; cases hM
  · rw [h1] at hM; simpa using hM

/-- Receiving: the bytes `d` bring the requests they complete, each with its `queued`. If the read
fails, nothing happens. -/
theorem http_recv (c : Conn) (rs ss : Bytes) :
    ⊢ httpInvAt limits γ C -∗ ownConn γ c rs ss ={⊤,∅}=∗ ∃ h, tcpHist h ∗
      ((tcpHist h ={∅,⊤}=∗ ownConn γ c rs ss) ∧
       (∀ d, £ 1 -∗ tcpHist (h ++ [.recv c d]) ={∅,⊤}=∗ ownConn γ c (rs ++ d) ss ∗
         [∗list] k ↦ m ∈ newRequests limits rs d,
           C.given
             ⟨c, (messages (parseRequest limits) parseRequest_stable.lt rs).length + k⟩ m)) := by
  unfold httpInvAt httpState ownConn
  iintro #Hinv Hc
  imod inv_acc (E := ⊤) (N := httpN) (fun _ _ => CoPset.mem_full) $$ Hinv
    with ⟨⟨%h, %M, >Hh, >HM, >%Ht, >%Hwf, HC⟩, Hclose⟩
  icases Perennial.ghost_map_lookup $$ HM Hc with %HM
  obtain ⟨hrs, hss⟩ := tracks_owned Ht HM
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  iexists h
  iframe Hh
  isplit
  · iintro Hh
    imod Hmask
    imod Hclose $$ [Hh HM HC] with -
    · inext
      iexists h, M
      iframe Hh HM HC
      ipureintro; exact ⟨Ht, Hwf⟩
    imodintro
    iexact Hc
  · iintro %d Hlc Hh
    imod Hmask
    imod lc_fupd_elim_later $$ Hlc HC with HC
    have Hwf' := wf_recv c d Hwf
    have Horder' := inOrder_httpOf limits (h ++ [.recv c d])
    have heq := httpOf_recv limits h c d
    unfold requestsOn at heq
    rw [hrs] at heq
    have hstream : streamOf limits (h ++ [.recv c d]) = streamOf limits h ++
        (eventsAt limits h (.recv c d)).map .whole := streamOf_snoc _ _
    rw [List.append_cancel_left ((httpOf_snoc _ _).symm.trans heq)] at hstream
    rw [heq, ← wholeOf_streamOf] at Hwf' Horder'
    imod inv_requests C c _ _ _ Hwf' Horder' $$ HC with ⟨HC, Hgiven⟩
    rw [wholeOf_streamOf, ← heq] at Hwf'
    imod Perennial.ghost_map_update ((rs ++ d, ss) : Bytes × Bytes) $$ HM Hc with ⟨HM, Hc⟩
    imod Hclose $$ [Hh HM HC] with -
    · inext
      iexists h ++ [.recv c d], M.insert c (rs ++ d, ss)
      iframe Hh HM
      rw [hstream]
      isplitr
      · ipureintro
        exact Ht.other (e := .recv c d) (by
          simp [NetEvent.conn, received_append, sent_append, received, sent, hrs, hss])
      isplitr
      · ipureintro; exact Hwf'
      · iexact HC
    imodintro
    iframe Hc Hgiven

/-- The turn of the request `n`: as many responses were sent on `c`. This is not a step of the
network. The later credit comes from any step of the code before the handler's call. -/
theorem http_turn (c : Conn) (rs buf ss : Bytes) (n : Nat) (told : Bool) (r : Request)
    (hn : Sent limits rs buf ss n told)
    (hm : (messages (parseRequest limits) parseRequest_stable.lt rs)[n]? = some (.ok r)) :
    ⊢ httpInvAt limits γ C -∗ ownConn γ c rs ss -∗ C.queued ⟨c, n⟩ r -∗ £ 1 ={⊤}=∗
      ownConn γ c rs ss ∗ C.pre ⟨c, n⟩ r := by
  unfold httpInvAt httpState ownConn
  iintro #Hinv Hc Hq Hlc
  imod inv_acc (E := ⊤) (N := httpN) (fun _ _ => CoPset.mem_full) $$ Hinv
    with ⟨⟨%h, %M, >Hh, >HM, >%Ht, >%Hwf, HC⟩, Hclose⟩
  icases Perennial.ghost_map_lookup $$ HM Hc with %HM
  obtain ⟨hrs, hsent⟩ := tracks_owned Ht HM
  have hmem : inEvent c n (.ok r) ∈ httpOf limits h :=
    inEvent_mem limits c h n (.ok r) (by unfold requestsOn; rw [hrs]; exact hm)
  have hturn : InTurn (httpOf limits h) ⟨c, n⟩ := by
    show n = answered c (httpOf limits h)
    rw [(answered_httpOf c h Hwf).1]; unfold responsesOn; rw [hrs, hsent]
    exact hn.length.symm
  imod lc_fupd_elim_later $$ Hlc HC with HC
  imod C.on_turn (streamOf limits h) ⟨c, n⟩ r (by rw [wholeOf_streamOf]; exact Hwf)
    (by rw [wholeOf_streamOf]; exact inOrder_httpOf limits h)
    (by rw [wholeOf_streamOf]; exact hmem) (by rw [wholeOf_streamOf]; exact hturn)
    $$ HC Hq with ⟨HC, Hpre⟩
  imod Hclose $$ [Hh HM HC] with -
  · inext
    iexists h, M
    iframe Hh HM HC
    ipureintro; exact ⟨Ht, Hwf⟩
  imodintro
  iframe Hc Hpre

/-- Sending: the piece `d` of a response of which `a` was sent and `b` is still to be sent. The
bytes `a ++ d ++ b` are the response `v` to the message `m`, the oldest one that has no response.
`m` is the first message of `buf`, which is what follows those that have one (`Sent`). What is owed
for `v` is taken when the last piece leaves. Before that, it is kept. The response may grow before
the next piece: `v` is what the handler has given so far, and `b` is any bytes that would complete
it. -/
theorem http_send (c : Conn) (rs buf ss a d b : Bytes) (n : Nat) (told : Bool)
    (m : Except Refusal Request) (v : Response) (ended : Bool) (last : b = [] → ended = true)
    (hss : Sent limits rs buf ss n told) (hr : Renders (questionOf m) v (a ++ d ++ b)) (hd : d ≠ [])
    (hm : (messages (parseRequest limits) parseRequest_stable.lt rs)[n]? = some m)
    (hbuf : (messages (parseRequest limits) parseRequest_stable.lt buf)[0]? = some m) :
    ⊢ httpInvAt limits γ C -∗ ownConn γ c rs (ss ++ a) -∗ C.owed ⟨c, n⟩ v ended m -∗ £ 1 ={⊤,∅}=∗
      ∃ h, tcpHist h ∗ (tcpHist (h ++ [.send c d]) ={∅,⊤}=∗
        ownConn γ c rs (ss ++ a ++ d) ∗ (⌜b = []⌝ ∨ C.owed ⟨c, n⟩ v ended m)) := by
  unfold httpInvAt httpState ownConn
  iintro #Hinv Hc HP Hlc
  imod inv_acc (E := ⊤) (N := httpN) (fun _ _ => CoPset.mem_full) $$ Hinv
    with ⟨⟨%h, %M, >Hh, >HM, >%Ht, >%Hwf, HC⟩, Hclose⟩
  icases Perennial.ghost_map_lookup $$ HM Hc with %HM
  obtain ⟨hrs, hsent⟩ := tracks_owned Ht HM
  have Ht' : Tracks (M.insert c (rs, ss ++ a ++ d)) (h ++ [.send c d]) :=
    Ht.other (e := .send c d) (by
      simp [NetEvent.conn, received_append, sent_append, received, sent, hrs, hsent])
  have hreq : requestsOn limits c h = messages (parseRequest limits) parseRequest_stable.lt rs := by
    unfold requestsOn; rw [hrs]
  have hss' : Sent limits (received c h) buf ss n told := by rw [hrs]; exact hss
  have hresp : (responsesOn limits c h).length = n :=
    responsesOn_length hsent hss' hbuf (b := d ++ b) (by simpa using hr) (by simp [hd])
  have Hwf' := wf_resp (v := v) Hwf (by
    rw [hresp, hreq]; exact (List.getElem?_eq_some_iff.1 hm).1)
  rw [hresp] at Hwf'
  have Horder' : InOrder (httpOf limits h ++ [.resp ⟨c, n⟩ v]) :=
    (inOrder_snoc _ _).2 ⟨inOrder_httpOf limits h, by
      rw [← hresp, InPlace, (answered_httpOf c h Hwf).1]⟩
  have hmem := inEvent_mem limits c h n m (by rw [hreq]; exact hm)
  obtain ⟨old, new, hstream, head, shown, going, grows, whole⟩ :=
    streamOf_send hsent hss' hbuf hr hd Hwf
  have HwfNew : Wf (httpOf limits (h ++ [.send c d])) := by
    by_cases hlast : b = []
    · subst hlast
      rw [List.append_nil] at hr
      rw [httpOf_send_last hsent hss' hbuf hr hd Hwf]; exact Hwf'
    · rw [httpOf_send_part hsent hss' hbuf hr hlast]; exact Hwf
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  iexists h
  iframe Hh
  iintro Hh
  imod Hmask
  imod Perennial.ghost_map_update ((rs, ss ++ a ++ d) : Bytes × Bytes) $$ HM Hc with ⟨HM, Hc⟩
  imod lc_fupd_elim_later $$ Hlc HC with HC
  -- the parts that the piece adds
  ihave Hparts : iprop(|={⊤ ∖ ↑httpN}=> C.inv (streamOf limits (h ++ [.send c d])) ∗
      (⌜b = []⌝ ∨ C.owed ⟨c, n⟩ v ended m)) $$ [HC HP]
  · rw [hstream]
    cases new with
    | none =>
      have more : b ≠ [] := fun hlast => by cases whole hlast
      imodintro
      rw [show ((none : Option Seen).map (partsOf ⟨c, n⟩ old)).getD [] = [] from rfl,
        List.append_nil]
      iframe HC
      iright; iexact HP
    | some seen =>
      rw [show ((some seen).map (partsOf ⟨c, n⟩ old)).getD [] = partsOf ⟨c, n⟩ old seen from rfl]
      obtain ⟨sameHead, begins, grows, going'⟩ := grows seen rfl
      have hlast : seen.ended = true → b = [] := fun done =>
        Classical.byContradiction fun more => by rw [going' more] at done; cases done
      rw [← wholeOf_streamOf] at Hwf' Horder' hmem
      imod inv_parts C m Hwf' Horder' hmem head shown going sameHead begins grows
        (fun done => ⟨last (hlast done), by cases whole (hlast done); rfl⟩) $$ HC HP with ⟨HC, HP⟩
      imodintro
      iframe HC
      icases HP with (%done | HP)
      · ileft; ipureintro; exact hlast done
      · iright; iexact HP
  imod Hparts with ⟨HC, HP⟩
  imod Hclose $$ [Hh HM HC] with -
  · inext
    iexists h ++ [.send c d], M.insert c (rs, ss ++ a ++ d)
    iframe Hh HM HC
    ipureintro; exact ⟨Ht', HwfNew⟩
  imodintro
  iframe Hc HP

/-- Sending the piece `d` of `continueResponse`, of which `a` was sent and `b` is still to be sent,
to a client that may wait for it. Nothing happens in the HTTP history. -/
theorem http_continue (c : Conn) (rs buf ss a d b : Bytes) (n : Nat)
    (hss : Sent limits rs buf ss n false) (expects : expectsContinue limits buf = true)
    (whole : a ++ d ++ b = continueResponse) :
    ⊢ httpInvAt limits γ C -∗ ownConn γ c rs (ss ++ a) ={⊤,∅}=∗
      ∃ h, tcpHist h ∗ (tcpHist (h ++ [.send c d]) ={∅,⊤}=∗ ownConn γ c rs (ss ++ a ++ d)) := by
  unfold httpInvAt httpState ownConn
  iintro #Hinv Hc
  imod inv_acc (E := ⊤) (N := httpN) (fun _ _ => CoPset.mem_full) $$ Hinv
    with ⟨⟨%h, %M, >Hh, >HM, >%Ht, >%Hwf, HC⟩, Hclose⟩
  icases Perennial.ghost_map_lookup $$ HM Hc with %HM
  obtain ⟨hrs, hsent⟩ := tracks_owned Ht HM
  have Ht' : Tracks (M.insert c (rs, ss ++ a ++ d)) (h ++ [.send c d]) :=
    Ht.other (e := .send c d) (by
      simp [NetEvent.conn, received_append, sent_append, received, sent, hrs, hsent])
  have heq := httpOf_send_continue (d := d) hsent (by rw [hrs]; exact hss) expects whole
  have same := streamOf_send_continue (d := d) hsent (by rw [hrs]; exact hss) expects whole
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  iexists h
  iframe Hh
  iintro Hh
  imod Hmask
  imod Perennial.ghost_map_update ((rs, ss ++ a ++ d) : Bytes × Bytes) $$ HM Hc with ⟨HM, Hc⟩
  imod Hclose $$ [Hh HM HC] with -
  · inext
    iexists h ++ [.send c d], M.insert c (rs, ss ++ a ++ d)
    iframe Hh HM
    rw [heq, same]
    iframe HC
    ipureintro; exact ⟨Ht', Hwf⟩
  imodintro
  iexact Hc

/-- Closing a connection changes nothing that the framework tracks. -/
theorem http_close (c : Conn) :
    ⊢ httpInvAt limits γ C ={⊤,∅}=∗ ∃ h, tcpHist (GF := GF) h ∗
      (tcpHist (if IsOpen h c then h ++ [.close c] else h) ={∅,⊤}=∗ True) := by
  unfold httpInvAt httpState
  iintro #Hinv
  imod inv_acc (E := ⊤) (N := httpN) (fun _ _ => CoPset.mem_full) $$ Hinv
    with ⟨⟨%h, %M, >Hh, >HM, >%Ht, >%Hwf, HC⟩, Hclose⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  iexists h
  iframe Hh
  iintro Hh
  imod Hmask
  by_cases ho : IsOpen h c
  · rw [ite_eq_left ho]
    have Ht' : Tracks M (h ++ [.close c]) := by
      intro c'
      have hf : Fresh (h ++ [.close c]) c' ↔ Fresh h c' := by
        have : Fresh h c' → c ≠ c' := by
          rintro hf rfl; exact hf _ ho.1 rfl
        simp only [Fresh, List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq]
        exact ⟨fun h => h.1, fun h => ⟨h, this h⟩⟩
      rw [hf]
      simpa [received_append, sent_append, received, sent] using Ht c'
    imod Hclose $$ [Hh HM HC] with -
    · inext
      iexists h ++ [.close c], M
      iframe Hh HM
      rw [httpOf_snoc, show eventsAt limits h (.close c) = [] from rfl, List.append_nil,
        streamOf_snoc, show streamAt limits h (.close c) = [] from rfl, List.append_nil]
      iframe HC
      ipureintro; exact ⟨Ht', Hwf⟩
    imodintro
    itrivial
  · rw [ite_eq_right ho]
    imod Hclose $$ [Hh HM HC] with -
    · inext
      iexists h, M
      iframe Hh HM HC
      ipureintro; exact ⟨Ht, Hwf⟩
    imodintro
    itrivial

end steps

/-! ## At the operations of the network -/

section ops
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
variable [go_gctx : GoGlobalContext] [go.IntoValInj GoString] [go.IntoValInj w64]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable (limits : Limits) (C : StreamContract GF) (γ : GName)

theorem wp_httpAccept (l : w64) (Φ : val → IProp GF) :
    ⊢ httpInvAt limits γ C -∗
      (Φ (PairV #(W64 0) #false) ∧
       (∀ c : w64, ownConn γ (tcpConn GF c) [] [] -∗ Φ (PairV #c #true))) -∗
      WP (ExternalOp tcpExt.name "Accept" (Val #l)) {{ Φ }} := by
  iintro #Hinv HΦ
  iapply wp_tcpAccept
  rw [Std.LawfulSet.diff_empty]
  inext
  imod http_accept limits C γ $$ Hinv with ⟨%h, Hh, Hdone⟩
  imodintro
  iexists h
  iframe Hh
  iintro %c %ok ⟨-, Hh⟩
  cases ok with
  | false =>
    rw [ite_eq_right (by decide)]
    icases Hh with ⟨%zero, Hh⟩
    subst zero
    icases Hdone with ⟨Hdone, -⟩
    imod Hdone $$ Hh with -
    iintro !> -
    icases HΦ with ⟨HΦ, -⟩
    iexact HΦ
  | true =>
    rw [ite_eq_left rfl]
    icases Hh with ⟨%fresh, Hh⟩
    icases Hdone with ⟨-, Hdone⟩
    imod Hdone $$ %(tcpConn GF c) %fresh Hh with Hc
    iintro !> -
    icases HΦ with ⟨-, HΦ⟩
    iapply HΦ $$ Hc

theorem wp_httpRead (c max : w64) (rs ss : Bytes) (Φ : val → IProp GF) :
    ⊢ httpInvAt limits γ C -∗ ownConn γ (tcpConn GF c) rs ss -∗
      ((ownConn γ (tcpConn GF c) rs ss -∗ Φ (PairV #(go!"") #false)) ∧
       (∀ d : GoString, ⌜d ≠ []⌝ -∗ ownConn γ (tcpConn GF c) (rs ++ d) ss -∗
         ([∗list] k ↦ m ∈ newRequests limits rs d,
           C.given ⟨tcpConn GF c,
             (messages (parseRequest limits) parseRequest_stable.lt rs).length + k⟩ m) -∗
         Φ (PairV #d #true))) -∗
      WP (ExternalOp tcpExt.name "Read" (Val (PairV #c #max))) {{ Φ }} := by
  iintro #Hinv Hc HΦ
  iapply wp_tcpRead
  rw [Std.LawfulSet.diff_empty]
  inext
  imod http_recv limits C γ (tcpConn GF c) rs ss $$ Hinv Hc with ⟨%h, Hh, Hdone⟩
  imodintro
  iexists h
  iframe Hh
  iintro %d %ok ⟨Hlc, Hh⟩
  cases ok with
  | false =>
    rw [ite_eq_right (by decide)]
    icases Hh with ⟨%nothing, Hh⟩
    subst nothing
    icases Hdone with ⟨Hdone, -⟩
    imod Hdone $$ Hh with Hc
    iintro !> -
    icases HΦ with ⟨HΦ, -⟩
    iapply HΦ $$ Hc
  | true =>
    rw [ite_eq_left rfl]
    icases Hh with ⟨%got, Hh⟩
    icases Hdone with ⟨-, Hdone⟩
    imod Hdone $$ %d Hlc Hh with ⟨Hc, Hgiven⟩
    iintro !> -
    icases HΦ with ⟨-, HΦ⟩
    iapply HΦ $$ %d %(got.1) Hc Hgiven

/-- Sending the bytes `d` of a response, where `a` was sent before and `b` is still to be sent. If
the write succeeds after the whole response, the connection is ready for the next one. If it fails,
some of `d` may have been sent, and the connection can only be closed. -/
theorem wp_httpSend (c : w64) (rs buf ss a d b : Bytes) (n : Nat) (told : Bool)
    (m : Except Refusal Request) (v : Response) (ended : Bool) (last : b = [] → ended = true)
    (hss : Sent limits rs buf ss n told) (hr : Renders (questionOf m) v (a ++ d ++ b))
    (hm : (messages (parseRequest limits) parseRequest_stable.lt rs)[n]? = some m)
    (hbuf : (messages (parseRequest limits) parseRequest_stable.lt buf)[0]? = some m)
    (Φ : val → IProp GF) :
    ⊢ httpInvAt limits γ C -∗ ownConn γ (tcpConn GF c) rs (ss ++ a) -∗
      C.owed ⟨tcpConn GF c, n⟩ v ended m -∗
      ((ownConn γ (tcpConn GF c) rs (ss ++ a ++ d) -∗
          (⌜b = []⌝ ∨ C.owed ⟨tcpConn GF c, n⟩ v ended m) -∗ Φ #true) ∧ Φ #false) -∗
      WP (ExternalOp tcpExt.name "Write" (Val (PairV #c #(d : GoString)))) {{ Φ }} := by
  iintro #Hinv Hc HP HΦ
  iapply wp_tcpWrite c d (fun rest => iprop(∃ before, ⌜d = before ++ rest⌝ ∗
    ownConn γ (tcpConn GF c) rs (ss ++ (a ++ before)) ∗
      (⌜rest ++ b = []⌝ ∨ C.owed ⟨tcpConn GF c, n⟩ v ended m))) Φ
    $$ [] [Hc HP] [HΦ]
  · iintro !> %d₁ %d₂ %Hd ⟨%before, %Hbefore, Hc, HP⟩ Hlc
    icases HP with (%Hnil | HP)
    · exact absurd (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 Hnil).1).1 Hd
    imod http_send limits C γ (tcpConn GF c) rs buf ss (a ++ before) d₁ (d₂ ++ b) n told m v ended
      (fun none => last (List.append_eq_nil_iff.1 none).2) hss
      (by rw [Hbefore] at hr; simpa using hr) Hd hm hbuf $$ Hinv Hc HP Hlc with ⟨%h, Hh, Hdone⟩
    imodintro
    iexists h
    iframe Hh
    iintro - Hh
    imod Hdone $$ Hh with ⟨Hc, HP⟩
    imodintro
    iexists before ++ d₁
    rw [show ss ++ (a ++ (before ++ d₁)) = ss ++ (a ++ before) ++ d₁ by simp]
    iframe Hc HP
    ipureintro; simpa using Hbefore
  · iexists []
    rw [List.append_nil]
    iframe Hc
    isplitr
    · ipureintro; rfl
    · iright; iexact HP
  · isplit
    · iintro ⟨%before, %Hbefore, Hc, HP⟩
      icases HΦ with ⟨HΦ, -⟩
      rw [List.append_nil] at Hbefore
      subst Hbefore
      rw [List.nil_append, ← List.append_assoc]
      iapply HΦ $$ Hc HP
    · iintro %rest -
      icases HΦ with ⟨-, HΦ⟩
      iexact HΦ

/-- Sending `continueResponse` to a client that may wait for it. If the write fails, a part of it
may have been sent, and the connection can only be closed. -/
theorem wp_httpContinue (c : w64) (rs buf ss : Bytes) (n : Nat)
    (hss : Sent limits rs buf ss n false) (expects : expectsContinue limits buf = true)
    (Φ : val → IProp GF) :
    ⊢ httpInvAt limits γ C -∗ ownConn γ (tcpConn GF c) rs ss -∗
      ((ownConn γ (tcpConn GF c) rs (ss ++ continueResponse) -∗ Φ #true) ∧ Φ #false) -∗
      WP (ExternalOp tcpExt.name "Write" (Val (PairV #c #(continueResponse : GoString))))
        {{ Φ }} := by
  iintro #Hinv Hc HΦ
  iapply wp_tcpWrite c continueResponse (fun rest => iprop(∃ a, ⌜continueResponse = a ++ rest⌝ ∗
    ownConn γ (tcpConn GF c) rs (ss ++ a))) Φ $$ [] [Hc] [HΦ]
  · iintro !> %d₁ %d₂ - ⟨%a, %Ha, Hc⟩ -
    imod http_continue limits C γ (tcpConn GF c) rs buf ss a d₁ d₂ n hss expects
      (by rw [List.append_assoc, ← Ha]) $$ Hinv Hc with ⟨%h, Hh, Hdone⟩
    imodintro
    iexists h
    iframe Hh
    iintro - Hh
    imod Hdone $$ Hh with Hc
    imodintro
    iexists a ++ d₁
    rw [← List.append_assoc]
    iframe Hc
    ipureintro; simpa using Ha
  · iexists []
    rw [List.append_nil]
    iframe Hc
    ipureintro; rfl
  · isplit
    · iintro ⟨%a, %Ha, Hc⟩
      icases HΦ with ⟨HΦ, -⟩
      rw [List.append_nil] at Ha
      rw [Ha]
      iapply HΦ $$ Hc
    · iintro %rest -
      icases HΦ with ⟨-, HΦ⟩
      iexact HΦ

theorem wp_httpClose (c : w64) (Φ : val → IProp GF) :
    ⊢ httpInvAt limits γ C -∗ Φ #() -∗ WP (ExternalOp tcpExt.name "Close" (Val #c)) {{ Φ }} := by
  iintro #Hinv HΦ
  iapply wp_tcpClose
  rw [Std.LawfulSet.diff_empty]
  inext
  imod http_close limits C γ (tcpConn GF c) $$ Hinv with ⟨%h, Hh, Hdone⟩
  imodintro
  iexists h
  iframe Hh
  iintro ⟨-, Hh⟩
  imod Hdone $$ Hh with -
  iintro !> -
  iexact HΦ

end ops

end Wandler
