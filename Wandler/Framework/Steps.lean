/-
The framework's ghost steps: what `httpInv` gives and takes at each operation of the network.

These are the parts of the proof of `Serve` that are not about Go code. They show that the
invariant has the right shape: with `ownConn`, the goroutine of a connection can receive its
requests (`http_recv`, which gives it their `queued`), take the next one to the handler
(`http_turn`, which turns `queued` into `pre`) and send its responses (`http_send`, which takes
their `post`), whatever the other connections do. It can also send `100 Continue`, which takes and
gives nothing (`http_continue`). The last section applies them to the operations of the network
(`wp_httpAccept`, `wp_httpRead`, `wp_httpContinue`, `wp_httpRespond`, `wp_httpClose`).
`Wandler/Proof/Serve.lean` uses them for the Go code: the loop, the parser, and the call of the
handler.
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
variable (limits : Limits) (C : OrderedContract GF)

/-- What the connection's goroutine gets for the message `m`, received as `i`. -/
def OrderedContract.given (i : ReqId) : Except Refusal Request → IProp GF
  | .ok r => C.queued i r
  | .error _ => iprop(True)

/-- What it owes for the response `v` to it. -/
def OrderedContract.owed (i : ReqId) (v : Response) : Except Refusal Request → IProp GF
  | .ok r => C.post i r v
  | .error why => iprop(⌜v = .refusal why⌝)

theorem inv_requests (c : Conn) (l : List (Except Refusal Request)) (H : List Event) (n : Nat)
    (wf : Wf (H ++ l.mapIdx fun k m => inEvent c (n + k) m))
    (order : InOrder (H ++ l.mapIdx fun k m => inEvent c (n + k) m)) :
    ⊢ C.inv H ={⊤ ∖ ↑httpN}=∗ C.inv (H ++ l.mapIdx fun k m => inEvent c (n + k) m) ∗
      [∗list] k ↦ m ∈ l, C.given ⟨c, n + k⟩ m := by
  induction l generalizing H n with
  | nil =>
    iintro HC
    imodintro
    rw [List.mapIdx_nil, List.append_nil]
    iframe HC
    iapply BigSepL.bigSepL_nil.2
    itrivial
  | cons m l ih =>
    have shift : (l.mapIdx fun k m => inEvent c (n + (k + 1)) m) =
        l.mapIdx fun k m => inEvent c (n + 1 + k) m := by
      congr 1; funext k m; congr 1; omega
    rw [List.mapIdx_cons, shift, List.append_cons] at wf order ⊢
    have wf1 : Wf (H ++ [inEvent c (n + 0) m]) := ((wf_append _ _).1 wf).1
    have order1 : InOrder (H ++ [inEvent c (n + 0) m]) := ((inOrder_append _ _).1 order).1
    have ih := ih _ (n + 1) wf order
    iintro HC
    ihave Hstep : iprop(|={⊤ ∖ ↑httpN}=> C.inv (H ++ [inEvent c (n + 0) m]) ∗
      C.given ⟨c, n + 0⟩ m) $$ [HC]
    · cases m with
      | ok r =>
        iapply (show ⊢ C.inv H ={⊤ ∖ ↑httpN}=∗ C.inv (H ++ [inEvent c (n + 0) (.ok r)]) ∗
          C.given ⟨c, n + 0⟩ (.ok r) from C.on_req H ⟨c, n + 0⟩ r wf1 order1) $$ HC
      | error why =>
        imod (show ⊢ C.inv H ={⊤ ∖ ↑httpN}=∗ C.inv (H ++ [inEvent c (n + 0) (.error why)])
          from C.on_bad H ⟨c, n + 0⟩ why wf1 order1) $$ HC with HC
        imodintro
        iframe HC
        unfold OrderedContract.given; itrivial
    imod Hstep with ⟨HC, Hm⟩
    imod ih $$ HC with ⟨HC, Hl⟩
    imodintro
    iframe HC
    iapply BigSepL.bigSepL_cons.2
    iframe Hm
    iapply BigSepL.bigSepL_mono (fun {k m'} _ => by
      rw [show n + 1 + k = n + (k + 1) by omega]) $$ Hl

theorem inv_response {H : List Event} {c : Conn} {n : Nat} {v : Response}
    (m : Except Refusal Request)
    (wf : Wf (H ++ [.resp ⟨c, n⟩ v])) (order : InOrder (H ++ [.resp ⟨c, n⟩ v]))
    (hm : inEvent c n m ∈ H) :
    ⊢ C.inv H -∗ C.owed ⟨c, n⟩ v m ={⊤ ∖ ↑httpN}=∗ C.inv (H ++ [.resp ⟨c, n⟩ v]) := by
  cases m with
  | ok r => exact C.on_resp H ⟨c, n⟩ r v wf order hm
  | error why =>
    iintro HC Howed
    unfold OrderedContract.owed
    icases Howed with %hv
    subst hv
    iapply C.on_refuse H ⟨c, n⟩ why wf order hm $$ HC

/-- Whoever may send the response `v` knows that the application would accept it now: what follows
from its invariant for the history with `v` is true. Nothing is given up to know it. -/
theorem inv_possible {H : List Event} {c : Conn} {n : Nat} {v : Response}
    (m : Except Refusal Request)
    (wf : Wf (H ++ [.resp ⟨c, n⟩ v])) (order : InOrder (H ++ [.resp ⟨c, n⟩ v]))
    (hm : inEvent c n m ∈ H) :
    ⊢ C.inv H -∗ C.owed ⟨c, n⟩ v m ={⊤ ∖ ↑httpN}=∗
      C.inv H ∗ C.owed ⟨c, n⟩ v m ∗ ⌜C.Possible (H ++ [.resp ⟨c, n⟩ v])⌝ := by
  by_cases possible : C.Possible (H ++ [.resp ⟨c, n⟩ v])
  · iintro HC Howed
    imodintro
    iframe HC Howed
    ipureintro; exact possible
  · -- a false fact would follow: then the response could not be owed
    unfold OrderedContract.Possible at possible
    obtain ⟨fact, possible⟩ := Classical.not_forall.1 possible
    obtain ⟨follows, false⟩ := Classical.not_imp.1 possible
    iintro HC Howed
    imod inv_response C m wf order hm $$ HC Howed with HC
    imod follows $$ HC with %fact
    exact absurd fact false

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
    with ⟨⟨%h, %M, >Hh, >HM, >%Ht, >%Hwf, >%Hparts, HC⟩, Hclose⟩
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
      ipureintro; exact ⟨Ht, Hwf, Hparts⟩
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
    isplitr
    · ipureintro; exact partsFit_other (by simp) Hparts
    · rw [httpOf_snoc, show eventsAt limits h (.accept c) = [] from rfl, List.append_nil]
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
    with ⟨⟨%h, %M, >Hh, >HM, >%Ht, >%Hwf, >%Hparts, HC⟩, Hclose⟩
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
      ipureintro; exact ⟨Ht, Hwf, Hparts⟩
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
    rw [heq] at Hwf' Horder'
    imod inv_requests C c _ _ _ Hwf' Horder' $$ HC with ⟨HC, Hgiven⟩
    imod Perennial.ghost_map_update ((rs ++ d, ss) : Bytes × Bytes) $$ HM Hc with ⟨HM, Hc⟩
    imod Hclose $$ [Hh HM HC] with -
    · inext
      iexists h ++ [.recv c d], M.insert c (rs ++ d, ss)
      iframe Hh HM
      rw [heq]
      isplitr
      · ipureintro
        exact Ht.other (e := .recv c d) (by
          simp [NetEvent.conn, received_append, sent_append, received, sent, hrs, hss])
      isplitr
      · ipureintro; exact Hwf'
      isplitr
      · ipureintro; exact partsFit_other (by simp) Hparts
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
    with ⟨⟨%h, %M, >Hh, >HM, >%Ht, >%Hwf, >%Hparts, HC⟩, Hclose⟩
  icases Perennial.ghost_map_lookup $$ HM Hc with %HM
  obtain ⟨hrs, hsent⟩ := tracks_owned Ht HM
  have hmem : inEvent c n (.ok r) ∈ httpOf limits h :=
    inEvent_mem limits c h n (.ok r) (by unfold requestsOn; rw [hrs]; exact hm)
  have hturn : InTurn (httpOf limits h) ⟨c, n⟩ := by
    show n = answered c (httpOf limits h)
    rw [(answered_httpOf c h Hwf).1]; unfold responsesOn; rw [hrs, hsent]
    exact hn.length.symm
  imod lc_fupd_elim_later $$ Hlc HC with HC
  imod C.on_turn _ ⟨c, n⟩ r Hwf (inOrder_httpOf limits h) hmem hturn $$ HC Hq with ⟨HC, Hpre⟩
  imod Hclose $$ [Hh HM HC] with -
  · inext
    iexists h, M
    iframe Hh HM HC
    ipureintro; exact ⟨Ht, Hwf, Hparts⟩
  imodintro
  iframe Hc Hpre

/-- Sending: the piece `d` of a response of which `a` was sent and `b` is still to be sent. The
bytes `a ++ d ++ b` are the response `v` to the message `m`, the oldest one that has no response.
`m` is the first message of `buf`, which is what follows those that have one (`Sent`). Its `post` is
needed only when the last piece leaves; before that, it is kept. -/
theorem http_send (c : Conn) (rs buf ss a d b : Bytes) (n : Nat) (told : Bool)
    (m : Except Refusal Request) (v : Response)
    (hss : Sent limits rs buf ss n told) (hr : Renders (questionOf m) v (a ++ d ++ b)) (hd : d ≠ [])
    (hm : (messages (parseRequest limits) parseRequest_stable.lt rs)[n]? = some m)
    (hbuf : (messages (parseRequest limits) parseRequest_stable.lt buf)[0]? = some m) :
    ⊢ httpInvAt limits γ C -∗ ownConn γ c rs (ss ++ a) -∗ C.owed ⟨c, n⟩ v m -∗ £ 1 ={⊤,∅}=∗
      ∃ h, tcpHist h ∗ (tcpHist (h ++ [.send c d]) ={∅,⊤}=∗
        ownConn γ c rs (ss ++ a ++ d) ∗ (⌜b = []⌝ ∨ C.owed ⟨c, n⟩ v m)) := by
  unfold httpInvAt httpState ownConn
  iintro #Hinv Hc Howed Hlc
  imod inv_acc (E := ⊤) (N := httpN) (fun _ _ => CoPset.mem_full) $$ Hinv
    with ⟨⟨%h, %M, >Hh, >HM, >%Ht, >%Hwf, >%Hparts, HC⟩, Hclose⟩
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
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  iexists h
  iframe Hh
  iintro Hh
  imod Hmask
  imod Perennial.ghost_map_update ((rs, ss ++ a ++ d) : Bytes × Bytes) $$ HM Hc with ⟨HM, Hc⟩
  -- the parts that the piece adds
  imod lc_fupd_elim_later $$ Hlc HC with HC
  imod inv_possible C m Hwf' Horder' hmem $$ HC Howed with ⟨HC, Howed, %possible⟩
  have Hparts' := partsFit_send hsent hss' hbuf hr hd Hwf possible Hparts
  by_cases hlast : b = []
  · -- the last piece
    subst hlast
    rw [List.append_nil] at hr
    have heq := httpOf_send_last hsent hss' hbuf hr hd Hwf
    imod inv_response C m Hwf' Horder' hmem $$ HC Howed with HC
    imod Hclose $$ [Hh HM HC] with -
    · inext
      iexists h ++ [.send c d], M.insert c (rs, ss ++ a ++ d)
      iframe Hh HM
      rw [heq]
      iframe HC
      ipureintro; exact ⟨Ht', Hwf', Hparts'⟩
    imodintro
    iframe Hc
    ileft; ipureintro; rfl
  · -- more to send
    have heq := httpOf_send_part hsent hss' hbuf hr hlast
    imod Hclose $$ [Hh HM HC] with -
    · inext
      iexists h ++ [.send c d], M.insert c (rs, ss ++ a ++ d)
      iframe Hh HM
      rw [heq]
      iframe HC
      ipureintro; exact ⟨Ht', Hwf, Hparts'⟩
    imodintro
    iframe Hc
    iright; iexact Howed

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
    with ⟨⟨%h, %M, >Hh, >HM, >%Ht, >%Hwf, >%Hparts, HC⟩, Hclose⟩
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
    ipureintro; exact ⟨Ht', Hwf, Hparts⟩
  imodintro
  iexact Hc

/-- Closing a connection changes nothing that the framework tracks. -/
theorem http_close (c : Conn) :
    ⊢ httpInvAt limits γ C ={⊤,∅}=∗ ∃ h, tcpHist (GF := GF) h ∗
      (tcpHist (if IsOpen h c then h ++ [.close c] else h) ={∅,⊤}=∗ True) := by
  unfold httpInvAt httpState
  iintro #Hinv
  imod inv_acc (E := ⊤) (N := httpN) (fun _ _ => CoPset.mem_full) $$ Hinv
    with ⟨⟨%h, %M, >Hh, >HM, >%Ht, >%Hwf, >%Hparts, HC⟩, Hclose⟩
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
      rw [httpOf_snoc, show eventsAt limits h (.close c) = [] from rfl, List.append_nil]
      iframe HC
      ipureintro; exact ⟨Ht', Hwf, partsFit_other (by simp) Hparts⟩
    imodintro
    itrivial
  · rw [ite_eq_right ho]
    imod Hclose $$ [Hh HM HC] with -
    · inext
      iexists h, M
      iframe Hh HM HC
      ipureintro; exact ⟨Ht, Hwf, Hparts⟩
    imodintro
    itrivial

end steps

/-! ## At the operations of the network -/

section ops
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
variable [go_gctx : GoGlobalContext] [go.IntoValInj GoString] [go.IntoValInj w64]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable (limits : Limits) (C : OrderedContract GF) (γ : GName)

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

/-- Sending a whole response. If the write succeeds, the connection is ready for the next one.
If it fails, some of the response may have been sent, and the connection can only be closed. -/
theorem wp_httpRespond (c : w64) (rs buf ss : Bytes) (n : Nat) (told : Bool)
    (m : Except Refusal Request) (v : Response) (bytes : Bytes)
    (hss : Sent limits rs buf ss n told) (hr : Renders (questionOf m) v bytes)
    (hm : (messages (parseRequest limits) parseRequest_stable.lt rs)[n]? = some m)
    (hbuf : (messages (parseRequest limits) parseRequest_stable.lt buf)[0]? = some m)
    (Φ : val → IProp GF) :
    ⊢ httpInvAt limits γ C -∗ ownConn γ (tcpConn GF c) rs ss -∗ C.owed ⟨tcpConn GF c, n⟩ v m -∗
      ((ownConn γ (tcpConn GF c) rs (ss ++ bytes) -∗ Φ #true) ∧ Φ #false) -∗
      WP (ExternalOp tcpExt.name "Write" (Val (PairV #c #(bytes : GoString))))
        {{ Φ }} := by
  iintro #Hinv Hc Howed HΦ
  iapply wp_tcpWrite c (bytes) (fun rest => iprop(∃ a, ⌜bytes = a ++ rest⌝ ∗
    ownConn γ (tcpConn GF c) rs (ss ++ a) ∗ (⌜rest = []⌝ ∨ C.owed ⟨tcpConn GF c, n⟩ v m))) Φ
    $$ [] [Hc Howed] [HΦ]
  · iintro !> %d₁ %d₂ %Hd ⟨%a, %Ha, Hc, Howed⟩ Hlc
    icases Howed with (%Hnil | Howed)
    · exact absurd (List.append_eq_nil_iff.1 Hnil).1 Hd
    imod http_send limits C γ (tcpConn GF c) rs buf ss a d₁ d₂ n told m v hss
      (by rw [List.append_assoc, ← Ha]; exact hr) Hd hm hbuf $$ Hinv Hc Howed Hlc
      with ⟨%h, Hh, Hdone⟩
    imodintro
    iexists h
    iframe Hh
    iintro - Hh
    imod Hdone $$ Hh with ⟨Hc, Howed⟩
    imodintro
    iexists a ++ d₁
    rw [← List.append_assoc]
    iframe Hc Howed
    ipureintro; simpa using Ha
  · iexists []
    rw [List.append_nil]
    iframe Hc
    isplitr
    · ipureintro; rfl
    · iright; iexact Howed
  · isplit
    · iintro ⟨%a, %Ha, Hc, -⟩
      icases HΦ with ⟨HΦ, -⟩
      rw [List.append_nil] at Ha
      rw [Ha]
      iapply HΦ $$ Hc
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
