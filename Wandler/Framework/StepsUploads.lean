/-
The framework's ghost steps for a server that reads bodies while they arrive: what `uploadInvAt`
gives and takes at each operation of the network.

`upload_accept`, `upload_recv`, `upload_turn`, `upload_send`, `upload_continue` and `upload_close` are
the steps of `Wandler/Framework/Steps.lean` for this invariant, and they say the same. Their proofs
are those of that file, about the history without early answers (`Settled`). Two steps are new:
`upload_early` for a piece of an early answer, and `upload_decided` for the answer of a handler that
has not read all of a request that is complete.

The last section applies the steps to the operations of the network, as that file does.
-/
module

public import Wandler.Framework.Steps
public import Wandler.Framework.Uploads

@[expose] public section

noncomputable section

namespace Wandler

open Perennial Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

section steps
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]

/-! ## Between the two contracts -/

omit [HasExt tcpExt] in
theorem UploadContract.after_given (C : UploadContract GF) (uploads : List UploadEvent) :
    (C.after uploads).given = C.toStream.given := by
  funext i m; cases m <;> rfl

omit [HasExt tcpExt] in
theorem UploadContract.after_owed (C : UploadContract GF) (uploads : List UploadEvent) :
    (C.after uploads).owed = C.toStream.owed := by
  funext i response ended m; cases m <;> rfl

omit [HasExt tcpExt] in
theorem UploadContract.after_start (C : UploadContract GF) (uploads : List UploadEvent) :
    C.inv uploads ⊢ (C.after uploads).inv (streamIn uploads) := by
  show C.inv uploads ⊢ iprop(∃ new, ⌜streamIn uploads = streamIn uploads ++ new⌝ ∗
    C.inv (uploads ++ new.map .stream))
  iintro HC
  iexists []
  rw [List.map_nil, List.append_nil, List.append_nil]
  iframe HC
  ipureintro; rfl

omit [HasExt tcpExt] in
theorem UploadContract.after_end (C : UploadContract GF) (uploads : List UploadEvent)
    (new : List StreamEvent) :
    (C.after uploads).inv (streamIn uploads ++ new) ⊢ C.inv (uploads ++ new.map .stream) := by
  show iprop(∃ new', ⌜streamIn uploads ++ new = streamIn uploads ++ new'⌝ ∗
    C.inv (uploads ++ new'.map .stream)) ⊢ _
  iintro ⟨%new', %same, HC⟩
  cases List.append_cancel_left same
  iexact HC

/-! ## The steps -/

variable (limits : Limits) (C : UploadContract GF) (γ : GName)

/-- `ownConn` for a connection on which the server has answered only complete requests. -/
def ownUpload (c : Conn) (rs ss : Bytes) : IProp GF :=
  iprop(ownConn γ c rs ss ∗ ⌜none ∉ responses (turns limits rs) ss⌝)

/-- The owner of `c` opens the invariant. It closes it with the same history, or with one more event
on `c`. -/
theorem upload_open (c : Conn) (rs ss : Bytes) :
    ⊢ uploadInvAt limits γ C -∗ ownConn γ c rs ss ={⊤, ⊤ ∖ ↑httpN}=∗ ∃ h h₀, tcpHist h ∗
      ⌜received c h = rs ∧ sent c h = ss ∧ Settled limits h h₀⌝ ∗ ▷ C.inv (uploadsOf limits h) ∗
      ((tcpHist h -∗ ▷ C.inv (uploadsOf limits h) ={⊤ ∖ ↑httpN, ⊤}=∗ ownConn γ c rs ss) ∧
       (∀ e, ⌜e.conn = c ∧ ∃ h₁, Settled limits (h ++ [e]) h₁⌝ -∗ tcpHist (h ++ [e]) -∗
         ▷ C.inv (uploadsOf limits (h ++ [e])) ={⊤ ∖ ↑httpN, ⊤}=∗
           ownConn γ c (received c (h ++ [e])) (sent c (h ++ [e])))) := by
  unfold uploadInvAt uploadState ownConn
  iintro #Hinv Hc
  imod inv_acc (E := ⊤) (N := httpN) (fun _ _ => CoPset.mem_full) $$ Hinv
    with ⟨⟨%h, %h₀, %M, >Hh, >HM, >%Ht, >%settled, HC⟩, Hclose⟩
  icases Perennial.ghost_map_lookup $$ HM Hc with %HM
  obtain ⟨hrs, hss⟩ := tracks_owned Ht HM
  imodintro
  iexists h, h₀
  iframe Hh HC
  isplitr
  · ipureintro; exact ⟨hrs, hss, settled⟩
  isplit
  · iintro Hh HC
    imod Hclose $$ [Hh HM HC] with -
    · inext
      iexists h, h₀, M
      iframe Hh HM HC
      ipureintro; exact ⟨Ht, settled⟩
    imodintro
    iexact Hc
  · iintro %e %next Hh HC
    obtain ⟨rfl, h₁, settled'⟩ := next
    imod Perennial.ghost_map_update
      ((received e.conn (h ++ [e]), sent e.conn (h ++ [e])) : Bytes × Bytes) $$ HM Hc with ⟨HM, Hc⟩
    imod Hclose $$ [Hh HM HC] with -
    · inext
      iexists h ++ [e], h₁, M.insert e.conn (received e.conn (h ++ [e]), sent e.conn (h ++ [e]))
      iframe Hh HM HC
      ipureintro; exact ⟨Ht.other rfl, settled'⟩
    imodintro
    iexact Hc

/-- Accepting a connection: whoever accepts it owns it. If it fails, nothing happens. -/
theorem upload_accept :
    ⊢ uploadInvAt limits γ C ={⊤,∅}=∗ ∃ h, tcpHist h ∗
      ((tcpHist h ={∅,⊤}=∗ True) ∧
       (∀ c, ⌜Fresh h c⌝ -∗ tcpHist (h ++ [.accept c]) ={∅,⊤}=∗
         ownUpload (GF := GF) limits γ c [] [])) := by
  unfold uploadInvAt uploadState
  iintro #Hinv
  imod inv_acc (E := ⊤) (N := httpN) (fun _ _ => CoPset.mem_full) $$ Hinv
    with ⟨⟨%h, %h₀, %M, >Hh, >HM, >%Ht, >%settled, HC⟩, Hclose⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  iexists h
  iframe Hh
  isplit
  · iintro Hh
    imod Hmask
    imod Hclose $$ [Hh HM HC] with -
    · inext
      iexists h, h₀, M
      iframe Hh HM HC
      ipureintro; exact ⟨Ht, settled⟩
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
    iexists h ++ [.accept c], h₀, M.insert c ([], [])
    iframe Hh HM
    rw [uploadsOf_snoc, show uploadsAt limits h (.accept c) = [] from rfl, List.append_nil]
    iframe HC
    ipureintro
    exact ⟨Ht.other (e := .accept c) (by
        simp [NetEvent.conn, received_append, sent_append, received, sent, Hc.received, Hc.sent]),
      settled.quiet (fun c' => by simp [received_append, received])
        (fun c' => by simp [sent_append, sent]) rfl⟩
  imodintro
  unfold ownUpload ownConn
  iframe Hc
  ipureintro; rw [responses_nil]; simp

/-- Closing a connection changes nothing that the framework tracks. -/
theorem upload_close (c : Conn) :
    ⊢ uploadInvAt limits γ C ={⊤,∅}=∗ ∃ h, tcpHist (GF := GF) h ∗
      (tcpHist (if IsOpen h c then h ++ [.close c] else h) ={∅,⊤}=∗ True) := by
  unfold uploadInvAt uploadState
  iintro #Hinv
  imod inv_acc (E := ⊤) (N := httpN) (fun _ _ => CoPset.mem_full) $$ Hinv
    with ⟨⟨%h, %h₀, %M, >Hh, >HM, >%Ht, >%settled, HC⟩, Hclose⟩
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
      iexists h ++ [.close c], h₀, M
      iframe Hh HM
      rw [uploadsOf_snoc, show uploadsAt limits h (.close c) = [] from rfl, List.append_nil]
      iframe HC
      ipureintro
      exact ⟨Ht', settled.quiet (fun c' => by simp [received_append, received])
        (fun c' => by simp [sent_append, sent]) rfl⟩
    imodintro
    itrivial
  · rw [ite_eq_right ho]
    imod Hclose $$ [Hh HM HC] with -
    · inext
      iexists h, h₀, M
      iframe Hh HM HC
      ipureintro; exact ⟨Ht, settled⟩
    imodintro
    itrivial

/-- Receiving: the bytes `d` bring the requests they complete, each with its `queued`. If the read
fails, nothing happens. -/
theorem upload_recv (c : Conn) (rs ss : Bytes) :
    ⊢ uploadInvAt limits γ C -∗ ownUpload limits γ c rs ss ={⊤,∅}=∗ ∃ h, tcpHist h ∗
      ((tcpHist h ={∅,⊤}=∗ ownUpload limits γ c rs ss) ∧
       (∀ d, £ 1 -∗ tcpHist (h ++ [.recv c d]) ={∅,⊤}=∗ ownUpload limits γ c (rs ++ d) ss ∗
         [∗list] k ↦ m ∈ newRequests limits rs d,
           C.toStream.given ⟨c, (requests limits rs).length + k⟩ m)) := by
  unfold ownUpload
  iintro #Hinv ⟨Hc, %all⟩
  imod upload_open limits C γ c rs ss $$ Hinv Hc with ⟨%h, %h₀, Hh, %facts, HC, Hclose⟩
  obtain ⟨hrs, hss, settled⟩ := facts
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  iexists h
  iframe Hh
  isplit
  · iintro Hh
    imod Hmask
    icases Hclose with ⟨Hclose, -⟩
    imod Hclose $$ Hh HC with Hc
    imodintro
    iframe Hc
    ipureintro; exact all
  · iintro %d Hlc Hh
    imod Hmask
    imod lc_fupd_elim_later $$ Hlc HC with HC
    have all' : none ∉ responsesOn limits c h := by unfold responsesOn; rw [hrs, hss]; exact all
    have hr := settled.arrived c
    obtain ⟨hs, junk⟩ := settled.same c all'
    have settled' := settled.recv all' d
    have bytes : received c (h ++ [.recv c d]) = rs ++ d := by
      simp [received_append, received, hrs]
    have bytes' : sent c (h ++ [.recv c d]) = ss := by simp [sent_append, sent, hss]
    -- the requests that are complete now
    have Horder' := inOrder_httpOf limits (h₀ ++ [.recv c d])
    have Hwf' := settled'.wf
    have heq := httpOf_recv limits h₀ c d
    unfold requestsOn at heq
    rw [hr, hrs] at heq
    have new : streamAt limits h (.recv c d) = ((newRequests limits rs d).mapIdx fun k m =>
        inEvent c ((requests limits rs).length + k) m).map StreamEvent.whole := by
      rw [← (streamAt_congr hr hs (not_sentJunk_of_wf c h₀ settled.wf) junk d).2]
      show (eventsAt limits h₀ (.recv c d)).map StreamEvent.whole = _
      rw [List.append_cancel_left ((httpOf_snoc _ _).symm.trans heq)]
    rw [heq, ← wholeOf_streamOf, ← settled.stream] at Hwf' Horder'
    ihave HC := C.after_start (uploadsOf limits h) $$ HC
    imod inv_requests (C.after (uploadsOf limits h)) c _ _ _ Hwf' Horder' $$ HC with ⟨HC, Hgiven⟩
    rw [C.after_given]
    ihave HC := C.after_end (uploadsOf limits h) _ $$ HC
    rw [← new]
    -- the request that is arriving
    ihave Hnext : iprop(|={⊤ ∖ ↑httpN}=> C.inv (uploadsOf limits (h ++ [.recv c d]))) $$ [HC]
    · rw [uploadsOf_snoc, uploadsAt_recv, ← List.append_assoc]
      generalize hlast : ((arrivingOn limits c (h ++ [.recv c d])).toList.map fun (i, r) =>
        UploadEvent.arriving i r) = last
      cases found : arrivingOn limits c (h ++ [.recv c d]) with
      | none =>
        rw [found] at hlast
        subst hlast
        imodintro
        rw [show List.map _ (none : Option (ReqId × Request)).toList = ([] : List UploadEvent) from
          rfl, List.append_nil]
        iexact HC
      | some next =>
        obtain ⟨i, r⟩ := next
        rw [found] at hlast
        obtain rfl : [UploadEvent.arriving i r] = last := hlast
        have isNext : i = ⟨c, (requestsOn limits c (h₀ ++ [.recv c d])).length⟩ := by
          unfold arrivingOn at found
          obtain ⟨_, _, same⟩ := Option.map_eq_some_iff.1 found
          cases same
          congr 2
          unfold requestsOn
          rw [bytes, show received c (h₀ ++ [.recv c d]) = rs ++ d by
            simp [received_append, received, hr, hrs]]
        have whole : wholeOf (streamIn (uploadsOf limits h ++
            (streamAt limits h (.recv c d)).map .stream)) =
            httpOf limits (h₀ ++ [.recv c d]) := by
          rw [streamIn_more, wholeOf_append, settled.stream, wholeOf_streamOf, httpOf_snoc,
            ← (streamAt_congr hr hs (not_sentJunk_of_wf c h₀ settled.wf) junk d).2]
          congr 1
          exact wholeOf_whole _
        iapply (show ⊢ C.inv (uploadsOf limits h ++ (streamAt limits h (.recv c d)).map .stream)
            ={⊤ ∖ ↑httpN}=∗ C.inv (uploadsOf limits h ++
              (streamAt limits h (.recv c d)).map .stream ++ [.arriving i r]) from
          C.on_arriving _ i r (by rw [whole, isNext]; exact not_arrived _ _) (by
            intro before had
            rw [arrivedIn_append, arrivedIn_stream, Option.none_or] at had
            exact arrivedIn_grows found before had)) $$ HC
    imod Hnext with HC
    icases Hclose with ⟨-, Hclose⟩
    imod Hclose $$ %(.recv c d) %(And.intro rfl ⟨_, settled'⟩) Hh HC with Hc
    imodintro
    rw [bytes, bytes']
    iframe Hc Hgiven
    ipureintro
    rw [responses_recv d all]; exact all

/-- An update of the application's invariant that is not a step of the network, by the owner of
`c`. The later credit comes from any step of the code. -/
theorem upload_look (c : Conn) (rs ss : Bytes) (P Q : IProp GF)
    (look : ∀ h h₀, received c h = rs → sent c h = ss → Settled limits h h₀ →
      ⊢ C.inv (uploadsOf limits h) -∗ P ={⊤ ∖ ↑httpN}=∗ C.inv (uploadsOf limits h) ∗ Q) :
    ⊢ uploadInvAt limits γ C -∗ ownUpload limits γ c rs ss -∗ P -∗ £ 1 ={⊤}=∗
      ownUpload limits γ c rs ss ∗ Q := by
  unfold ownUpload
  iintro #Hinv ⟨Hc, %all⟩ HP Hlc
  imod upload_open limits C γ c rs ss $$ Hinv Hc with ⟨%h, %h₀, Hh, %facts, HC, Hclose⟩
  obtain ⟨hrs, hss, settled⟩ := facts
  imod lc_fupd_elim_later $$ Hlc HC with HC
  imod look h h₀ hrs hss settled $$ HC HP with ⟨HC, HQ⟩
  icases Hclose with ⟨Hclose, -⟩
  imod Hclose $$ Hh HC with Hc
  imodintro
  iframe Hc HQ
  ipureintro; exact all

omit [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] go_gctx in
/-- The request `n` of `c` is complete, and it is its turn: as many responses were sent. -/
theorem upload_isTurn {c : Conn} {rs buf ss : Bytes} {n : Nat} {told : Bool} {r : Request}
    (all : none ∉ responses (turns limits rs) ss)
    (hn : Sent limits rs buf ss n told) (hm : (requests limits rs)[n]? = some (.ok r))
    {h h₀ : List NetEvent} (hrs : received c h = rs) (hss : sent c h = ss)
    (settled : Settled limits h h₀) :
    Wf (wholeOf (streamIn (uploadsOf limits h))) ∧
      InOrder (wholeOf (streamIn (uploadsOf limits h))) ∧
      .req ⟨c, n⟩ r ∈ wholeOf (streamIn (uploadsOf limits h)) ∧
      InTurn (wholeOf (streamIn (uploadsOf limits h))) ⟨c, n⟩ := by
  have hr := settled.arrived c
  have hs := (settled.same c (by unfold responsesOn; rw [hrs, hss]; exact all)).1
  rw [settled.stream, wholeOf_streamOf]
  refine ⟨settled.wf, inOrder_httpOf limits h₀,
    inEvent_mem limits c h₀ n (.ok r) (by unfold requestsOn; rw [hr, hrs]; exact hm), ?_⟩
  show n = answered c (httpOf limits h₀)
  rw [(answered_httpOf c h₀ settled.wf).1]; unfold responsesOn; rw [hr, hs, hrs, hss]
  exact hn.length.symm

/-- The handler has read all of the request `n`, and it is its turn. This is not a step of the
network. -/
theorem upload_turn (c : Conn) (rs buf ss : Bytes) (n : Nat) (told : Bool) (r : Request)
    (hn : Sent limits rs buf ss n told) (hm : (requests limits rs)[n]? = some (.ok r)) :
    ⊢ uploadInvAt limits γ C -∗ ownUpload limits γ c rs ss -∗ C.queued ⟨c, n⟩ r -∗ £ 1 ={⊤}=∗
      ownUpload limits γ c rs ss ∗ C.pre ⟨c, n⟩ r := by
  iintro #Hinv Hown Hq Hlc
  iunfold ownUpload at Hown
  icases Hown with ⟨Hc, %all⟩
  iapply upload_look limits C γ c rs ss (C.queued ⟨c, n⟩ r) (C.pre ⟨c, n⟩ r)
    (fun h h₀ hrs hss settled => by
      obtain ⟨wf, order, arrived, turn⟩ := upload_isTurn limits all hn hm hrs hss settled
      exact C.on_turn _ ⟨c, n⟩ r wf order arrived turn) $$ Hinv [Hc] Hq Hlc
  unfold ownUpload
  iframe Hc
  ipureintro; exact all

/-- The handler has answered the request `n` when it had read `seen` of it. All of it has arrived,
and it is its turn. -/
theorem upload_decided (c : Conn) (rs buf ss : Bytes) (n : Nat) (told : Bool) (r seen : Request)
    (response : Response) (hn : Sent limits rs buf ss n told)
    (hm : (requests limits rs)[n]? = some (.ok r)) (begins : seen.Begins r) :
    ⊢ uploadInvAt limits γ C -∗ ownUpload limits γ c rs ss -∗ C.queued ⟨c, n⟩ r -∗
      C.early ⟨c, n⟩ seen response -∗ £ 1 ={⊤}=∗
      ownUpload limits γ c rs ss ∗ C.progress ⟨c, n⟩ r response true := by
  iintro #Hinv Hown Hq He Hlc
  iunfold ownUpload at Hown
  icases Hown with ⟨Hc, %all⟩
  iapply upload_look limits C γ c rs ss iprop(C.queued ⟨c, n⟩ r ∗ C.early ⟨c, n⟩ seen response)
    (C.progress ⟨c, n⟩ r response true)
    (fun h h₀ hrs hss settled => by
      obtain ⟨wf, order, arrived, turn⟩ := upload_isTurn limits all hn hm hrs hss settled
      iintro HC ⟨Hq, He⟩
      iapply C.on_decided _ ⟨c, n⟩ seen r response wf order arrived turn begins $$ HC Hq He)
    $$ Hinv [Hc] [Hq He] Hlc
  · unfold ownUpload
    iframe Hc
    ipureintro; exact all
  · iframe Hq He

/-- Sending the piece `d` of a response to a complete request, or to bytes that are refused, as in
`http_send`. -/
theorem upload_send (c : Conn) (rs buf ss a d b : Bytes) (n : Nat) (told : Bool)
    (m : Except Refusal Request) (v : Response) (ended : Bool) (last : b = [] → ended = true)
    (hss : Sent limits rs buf ss n told) (hr : Renders (questionOf m) v (a ++ d ++ b)) (hd : d ≠ [])
    (hm : (requests limits rs)[n]? = some m) (hbuf : (requests limits buf)[0]? = some m) :
    ⊢ uploadInvAt limits γ C -∗ ownUpload limits γ c rs (ss ++ a) -∗
      C.toStream.owed ⟨c, n⟩ v ended m -∗ £ 1 ={⊤,∅}=∗
      ∃ h, tcpHist h ∗ (tcpHist (h ++ [.send c d]) ={∅,⊤}=∗
        ownUpload limits γ c rs (ss ++ a ++ d) ∗
          (⌜b = []⌝ ∨ C.toStream.owed ⟨c, n⟩ v ended m)) := by
  unfold ownUpload
  iintro #Hinv ⟨Hc, %all⟩ HP Hlc
  imod upload_open limits C γ c rs (ss ++ a) $$ Hinv Hc with ⟨%h, %h₀, Hh, %facts, HC, Hclose⟩
  obtain ⟨hrsh, hsenth, settled⟩ := facts
  have hrs : received c h₀ = rs := (settled.arrived c).trans hrsh
  have hsent : sent c h₀ = ss ++ a :=
    (settled.same c (by unfold responsesOn; rw [hrsh, hsenth]; exact all)).1.trans hsenth
  have Hwf := settled.wf
  -- as in `http_send`, for the history `h₀`
  have hreq : requestsOn limits c h₀ = requests limits rs := by unfold requestsOn; rw [hrs]
  have hss' : Sent limits (received c h₀) buf ss n told := by rw [hrs]; exact hss
  have hresp : (responsesOn limits c h₀).length = n :=
    responsesOn_length hsent hss' hbuf (b := d ++ b) (by simpa using hr) (by simp [hd])
  have Hwf' := wf_resp (v := v) Hwf (by
    rw [hresp, hreq]; exact (List.getElem?_eq_some_iff.1 hm).1)
  rw [hresp] at Hwf'
  have Horder' : InOrder (httpOf limits h₀ ++ [.resp ⟨c, n⟩ v]) :=
    (inOrder_snoc _ _).2 ⟨inOrder_httpOf limits h₀, by
      rw [← hresp, InPlace, (answered_httpOf c h₀ Hwf).1]⟩
  have hmem := inEvent_mem limits c h₀ n m (by rw [hreq]; exact hm)
  obtain ⟨old, new, hstream, head, shown, going, grows, whole⟩ :=
    streamOf_send hsent hss' hbuf hr hd Hwf
  have HwfNew : Wf (httpOf limits (h₀ ++ [.send c d])) := by
    by_cases hlast : b = []
    · subst hlast
      rw [List.append_nil] at hr
      rw [httpOf_send_last hsent hss' hbuf hr hd Hwf]; exact Hwf'
    · rw [httpOf_send_part hsent hss' hbuf hr hlast]; exact Hwf
  have bytes : received c (h ++ [.send c d]) = rs := by simp [received_append, received, hrsh]
  have bytes' : sent c (h ++ [.send c d]) = ss ++ a ++ d := by simp [sent_append, sent, hsenth]
  have all' : none ∉ responsesOn limits c (h ++ [.send c d]) := by
    rw [responsesOn_congr (h' := h₀ ++ [.send c d])
      (by rw [bytes]; simp [received_append, received, hrs])
      (by rw [bytes']; simp [sent_append, sent, hsent])]
    exact SentJunk.all (not_sentJunk_of_wf c _ HwfNew)
  obtain ⟨settled', added⟩ := settled.send all' HwfNew
  have parts : streamAt limits h₀ (.send c d) = (new.map (partsOf ⟨c, n⟩ old)).getD [] := by
    rw [streamOf_snoc] at hstream; exact List.append_cancel_left hstream
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  iexists h
  iframe Hh
  iintro Hh
  imod Hmask
  imod lc_fupd_elim_later $$ Hlc HC with HC
  -- the parts that the piece adds
  ihave Hparts : iprop(|={⊤ ∖ ↑httpN}=> C.inv (uploadsOf limits (h ++ [.send c d])) ∗
      (⌜b = []⌝ ∨ C.toStream.owed ⟨c, n⟩ v ended m)) $$ [HC HP]
  · rw [uploadsOf_snoc, added, parts]
    cases new with
    | none =>
      have more : b ≠ [] := fun hlast => by cases whole hlast
      imodintro
      rw [show ((none : Option Seen).map (partsOf ⟨c, n⟩ old)).getD [] = [] from rfl,
        List.map_nil, List.append_nil]
      iframe HC
      iright; iexact HP
    | some seen =>
      rw [show ((some seen).map (partsOf ⟨c, n⟩ old)).getD [] = partsOf ⟨c, n⟩ old seen from rfl]
      obtain ⟨sameHead, begins, grows, going'⟩ := grows seen rfl
      have hlast : seen.ended = true → b = [] := fun done =>
        Classical.byContradiction fun more => by rw [going' more] at done; cases done
      rw [← wholeOf_streamOf, ← settled.stream] at Hwf' Horder' hmem
      rw [← settled.stream] at head shown
      ihave HC := C.after_start (uploadsOf limits h) $$ HC
      imod inv_parts (C.after (uploadsOf limits h)) m Hwf' Horder' hmem head shown going sameHead
        begins grows (fun done => ⟨last (hlast done), by cases whole (hlast done); rfl⟩)
        $$ HC [HP] with ⟨HC, HP⟩
      · rw [C.after_owed]; iexact HP
      rw [C.after_owed]
      ihave HC := C.after_end (uploadsOf limits h) _ $$ HC
      imodintro
      iframe HC
      icases HP with (%done | HP)
      · ileft; ipureintro; exact hlast done
      · iright; iexact HP
  imod Hparts with ⟨HC, HP⟩
  icases Hclose with ⟨-, Hclose⟩
  imod Hclose $$ %(.send c d) %(And.intro rfl ⟨_, settled'⟩) Hh HC with Hc
  imodintro
  rw [bytes, bytes']
  iframe Hc HP
  ipureintro
  unfold responsesOn at all'
  rwa [bytes, bytes'] at all'

/-- Sending the piece `d` of `continueResponse`, as in `http_continue`. Nothing happens in the
history. -/
theorem upload_continue (c : Conn) (rs buf ss a d b : Bytes) (n : Nat)
    (hss : Sent limits rs buf ss n false) (expects : expectsContinue limits buf = true)
    (whole : a ++ d ++ b = continueResponse) :
    ⊢ uploadInvAt limits γ C -∗ ownUpload limits γ c rs (ss ++ a) ={⊤,∅}=∗
      ∃ h, tcpHist h ∗ (tcpHist (h ++ [.send c d]) ={∅,⊤}=∗
        ownUpload limits γ c rs (ss ++ a ++ d)) := by
  unfold ownUpload
  iintro #Hinv ⟨Hc, %all⟩
  imod upload_open limits C γ c rs (ss ++ a) $$ Hinv Hc with ⟨%h, %h₀, Hh, %facts, HC, Hclose⟩
  obtain ⟨hrsh, hsenth, settled⟩ := facts
  have hrs : received c h₀ = rs := (settled.arrived c).trans hrsh
  have hsent : sent c h₀ = ss ++ a :=
    (settled.same c (by unfold responsesOn; rw [hrsh, hsenth]; exact all)).1.trans hsenth
  have heq := httpOf_send_continue (d := d) hsent (by rw [hrs]; exact hss) expects whole
  have same := streamOf_send_continue (d := d) hsent (by rw [hrs]; exact hss) expects whole
  have HwfNew : Wf (httpOf limits (h₀ ++ [.send c d])) := by rw [heq]; exact settled.wf
  have bytes : received c (h ++ [.send c d]) = rs := by simp [received_append, received, hrsh]
  have bytes' : sent c (h ++ [.send c d]) = ss ++ a ++ d := by simp [sent_append, sent, hsenth]
  have all' : none ∉ responsesOn limits c (h ++ [.send c d]) := by
    rw [responsesOn_congr (h' := h₀ ++ [.send c d])
      (by rw [bytes]; simp [received_append, received, hrs])
      (by rw [bytes']; simp [sent_append, sent, hsent])]
    exact SentJunk.all (not_sentJunk_of_wf c _ HwfNew)
  obtain ⟨settled', added⟩ := settled.send all' HwfNew
  have nothing : uploadsOf limits (h ++ [.send c d]) = uploadsOf limits h := by
    rw [streamOf_snoc] at same
    rw [uploadsOf_snoc, added, List.append_right_eq_self.1 same, List.map_nil, List.append_nil]
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  iexists h
  iframe Hh
  iintro Hh
  imod Hmask
  icases Hclose with ⟨-, Hclose⟩
  imod Hclose $$ %(.send c d) %(And.intro rfl ⟨_, settled'⟩) Hh [HC] with Hc
  · rw [nothing]; iexact HC
  imodintro
  rw [bytes, bytes']
  iframe Hc
  ipureintro
  unfold responsesOn at all'
  rwa [bytes, bytes'] at all'

/-- The owner of a connection on which an early answer is being sent. Nothing but the rest of it may
be sent. -/
def ownEarly (c : Conn) (rs ss : Bytes) : IProp GF :=
  iprop(ownConn γ c rs ss ∗ ⌜none ∉ responses (earlyTurns limits rs) ss⌝)

omit [GooseSemantics] go_gctx [HasExt tcpExt] in
theorem ownUpload_early (c : Conn) (rs ss : Bytes) :
    ownUpload (GF := GF) limits γ c rs ss ⊢ ownEarly limits γ c rs ss := by
  unfold ownUpload ownEarly
  iintro ⟨Hc, %all⟩
  iframe Hc
  ipureintro
  rw [(early_eq all).1]; exact all

/-- Sending the piece `d` of the early answer `v`, of which `a` was sent and `b` is still to be sent.
`n` complete requests have arrived on `c` and were answered, and `r` is what has arrived of the next
one. The handler has read `seen` of it. What is owed for `v` is taken when the last piece leaves. -/
theorem upload_early (c : Conn) (rs buf ss a d b : Bytes) (n : Nat) (told : Bool)
    (r seen : Request) (v : Response) (hsent : SentForUploads limits rs buf ss n told)
    (after : afterMessages limits rs = buf) (count : (requests limits rs).length = n)
    (found : arriving limits buf = some r) (begins : seen.Begins r)
    (hr : Renders (questionOf (.ok r)) v (a ++ d ++ b)) (hd : d ≠ []) :
    ⊢ uploadInvAt limits γ C -∗ ownEarly limits γ c rs (ss ++ a) -∗
      C.early ⟨c, n⟩ seen v -∗ £ 1 ={⊤,∅}=∗
      ∃ h, tcpHist h ∗ (tcpHist (h ++ [.send c d]) ={∅,⊤}=∗
        ownEarly limits γ c rs (ss ++ a ++ d) ∗ (⌜b = []⌝ ∨ C.early ⟨c, n⟩ seen v)) := by
  unfold ownEarly
  iintro #Hinv ⟨Hc, %all⟩ HP Hlc
  imod upload_open limits C γ c rs (ss ++ a) $$ Hinv Hc with ⟨%h, %h₀, Hh, %facts, HC, Hclose⟩
  obtain ⟨hrs, hs, settled⟩ := facts
  have right := settled.right c (by unfold answersOn; rw [hrs, hs]; exact all)
  obtain ⟨left, event, isLeft, last, known, answered⟩ :=
    uploadsAt_send_early hrs hs hsent count found hr hd right
  have countOn : (requestsOn limits c h).length = n := by unfold requestsOn; rw [hrs]; exact count
  obtain ⟨h₁, settled'⟩ := settled.send_early known (by rw [countOn, answered]; exact Nat.le_refl _)
    (by rw [event]; cases left <;> rfl)
  have notYet : ¬ Arrived (wholeOf (streamIn (uploadsOf limits h))) ⟨c, n⟩ := by
    have := not_arrived (limits := limits) h₀ c
    unfold requestsOn at this
    rw [settled.arrived c, hrs] at this
    rw [settled.stream, wholeOf_streamOf, ← count]
    exact this
  have has : arrivedIn (uploadsOf limits h) ⟨c, n⟩ = some r := by
    rw [← countOn, (arrivedIn_uploadsOf limits h c).1, hrs, after, found]
  have bytes : received c (h ++ [.send c d]) = rs := by simp [received_append, received, hrs]
  have bytes' : sent c (h ++ [.send c d]) = ss ++ a ++ d := by simp [sent_append, sent, hs]
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  iexists h
  iframe Hh
  iintro Hh
  imod Hmask
  imod lc_fupd_elim_later $$ Hlc HC with HC
  ihave Hpart : iprop(|={⊤ ∖ ↑httpN}=> C.inv (uploadsOf limits (h ++ [.send c d])) ∗
      (⌜b = []⌝ ∨ C.early ⟨c, n⟩ seen v)) $$ [HC HP]
  · rw [uploadsOf_snoc, event]
    cases left with
    | none =>
      have more : b ≠ [] := fun hlast => by cases last hlast
      imodintro
      rw [show (none : Option Seen).toList.map (UploadEvent.early ⟨c, n⟩) = [] from rfl,
        List.append_nil]
      iframe HC
      iright; iexact HP
    | some left =>
      obtain ⟨isLeft, going⟩ := isLeft left rfl
      imod C.on_early _ ⟨c, n⟩ seen r v left notYet has begins isLeft $$ HC HP with ⟨HC, HP⟩
      imodintro
      rw [show (some left).toList.map (UploadEvent.early ⟨c, n⟩) = [.early ⟨c, n⟩ left] from rfl]
      iframe HC
      icases HP with (%ended | HP)
      · ileft; ipureintro
        exact Classical.byContradiction fun more => by rw [going more] at ended; cases ended
      · iright; iexact HP
  imod Hpart with ⟨HC, HP⟩
  icases Hclose with ⟨-, Hclose⟩
  imod Hclose $$ %(.send c d) %(And.intro rfl ⟨_, settled'⟩) Hh HC with Hc
  imodintro
  rw [bytes, bytes']
  iframe Hc HP
  ipureintro
  unfold answersOn at known
  rwa [bytes, bytes'] at known

end steps

end Wandler
