/-
The ghost steps of a connection of HTTP/1.1 whose handlers read the body of a request while it
arrives, for any invariant that has them.

`UploadSteps` says what the owner of a connection does at each operation of the network. The invariant
of `ServeUploads` has these steps (`UploadSteps.ofUpload`, from `Wandler/Framework/StepsUploads.lean`).
So has that of `ServeAllUploads`, on whose other connections the clients may speak HTTP/2
(`UploadSteps.ofAll`).
-/
module

public import Wandler.Framework.StepsUploads
public import Wandler.Framework.StepsUploadsAll
public import Wandler.Http.VersionsUploadsHttp1

@[expose] public section

noncomputable section

namespace Wandler

open Perennial Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

section steps
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]

/-- `own c rs ss` says that the bytes received on `c` are `rs` and those sent are `ss`, that the server
has answered only complete requests, and that only the owner can change this. `ownEarly` says the same
while an early answer is being sent. -/
structure UploadSteps (limits : Limits) (C : UploadContract GF) where
  inv : IProp GF
  own : Conn → Bytes → Bytes → IProp GF
  ownEarly : Conn → Bytes → Bytes → IProp GF
  persistent : Persistent inv
  own_early : ∀ c rs ss, own c rs ss ⊢ ownEarly c rs ss
  /-- `upload_recv` -/
  recv : ∀ c rs ss, ⊢ inv -∗ own c rs ss ={⊤,∅}=∗ ∃ h, tcpHist h ∗
    ((tcpHist h ={∅,⊤}=∗ own c rs ss) ∧
     (∀ d, £ 1 -∗ tcpHist (h ++ [.recv c d]) ={∅,⊤}=∗ own c (rs ++ d) ss ∗
       [∗list] k ↦ m ∈ newRequests limits rs d,
         C.toStream.given ⟨c, (requests limits rs).length + k⟩ m))
  /-- `upload_send` -/
  send : ∀ (c : Conn) (rs buf ss a d b : Bytes) (n : Nat) (told : Bool)
      (m : Except Refusal Request) (v : Response) (ended : Bool), (b = [] → ended = true) →
    Sent limits rs buf ss n told → Renders (questionOf m) v (a ++ d ++ b) → d ≠ [] →
    (requests limits rs)[n]? = some m → (requests limits buf)[0]? = some m →
    ⊢ inv -∗ own c rs (ss ++ a) -∗ C.toStream.owed ⟨c, n⟩ v ended m -∗ £ 1 ={⊤,∅}=∗
      ∃ h, tcpHist h ∗ (tcpHist (h ++ [.send c d]) ={∅,⊤}=∗
        own c rs (ss ++ a ++ d) ∗ (⌜b = []⌝ ∨ C.toStream.owed ⟨c, n⟩ v ended m))
  /-- `upload_continue` -/
  sendContinue : ∀ (c : Conn) (rs buf ss a d b : Bytes) (n : Nat),
    Sent limits rs buf ss n false → expectsContinue limits buf = true →
    a ++ d ++ b = continueResponse →
    ⊢ inv -∗ own c rs (ss ++ a) -∗ £ 1 ={⊤,∅}=∗
      ∃ h, tcpHist h ∗ (tcpHist (h ++ [.send c d]) ={∅,⊤}=∗ own c rs (ss ++ a ++ d))
  /-- `upload_early` -/
  sendEarly : ∀ (c : Conn) (rs buf ss a d b : Bytes) (n : Nat) (told : Bool) (r seen : Request)
      (v : Response), SentForUploads limits rs buf ss n told → afterMessages limits rs = buf →
    (requests limits rs).length = n → arriving limits buf = some r → seen.Begins r →
    Renders (questionOf (.ok r)) v (a ++ d ++ b) → d ≠ [] →
    ⊢ inv -∗ ownEarly c rs (ss ++ a) -∗ C.early ⟨c, n⟩ seen v -∗ £ 1 ={⊤,∅}=∗
      ∃ h, tcpHist h ∗ (tcpHist (h ++ [.send c d]) ={∅,⊤}=∗
        ownEarly c rs (ss ++ a ++ d) ∗ (⌜b = []⌝ ∨ C.early ⟨c, n⟩ seen v))
  /-- `upload_close` -/
  close : ∀ c, ⊢ inv ={⊤,∅}=∗ ∃ h, tcpHist (GF := GF) h ∗
    (tcpHist (if IsOpen h c then h ++ [.close c] else h) ={∅,⊤}=∗ True)
  /-- `upload_turn` -/
  turn : ∀ (c : Conn) (rs buf ss : Bytes) (n : Nat) (told : Bool) (r : Request),
    Sent limits rs buf ss n told → (requests limits rs)[n]? = some (.ok r) →
    ⊢ inv -∗ own c rs ss -∗ C.queued ⟨c, n⟩ r -∗ £ 1 ={⊤}=∗ own c rs ss ∗ C.pre ⟨c, n⟩ r
  /-- `upload_decided` -/
  decided : ∀ (c : Conn) (rs buf ss : Bytes) (n : Nat) (told : Bool) (r seen : Request)
      (response : Response),
    Sent limits rs buf ss n told → (requests limits rs)[n]? = some (.ok r) → seen.Begins r →
    ⊢ inv -∗ own c rs ss -∗ C.queued ⟨c, n⟩ r -∗ C.early ⟨c, n⟩ seen response -∗ £ 1 ={⊤}=∗
      own c rs ss ∗ C.progress ⟨c, n⟩ r response true

attribute [instance] UploadSteps.persistent

/-- For `ServeUploads`. -/
def UploadSteps.ofUpload (limits : Limits) (C : UploadContract GF) (γ : GName) :
    UploadSteps limits C where
  inv := uploadInvAt limits γ C
  own := ownUpload limits γ
  ownEarly := Wandler.ownEarly limits γ
  persistent := inferInstance
  own_early := ownUpload_early limits γ
  recv := upload_recv limits C γ
  send := upload_send limits C γ
  sendContinue c rs buf ss a d b n hss expects whole := by
    iintro Hinv Hc -
    iapply upload_continue limits C γ c rs buf ss a d b n hss expects whole $$ Hinv Hc
  sendEarly := upload_early limits C γ
  close := upload_close limits C γ
  turn := upload_turn limits C γ
  decided := upload_decided limits C γ

/-! ## A connection of HTTP/1.1 of a server of both versions -/

variable (limits : Limits) (hpack : H2.Compression) (C : UploadAllContract GF) (γ : UploadNames)

/-- The owner of a connection on which the client speaks HTTP/1.1. `own` are the network events on it,
and `own₀` are those without the pieces of early answers. -/
def ownHttp1With (answers : Bytes → Bytes → Prop) (c : Conn) (rs ss : Bytes) : IProp GF :=
  iprop(∃ own own₀, ownOctets γ.conns c own ∗ ⌜received c own = rs ∧ sent c own = ss ∧
    versionOf rs = .http1 ∧ Settled limits own own₀ ∧ answers rs ss⌝)

/-- The server has answered only complete requests. -/
def ownUpload1 : Conn → Bytes → Bytes → IProp GF :=
  ownHttp1With limits γ fun rs ss => none ∉ responses (turns limits rs) ss

def ownEarly1 : Conn → Bytes → Bytes → IProp GF :=
  ownHttp1With limits γ fun rs ss => none ∉ responses (earlyTurns limits rs) ss

omit [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] go_gctx hG in
/-- What the whole history says of a connection of HTTP/1.1 is what it would say if the server had no
other. -/
theorem http1_events (unique : hpack.Unique) {h own own₀ : List NetEvent} {c : Conn}
    (isOwn : octetsOn c h = own) (wf : Wf (wholeOf (streamIn (uploadsAllOf limits hpack h))))
    (version : versionOf (received c own) = .http1) (settled : Settled limits own own₀) :
    (∀ e : Event, e.conn = c →
      (e ∈ wholeOf (streamIn (uploadsAllOf limits hpack h)) ↔ e ∈ httpOf limits own₀)) ∧
    (∀ k, SameParts (streamOf limits own₀) (streamIn (uploadsAllOf limits hpack h)) ⟨c, k⟩) ∧
    (∀ k, arrivedIn (uploadsAllOf limits hpack h) ⟨c, k⟩ = arrivedIn (uploadsOf limits own) ⟨c, k⟩) ∧
    ∀ d, uploadsAllOf limits hpack (h ++ [.send c d]) =
      uploadsAllOf limits hpack h ++ uploadsAt limits own (.send c d) := by
  subst isOwn
  have events := uploadsAllOf_filter_http1 unique h wf c version
  refine ⟨fun e isConn => ?_, fun k => ?_, fun k => ?_, fun d => ?_⟩
  · rw [← mem_wholeOf_filter isConn, events, settled.stream, wholeOf_streamOf]
  · have := parts_filter (uploadsAllOf limits hpack h) c k
    rwa [events, settled.stream] at this
  · rw [← arrivedIn_filter, events]
  · rw [uploadsAllOf_snoc, show (NetEvent.send c d).conn = c from rfl,
      versionUploadsAt_http1 (by exact version)]

omit [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] go_gctx hG in
theorem http1_mayRespond (unique : hpack.Unique) {h own own₀ : List NetEvent} {c : Conn}
    (isOwn : octetsOn c h = own) (wf : Wf (wholeOf (streamIn (uploadsAllOf limits hpack h))))
    (version : versionOf (received c own) = .http1) (settled : Settled limits own own₀)
    {n : Nat} {v : Response} (may : Wf (httpOf limits own₀ ++ [.resp ⟨c, n⟩ v])) :
    Wf (wholeOf (streamIn (uploadsAllOf limits hpack h)) ++ [.resp ⟨c, n⟩ v]) := by
  obtain ⟨events, -⟩ := http1_events limits hpack unique isOwn wf version settled
  obtain ⟨-, arrived, notYet⟩ := (wf_snoc _ _).1 may
  refine (wf_snoc _ _).2 ⟨wf, ?_, fun ⟨v, mem⟩ => notYet ⟨v, (events _ rfl).1 mem⟩⟩
  rcases arrived with ⟨r, mem⟩ | ⟨why, mem⟩
  · exact .inl ⟨r, (events _ rfl).2 mem⟩
  · exact .inr ⟨why, (events _ rfl).2 mem⟩

omit [HasExt tcpExt] in
/-- What a client adds on a connection of HTTP/1.1 gives `queued` for each new request. -/
theorem uploads_given (c : Conn) (own : List NetEvent) (d : Bytes) :
    ([∗list] _k ↦ e ∈ uploadsAt limits own (.recv c d), C.brings γ e) ⊢
      [∗list] k ↦ m ∈ newRequests limits (received c own) d,
        C.toUpload.toStream.given ⟨c, (requests limits (received c own)).length + k⟩ m := by
  have same : ∀ (new : List (Except Refusal Request)) (n : Nat),
      ([∗list] _k ↦ e ∈ (new.mapIdx fun k m => inEvent c (n + k) m).map fun e =>
        UploadEvent.stream (.whole e), C.brings γ e) ⊢
      [∗list] k ↦ m ∈ new, C.toUpload.toStream.given ⟨c, n + k⟩ m := by
    intro new
    induction new with
    | nil =>
      intro n
      iintro -
      iapply BigSepL.bigSepL_nil.2
      itrivial
    | cons m new ih =>
      intro n
      rw [List.mapIdx_cons, List.map_cons, Nat.add_zero]
      have next := ih (n + 1)
      simp only [Nat.add_right_comm n 1, Nat.add_assoc] at next
      iintro H
      icases BigSepL.bigSepL_cons.1 $$ H with ⟨Hm, H⟩
      iunfold UploadAllContract.brings at Hm
      icases Hm with ⟨Hm, -⟩
      iapply BigSepL.bigSepL_cons.2
      isplitl [Hm]
      · rw [Nat.add_zero]
        cases m with
        | ok r =>
          iapply (show C.arrival (.stream (.whole (inEvent c n (.ok r)))) ⊢
            C.toUpload.toStream.given ⟨c, n⟩ (.ok r) from .rfl) $$ Hm
        | error why => unfold StreamContract.given; itrivial
      · iapply next
        iexact H
  have new : (streamAt limits own (.recv c d)).map UploadEvent.stream =
      ((newRequests limits (received c own) d).mapIdx fun k m =>
        inEvent c ((requestsOn limits c own).length + k) m).map fun e => .stream (.whole e) := by
    rw [← eventsAt_of_httpOf (httpOf_recv limits own c d)]
    show ((eventsAt limits own (.recv c d)).map StreamEvent.whole).map UploadEvent.stream = _
    rw [List.map_map]; rfl
  rw [uploadsAt_recv, new]
  iintro H
  icases BigSepL.bigSepL_append.1 $$ H with ⟨H, -⟩
  rw [show requestsOn limits c own = requests limits (received c own) from rfl]
  have all := same (newRequests limits (received c own) d) (requests limits (received c own)).length
  iapply all
  iexact H

/-! ## Its steps -/

variable (unique : hpack.Unique)
include unique

theorem http1_recv (c : Conn) (rs ss : Bytes) :
    ⊢ uploadInvAllAt limits hpack γ C -∗ ownUpload1 limits γ c rs ss ={⊤,∅}=∗ ∃ h, tcpHist h ∗
      ((tcpHist h ={∅,⊤}=∗ ownUpload1 limits γ c rs ss) ∧
       (∀ d, £ 1 -∗ tcpHist (h ++ [.recv c d]) ={∅,⊤}=∗ ownUpload1 limits γ c (rs ++ d) ss ∗
         [∗list] k ↦ m ∈ newRequests limits rs d,
           C.toUpload.toStream.given ⟨c, (requests limits rs).length + k⟩ m)) := by
  unfold ownUpload1 ownHttp1With
  iintro #Hinv ⟨%own, %own₀, Hc, %known⟩
  obtain ⟨rfl, rfl, version, settled, all⟩ := known
  have hversion : versionOf (received (NetEvent.recv c []).conn own) = .http1 := version
  imod uploadAll_recv limits hpack C γ c own (fun h d isOwn wf => by
      rw [versionUploadsAt_http1 (e := .recv c d) version]
      refine mayArriveAll_filter (c := c) _ _ (uploadsAt_conn own (.recv c d)) ?_
      rw [uploadsAllOf_filter_http1 unique h wf c (by rw [isOwn]; exact version), isOwn]
      exact mayArriveAll_http1 settled all d) $$ Hinv Hc with ⟨%h, Hh, Hdone⟩
  imodintro
  iexists h
  iframe Hh
  isplit
  · iintro Hh
    icases Hdone with ⟨Hdone, -⟩
    imod Hdone $$ Hh with Hc
    imodintro
    iexists own, own₀
    iframe Hc
    ipureintro; exact ⟨rfl, rfl, version, settled, all⟩
  · iintro %d Hlc Hh
    icases Hdone with ⟨-, Hdone⟩
    imod Hdone $$ %d Hlc Hh with ⟨Hc, Hgiven⟩
    rw [versionUploadsAt_http1 (e := .recv c d) version]
    imodintro
    isplitl [Hc]
    · iexists own ++ [.recv c d], own₀ ++ [.recv c d]
      iframe Hc
      ipureintro
      exact ⟨by simp [received_append, received], by simp [sent_append, sent],
        versionOf_http1 d version, settled.recv all d, by
          show none ∉ _; rw [responses_recv d all]; exact all⟩
    · iapply uploads_given limits C γ c own d $$ Hgiven

theorem http1_sendComplete (c : Conn) (rs buf ss a d b : Bytes) (n : Nat) (told : Bool)
    (m : Except Refusal Request) (v : Response) (ended : Bool) (last : b = [] → ended = true)
    (hss : Sent limits rs buf ss n told) (hr : Renders (questionOf m) v (a ++ d ++ b)) (hd : d ≠ [])
    (hm : (requests limits rs)[n]? = some m) (hbuf : (requests limits buf)[0]? = some m) :
    ⊢ uploadInvAllAt limits hpack γ C -∗ ownUpload1 limits γ c rs (ss ++ a) -∗
      C.toUpload.toStream.owed ⟨c, n⟩ v ended m -∗ £ 1 ={⊤,∅}=∗
      ∃ h, tcpHist h ∗ (tcpHist (h ++ [.send c d]) ={∅,⊤}=∗
        ownUpload1 limits γ c rs (ss ++ a ++ d) ∗
          (⌜b = []⌝ ∨ C.toUpload.toStream.owed ⟨c, n⟩ v ended m)) := by
  unfold ownUpload1 ownHttp1With
  iintro #Hinv ⟨%own, %own₀, Hc, %known⟩ HP Hlc
  obtain ⟨hrsh, hsenth, version, settled, all⟩ := known
  have hrs : received c own₀ = rs := (settled.arrived c).trans hrsh
  have hsent : sent c own₀ = ss ++ a :=
    (settled.same c (by unfold responsesOn; rw [hrsh, hsenth]; exact all)).1.trans hsenth
  have Hwf := settled.wf
  -- as in `http_send`, for the history `own₀`
  have hreq : requestsOn limits c own₀ = requests limits rs := by unfold requestsOn; rw [hrs]
  have hss' : Sent limits (received c own₀) buf ss n told := by rw [hrs]; exact hss
  have hresp : (responsesOn limits c own₀).length = n :=
    responsesOn_length hsent hss' hbuf (b := d ++ b) (by simpa using hr) (by simp [hd])
  have Hwf' := wf_resp (v := v) Hwf (by
    rw [hresp, hreq]; exact (List.getElem?_eq_some_iff.1 hm).1)
  rw [hresp] at Hwf'
  have hmem := inEvent_mem limits c own₀ n m (by rw [hreq]; exact hm)
  obtain ⟨old, new, hstream, head, shown, going, grows, whole⟩ :=
    streamOf_send hsent hss' hbuf hr hd Hwf
  have HwfNew : Wf (httpOf limits (own₀ ++ [.send c d])) := by
    by_cases hlast : b = []
    · subst hlast
      rw [List.append_nil] at hr
      rw [httpOf_send_last hsent hss' hbuf hr hd Hwf]; exact Hwf'
    · rw [httpOf_send_part hsent hss' hbuf hr hlast]; exact Hwf
  have bytes : received c (own ++ [.send c d]) = rs := by simp [received_append, received, hrsh]
  have bytes' : sent c (own ++ [.send c d]) = ss ++ a ++ d := by
    simp [sent_append, sent, hsenth]
  have all' : none ∉ responsesOn limits c (own ++ [.send c d]) := by
    rw [responsesOn_congr (h' := own₀ ++ [.send c d])
      (by rw [bytes]; simp [received_append, received, hrs])
      (by rw [bytes']; simp [sent_append, sent, hsent])]
    exact SentJunk.all (not_sentJunk_of_wf c _ HwfNew)
  obtain ⟨settled', added⟩ := settled.send all' HwfNew
  have parts : streamAt limits own₀ (.send c d) = (new.map (partsOf ⟨c, n⟩ old)).getD [] := by
    rw [streamOf_snoc] at hstream; exact List.append_cancel_left hstream
  have leave : MayLeave (streamOf limits own₀) ⟨c, n⟩ v
        ((new.map (partsOf ⟨c, n⟩ old)).getD []) ∧
      (.whole (.resp ⟨c, n⟩ v) ∈ (new.map (partsOf ⟨c, n⟩ old)).getD [] → b = []) := by
    cases new with
    | none => exact ⟨trivial, fun mem => by cases mem⟩
    | some seen =>
      obtain ⟨sameHead, begins, grows, going'⟩ := grows seen rfl
      have hlast : seen.ended = true → b = [] := fun done =>
        Classical.byContradiction fun more => by rw [going' more] at done; cases done
      obtain ⟨leave, isWhole⟩ := mayLeave_partsOf head shown going sameHead begins grows
        fun done => by cases whole (hlast done); rfl
      exact ⟨leave, fun mem => hlast (isWhole.1 mem)⟩
  imod uploadAll_send limits hpack C γ c own d (C.toUpload.toStream.owed ⟨c, n⟩ v ended m)
      iprop(⌜b = []⌝ ∨ C.toUpload.toStream.owed ⟨c, n⟩ v ended m) (fun h isOwn wf => by
        have hversion : versionOf (received c own) = .http1 := by rw [hrsh]; exact version
        obtain ⟨events, same, -, adds⟩ := http1_events limits hpack unique isOwn wf hversion settled
        have may := http1_mayRespond limits hpack unique isOwn wf hversion settled Hwf'
        have leaves := leave.1.congr (same n)
        rw [adds, added, parts]
        refine ⟨by rw [streamIn_append, streamIn_stream]; exact leaves.wf may, ?_⟩
        iintro HC HP
        imod uploads_leave C m may ((events _ (by cases m <;> rfl)).2 hmem) leaves
          (fun mem => last (leave.2 mem)) $$ HC HP with ⟨HC, HP⟩
        imodintro
        iframe HC
        icases HP with (%done | HP)
        · ileft; ipureintro; exact leave.2 done
        · iright; iexact HP) $$ Hinv Hc HP Hlc with ⟨%h, Hh, Hdone⟩
  imodintro
  iexists h
  iframe Hh
  iintro Hh
  imod Hdone $$ Hh with ⟨Hc, HP⟩
  imodintro
  iframe HP
  iexists own ++ [.send c d], own₀ ++ [.send c d]
  iframe Hc
  ipureintro
  refine ⟨bytes, bytes', version, settled', ?_⟩
  unfold responsesOn at all'
  rwa [bytes, bytes'] at all'

theorem http1_sendContinue (c : Conn) (rs buf ss a d b : Bytes) (n : Nat)
    (hss : Sent limits rs buf ss n false) (expects : expectsContinue limits buf = true)
    (whole : a ++ d ++ b = continueResponse) :
    ⊢ uploadInvAllAt limits hpack γ C -∗ ownUpload1 limits γ c rs (ss ++ a) -∗ £ 1 ={⊤,∅}=∗
      ∃ h, tcpHist h ∗ (tcpHist (h ++ [.send c d]) ={∅,⊤}=∗
        ownUpload1 limits γ c rs (ss ++ a ++ d)) := by
  unfold ownUpload1 ownHttp1With
  iintro #Hinv ⟨%own, %own₀, Hc, %known⟩ Hlc
  obtain ⟨hrsh, hsenth, version, settled, all⟩ := known
  have hrs : received c own₀ = rs := (settled.arrived c).trans hrsh
  have hsent : sent c own₀ = ss ++ a :=
    (settled.same c (by unfold responsesOn; rw [hrsh, hsenth]; exact all)).1.trans hsenth
  have heq := httpOf_send_continue (d := d) hsent (by rw [hrs]; exact hss) expects whole
  have same := streamOf_send_continue (d := d) hsent (by rw [hrs]; exact hss) expects whole
  have HwfNew : Wf (httpOf limits (own₀ ++ [.send c d])) := by rw [heq]; exact settled.wf
  have bytes : received c (own ++ [.send c d]) = rs := by simp [received_append, received, hrsh]
  have bytes' : sent c (own ++ [.send c d]) = ss ++ a ++ d := by
    simp [sent_append, sent, hsenth]
  have all' : none ∉ responsesOn limits c (own ++ [.send c d]) := by
    rw [responsesOn_congr (h' := own₀ ++ [.send c d])
      (by rw [bytes]; simp [received_append, received, hrs])
      (by rw [bytes']; simp [sent_append, sent, hsent])]
    exact SentJunk.all (not_sentJunk_of_wf c _ HwfNew)
  obtain ⟨settled', added⟩ := settled.send all' HwfNew
  rw [streamOf_snoc] at same
  rw [List.append_right_eq_self.1 same, List.map_nil] at added
  imod uploadAll_send limits hpack C γ c own d iprop(True) iprop(True) (fun h isOwn wf => by
      have hversion : versionOf (received c own) = .http1 := by rw [hrsh]; exact version
      obtain ⟨-, -, -, adds⟩ := http1_events limits hpack unique isOwn wf hversion settled
      rw [adds, added, List.append_nil]
      refine ⟨wf, ?_⟩
      iintro HC -
      imodintro
      iframe HC) $$ Hinv Hc [] Hlc with ⟨%h, Hh, Hdone⟩
  · itrivial
  imodintro
  iexists h
  iframe Hh
  iintro Hh
  imod Hdone $$ Hh with ⟨Hc, -⟩
  imodintro
  iexists own ++ [.send c d], own₀ ++ [.send c d]
  iframe Hc
  ipureintro
  refine ⟨bytes, bytes', version, settled', ?_⟩
  unfold responsesOn at all'
  rwa [bytes, bytes'] at all'

theorem http1_sendEarly (c : Conn) (rs buf ss a d b : Bytes) (n : Nat) (told : Bool)
    (r seen : Request) (v : Response) (hsent : SentForUploads limits rs buf ss n told)
    (after : afterMessages limits rs = buf) (count : (requests limits rs).length = n)
    (found : arriving limits buf = some r) (begins : seen.Begins r)
    (hr : Renders (questionOf (.ok r)) v (a ++ d ++ b)) (hd : d ≠ []) :
    ⊢ uploadInvAllAt limits hpack γ C -∗ ownEarly1 limits γ c rs (ss ++ a) -∗
      C.early ⟨c, n⟩ seen v -∗ £ 1 ={⊤,∅}=∗
      ∃ h, tcpHist h ∗ (tcpHist (h ++ [.send c d]) ={∅,⊤}=∗
        ownEarly1 limits γ c rs (ss ++ a ++ d) ∗ (⌜b = []⌝ ∨ C.early ⟨c, n⟩ seen v)) := by
  unfold ownEarly1 ownHttp1With
  iintro #Hinv ⟨%own, %own₀, Hc, %known⟩ HP Hlc
  obtain ⟨hrs, hs, version, settled, all⟩ := known
  have right := settled.right c (by unfold answersOn; rw [hrs, hs]; exact all)
  obtain ⟨left, event, isLeft, last, known, answered⟩ :=
    uploadsAt_send_early hrs hs hsent count found hr hd right
  have countOn : (requestsOn limits c own).length = n := by unfold requestsOn; rw [hrs]; exact count
  obtain ⟨own₁, settled'⟩ := settled.send_early known
    (by rw [countOn, answered]; exact Nat.le_refl _) (by rw [event]; cases left <;> rfl)
  have notYet : ¬ Arrived (httpOf limits own₀) ⟨c, n⟩ := by
    have := not_arrived (limits := limits) own₀ c
    unfold requestsOn at this
    rw [settled.arrived c, hrs] at this
    rw [← count]
    exact this
  have has : arrivedIn (uploadsOf limits own) ⟨c, n⟩ = some r := by
    rw [← countOn, (arrivedIn_uploadsOf limits own c).1, hrs, after, found]
  have bytes : received c (own ++ [.send c d]) = rs := by simp [received_append, received, hrs]
  have bytes' : sent c (own ++ [.send c d]) = ss ++ a ++ d := by simp [sent_append, sent, hs]
  imod uploadAll_send limits hpack C γ c own d (C.early ⟨c, n⟩ seen v)
      iprop(⌜b = []⌝ ∨ C.early ⟨c, n⟩ seen v) (fun h isOwn wf => by
        have hversion : versionOf (received c own) = .http1 := by rw [hrs]; exact version
        obtain ⟨events, -, had, adds⟩ := http1_events limits hpack unique isOwn wf hversion settled
        rw [adds, event]
        refine ⟨by rw [streamIn_append]; cases left <;> simpa [streamIn] using wf, ?_⟩
        iintro HC HP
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
          imod C.on_early _ ⟨c, n⟩ seen r v left (by
              rintro (⟨r, mem⟩ | ⟨why, mem⟩)
              · exact notYet (.inl ⟨r, (events _ rfl).1 mem⟩)
              · exact notYet (.inr ⟨why, (events _ rfl).1 mem⟩))
            ((had n).trans has) begins isLeft $$ HC HP with ⟨HC, HP⟩
          imodintro
          rw [show (some left).toList.map (UploadEvent.early ⟨c, n⟩) = [.early ⟨c, n⟩ left] from rfl]
          iframe HC
          icases HP with (%ended | HP)
          · ileft; ipureintro
            exact Classical.byContradiction fun more => by rw [going more] at ended; cases ended
          · iright; iexact HP) $$ Hinv Hc HP Hlc with ⟨%h, Hh, Hdone⟩
  imodintro
  iexists h
  iframe Hh
  iintro Hh
  imod Hdone $$ Hh with ⟨Hc, HP⟩
  imodintro
  iframe HP
  iexists own ++ [.send c d], own₁
  iframe Hc
  ipureintro
  refine ⟨bytes, bytes', version, settled', ?_⟩
  unfold answersOn at known
  rwa [bytes, bytes'] at known

/-- An update of the application's invariant about the request `n` of `c`, which is complete. -/
theorem http1_look (c : Conn) (rs ss : Bytes) (n : Nat) (r : Request)
    (hm : (requests limits rs)[n]? = some (.ok r)) (P Q : IProp GF)
    (look : ∀ uploads : List UploadEvent, Wf (wholeOf (streamIn uploads)) →
      .req ⟨c, n⟩ r ∈ wholeOf (streamIn uploads) →
      ⊢ C.inv uploads -∗ P ={⊤ ∖ ↑httpN}=∗ C.inv uploads ∗ Q) :
    ⊢ uploadInvAllAt limits hpack γ C -∗ ownUpload1 limits γ c rs ss -∗ P -∗ £ 1 ={⊤}=∗
      ownUpload1 limits γ c rs ss ∗ Q := by
  unfold ownUpload1 ownHttp1With
  iintro #Hinv ⟨%own, %own₀, Hc, %known⟩ HP Hlc
  obtain ⟨rfl, rfl, version, settled, all⟩ := known
  imod uploadAll_look limits hpack C γ c own P Q (fun h isOwn wf => by
      obtain ⟨events, -⟩ := http1_events limits hpack unique isOwn wf version settled
      refine look _ wf ((events _ rfl).2 (inEvent_mem limits c own₀ n (.ok r) ?_))
      unfold requestsOn
      rw [settled.arrived c]
      exact hm) $$ Hinv Hc HP Hlc with ⟨Hc, HQ⟩
  imodintro
  iframe HQ
  iexists own, own₀
  iframe Hc
  ipureintro; exact ⟨rfl, rfl, version, settled, all⟩

theorem http1_decided (c : Conn) (rs buf ss : Bytes) (n : Nat) (told : Bool) (r seen : Request)
    (response : Response) (_ : Sent limits rs buf ss n told)
    (hm : (requests limits rs)[n]? = some (.ok r)) (begins : seen.Begins r) :
    ⊢ uploadInvAllAt limits hpack γ C -∗ ownUpload1 limits γ c rs ss -∗ C.queued ⟨c, n⟩ r -∗
      C.early ⟨c, n⟩ seen response -∗ £ 1 ={⊤}=∗
        ownUpload1 limits γ c rs ss ∗ C.progress ⟨c, n⟩ r response true := by
  iintro #Hinv Hown Hq He Hlc
  iapply http1_look limits hpack C γ unique c rs ss n r hm
    iprop(C.queued ⟨c, n⟩ r ∗ C.early ⟨c, n⟩ seen response) (C.progress ⟨c, n⟩ r response true)
    (fun uploads wf mem => by
      iintro HC ⟨Hq, He⟩
      iapply C.on_decided uploads ⟨c, n⟩ seen r response wf mem begins $$ HC Hq He)
    $$ Hinv Hown [Hq He] Hlc
  iframe Hq He

/-- For the connections of `ServeAllUploads` on which the clients speak HTTP/1.1. -/
def UploadSteps.ofAll : UploadSteps limits C.toUpload where
  inv := uploadInvAllAt limits hpack γ C
  own := ownUpload1 limits γ
  ownEarly := ownEarly1 limits γ
  persistent := inferInstance
  own_early c rs ss := by
    unfold ownUpload1 ownEarly1 ownHttp1With
    iintro ⟨%own, %own₀, Hc, %known⟩
    iexists own, own₀
    iframe Hc
    ipureintro
    obtain ⟨hrs, hss, version, settled, all⟩ := known
    exact ⟨hrs, hss, version, settled, by
      show none ∉ _; rw [(early_eq all).1]; exact all⟩
  recv := http1_recv limits hpack C γ unique
  send := http1_sendComplete limits hpack C γ unique
  sendContinue := http1_sendContinue limits hpack C γ unique
  sendEarly := http1_sendEarly limits hpack C γ unique
  close := uploadAll_close limits hpack C γ
  turn c rs buf ss n told r _ hm :=
    http1_look limits hpack C γ unique c rs ss n r hm (C.queued ⟨c, n⟩ r) (C.pre ⟨c, n⟩ r)
      fun uploads wf mem => C.on_turn uploads ⟨c, n⟩ r wf mem
  decided := http1_decided limits hpack C γ unique

end steps

end Wandler
