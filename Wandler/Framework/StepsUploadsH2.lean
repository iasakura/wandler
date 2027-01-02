/-
The framework's ghost steps for a connection of HTTP/2 whose handlers read the body of a request while
it arrives: what `uploadInvAll` gives and takes when the server reads and writes.

* `ownUploads2`: the owner of a connection of HTTP/2 knows the events of the connection, and what they
  say of it.
* `wp_uploads2Read`: octets arrive. The requests that they complete bring `queued`.
* `leavesUploads`, `wp_uploads2Write`: a write, which the network may take in several parts. Its events
  are parts of the response to a complete request, or of an early answer.
-/
module

public import Wandler.Framework.StepsUploadsAll
public import Wandler.Http.H2.UploadsWrite

@[expose] public section

noncomputable section

namespace Wandler

open Perennial Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

section steps
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable (limits : Limits) (hpack : H2.Compression) (C : UploadAllContract GF) (γ : UploadNames)

/-! ## The state of a connection -/

/-- What the network events `own` of the connection `c` say of it, and the events that they add to the
history. -/
def runOf (c : Conn) (own : List NetEvent) : H2.Uploading hpack.Table × List UploadEvent :=
  (H2.Uploading.initial hpack).run limits hpack c own

/-- The events of the network `own` are all events of the connection `c`, which speaks HTTP/2. The
server has sent nothing that it may not send. -/
structure IsUploads2 (c : Conn) (own : List NetEvent) : Prop where
  single : ∀ e ∈ own, e.carries c = true
  version : versionOf (received c own) = .http2
  knows : (runOf limits hpack c own).1.Knows limits c (runOf limits hpack c own).2
  clean : (runOf limits hpack c own).1.reading.junk = false

/-- The goroutine that serves the connection `c` of HTTP/2 owns it. -/
def ownUploads2 (c : Conn) (uploading : H2.Uploading hpack.Table) (uploads : List UploadEvent) :
    IProp GF :=
  iprop(∃ own, ownOctets γ.conns c own ∗
    ⌜IsUploads2 limits hpack c own ∧ runOf limits hpack c own = (uploading, uploads)⌝)

variable {limits hpack}

omit [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] go_gctx in
theorem runOf_snoc (c : Conn) (own : List NetEvent) (e : NetEvent) :
    runOf limits hpack c (own ++ [e]) =
      (((runOf limits hpack c own).1.step limits hpack c e).1,
        (runOf limits hpack c own).2 ++ ((runOf limits hpack c own).1.step limits hpack c e).2) :=
  H2.Uploading.run_snoc _ _ _ _

omit [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] go_gctx in
theorem IsUploads2.adds {c : Conn} {own : List NetEvent} (is : IsUploads2 limits hpack c own)
    {e : NetEvent} (isConn : e.conn = c) :
    versionUploadsAt limits hpack own e = ((runOf limits hpack c own).1.step limits hpack c e).2 := by
  subst isConn
  unfold versionUploadsAt
  rw [is.version]
  rfl

omit [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] go_gctx in
theorem IsUploads2.step {c : Conn} {own : List NetEvent} (is : IsUploads2 limits hpack c own)
    {e : NetEvent} (carries : e.carries c = true)
    (clean : ((runOf limits hpack c own).1.step limits hpack c e).1.reading.junk = false) :
    IsUploads2 limits hpack c (own ++ [e]) where
  single x mem := by
    rcases List.mem_append.1 mem with old | now
    · exact is.single x old
    · rw [List.mem_singleton.1 now]; exact carries
  version := by rw [received_append]; exact versionOf_http2 _ is.version
  knows := by rw [runOf_snoc]; exact is.knows.step e clean
  clean := by rw [runOf_snoc]; exact clean

omit [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] go_gctx in
/-- What the whole history has of this connection. -/
theorem IsUploads2.filter (unique : hpack.Unique) {c : Conn} {own h : List NetEvent}
    (is : IsUploads2 limits hpack c own) (isOwn : octetsOn c h = own)
    (wf : Wf (wholeOf (streamIn (uploadsAllOf limits hpack h)))) :
    (uploadsAllOf limits hpack h).filter (fun e => e.conn = c) = (runOf limits hpack c own).2 := by
  subst isOwn
  exact uploadsAllOf_filter unique h wf c (by rw [is.version]; exact nofun)

/-! ## Writing -/

/-- Before a write, and after each part of it: the events `left` are still to leave, and the history of
the connection is `uploads`. They are parts of `answer`. `parts` are all parts of the write. What the
server has for the answer can be given back as `owes`. -/
def leavesUploads (c : Conn) (parts : List (Nat × H2.Part)) (answer : Option H2.Answer)
    (owes : IProp GF) (uploads left : List UploadEvent) : IProp GF :=
  iprop(⌜left = [] ∧ ∀ one, answer = some one → (one.stream, .ended one.response) ∈ parts⌝ ∨
    (∃ one message, ⌜answer = some one ∧ H2.LeavesWhole c one message parts uploads left⌝ ∗
      C.toUpload.toStream.owed ⟨c, one.stream⟩ one.response one.ended message ∗
      (C.toUpload.toStream.owed ⟨c, one.stream⟩ one.response one.ended message -∗ owes)) ∨
    ∃ one seen, ⌜answer = some one ∧ H2.LeavesEarly c one seen parts uploads left⌝ ∗
      C.early ⟨c, one.stream⟩ seen one.response ∗
      (C.early ⟨c, one.stream⟩ seen one.response -∗ owes))

variable (limits hpack) (unique : hpack.Unique)
include unique

/-- A part `d` of a write is sent, and adds the events `now`. -/
theorem uploads2_send (c : Conn) (own : List NetEvent) (is : IsUploads2 limits hpack c own)
    (d : Bytes) (parts : List (Nat × H2.Part)) (answer : Option H2.Answer) (owes : IProp GF)
    (now later : List UploadEvent)
    (adds : ((runOf limits hpack c own).1.step limits hpack c (.send c d)).2 = now) :
    ⊢ uploadInvAllAt limits hpack γ C -∗ ownOctets γ.conns c own -∗
      leavesUploads C c parts answer owes (runOf limits hpack c own).2 (now ++ later) -∗
      £ 1 ={⊤,∅}=∗
      ∃ h, tcpHist h ∗ (tcpHist (h ++ [.send c d]) ={∅,⊤}=∗
        ownOctets γ.conns c (own ++ [.send c d]) ∗
          leavesUploads C c parts answer owes ((runOf limits hpack c own).2 ++ now) later) := by
  have added : ∀ h : List NetEvent, octetsOn c h = own →
      uploadsAllOf limits hpack (h ++ [.send c d]) = uploadsAllOf limits hpack h ++ now :=
    fun h isOwn => by
      rw [uploadsAllOf_snoc, show (NetEvent.send c d).conn = c from rfl, isOwn, is.adds rfl, adds]
  iintro #Hinv Hc Hleaves Hlc
  unfold leavesUploads
  icases Hleaves with (%nothing | ⟨%one, %message, %known, Howed, Hback⟩ | ⟨%one, %seen, %known,
    Howed, Hback⟩)
  · obtain ⟨none, complete⟩ := nothing
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 none
    imod uploadAll_send limits hpack C γ c own d iprop(True) iprop(True) (fun h isOwn wf => by
      rw [added h isOwn, List.append_nil]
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
    iframe Hc
    ileft; ipureintro; exact ⟨rfl, complete⟩
  · obtain ⟨rfl, leave⟩ := known
    obtain ⟨events, rfl, may, arrived, allowed, last, next⟩ := leave.next
    imod uploadAll_send limits hpack C γ c own d
      (C.toUpload.toStream.owed ⟨c, one.stream⟩ one.response one.ended message)
      iprop(⌜.whole (.resp ⟨c, one.stream⟩ one.response) ∈ events⌝ ∨
        C.toUpload.toStream.owed ⟨c, one.stream⟩ one.response one.ended message)
      (fun h isOwn wf => by
        have same := is.filter unique isOwn wf
        have isArrived : inEvent c one.stream message ∈
            wholeOf (streamIn (uploadsAllOf limits hpack h)) := by
          refine (mem_wholeOf_filter (c := c) (by cases message <;> rfl)).1 ?_
          rw [same]; exact arrived
        have isAllowed : Allowed (wholeOf (streamIn (uploadsAllOf limits hpack h)))
            (.resp ⟨c, one.stream⟩ one.response) := by
          refine ⟨(arrivedOn_filter _ ⟨c, one.stream⟩).1 ?_, fun ⟨v, mem⟩ => allowed.2 ⟨v, ?_⟩⟩
          · show Arrived (wholeOf (streamIn ((uploadsAllOf limits hpack h).filter
              fun e => e.conn = c))) _
            rw [same]; exact allowed.1
          · rw [← same]; exact (mem_wholeOf_filter (c := c) rfl).2 mem
        have mayHere : MayLeave (streamIn (uploadsAllOf limits hpack h)) ⟨c, one.stream⟩
            one.response events := by
          have parts := parts_filter (uploadsAllOf limits hpack h) c one.stream
          rw [same] at parts
          exact may.congr parts
        have isWf := (wf_snoc _ _).2 ⟨wf, isAllowed⟩
        rw [added h isOwn]
        refine ⟨?_, uploads_leave C message isWf isArrived mayHere fun mem => (last mem).1⟩
        rw [streamIn_append, streamIn_stream, wholeOf_append, mayHere.wholeOf]
        split
        · exact isWf
        · rw [List.append_nil]; exact wf) $$ Hinv Hc Howed Hlc with ⟨%h, Hh, Hdone⟩
    imodintro
    iexists h
    iframe Hh
    iintro Hh
    imod Hdone $$ Hh with ⟨Hc, Howed⟩
    imodintro
    iframe Hc
    by_cases mem : .whole (.resp ⟨c, one.stream⟩ one.response) ∈ events
    · ileft
      ipureintro
      obtain ⟨-, isPart, none⟩ := last mem
      exact ⟨none, fun _ same => by cases same; exact isPart⟩
    · icases Howed with (%mem' | Howed)
      · exact absurd mem' mem
      iright; ileft
      iexists one, message
      iframe Howed Hback
      ipureintro
      exact ⟨rfl, next mem⟩
  · obtain ⟨rfl, leave⟩ := known
    obtain ⟨lefts, rfl, may, notArrived, ⟨r, isArrived, begins⟩, last, next⟩ := leave.next
    imod uploadAll_send limits hpack C γ c own d (C.early ⟨c, one.stream⟩ seen one.response)
      iprop(⌜∃ left ∈ lefts, left.ended = true⌝ ∨ C.early ⟨c, one.stream⟩ seen one.response)
      (fun h isOwn wf => by
        have same := is.filter unique isOwn wf
        have notHere : ¬ Arrived (wholeOf (streamIn (uploadsAllOf limits hpack h)))
            ⟨c, one.stream⟩ := fun arrived => notArrived (by
          rw [← same]; exact (arrivedOn_filter _ ⟨c, one.stream⟩).2 arrived)
        have here : arrivedIn (uploadsAllOf limits hpack h) ⟨c, one.stream⟩ = some r := by
          rw [← arrivedIn_filter, same]; exact isArrived
        rw [added h isOwn]
        refine ⟨?_, uploads_leaveEarly C begins lefts _ notHere here may⟩
        rw [streamIn_append, wholeOf_append]
        rw [show streamIn (lefts.map (UploadEvent.early ⟨c, one.stream⟩)) = [] by
          unfold streamIn
          rw [List.filterMap_eq_nil_iff]
          intro e mem
          obtain ⟨left, -, rfl⟩ := List.mem_map.1 mem
          rfl]
        simpa [wholeOf] using wf) $$ Hinv Hc Howed Hlc with ⟨%h, Hh, Hdone⟩
    imodintro
    iexists h
    iframe Hh
    iintro Hh
    imod Hdone $$ Hh with ⟨Hc, Howed⟩
    imodintro
    iframe Hc
    icases Howed with (%isEnd | Howed)
    · ileft
      ipureintro
      obtain ⟨isPart, none⟩ := last isEnd
      exact ⟨none, fun _ same => by cases same; exact isPart⟩
    · iright; iright
      iexists one, seen
      iframe Howed Hback
      ipureintro
      exact ⟨rfl, next⟩

end steps

/-! ## At the operations of the network -/

section ops
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
variable [go_gctx : GoGlobalContext] [go.IntoValInj GoString] [go.IntoValInj w64]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable (limits : Limits) (hpack : H2.Compression) (C : UploadAllContract GF) (γ : UploadNames)
variable (unique : hpack.Unique)
include unique

/-- Reading from a connection of HTTP/2. The octets add what `H2.Uploading.step` says to the history, and
the owner gets `queued` for the requests that they complete. -/
theorem wp_uploads2Read (c max : w64) (uploading : H2.Uploading hpack.Table)
    (uploads : List UploadEvent) (Φ : val → IProp GF) :
    ⊢ uploadInvAllAt limits hpack γ C -∗
      ownUploads2 limits hpack γ (tcpConn GF c) uploading uploads -∗
      ((ownUploads2 limits hpack γ (tcpConn GF c) uploading uploads -∗
          Φ (PairV #(go!"") #false)) ∧
       (∀ d : GoString,
         ⌜uploading.Knows limits (tcpConn GF c) uploads⌝ -∗
         ownUploads2 limits hpack γ (tcpConn GF c)
           (uploading.step limits hpack (tcpConn GF c) (.recv (tcpConn GF c) d)).1
           (uploads ++ (uploading.step limits hpack (tcpConn GF c) (.recv (tcpConn GF c) d)).2) -∗
         ([∗list] _k ↦ e ∈ (uploading.step limits hpack (tcpConn GF c) (.recv (tcpConn GF c) d)).2,
           C.brings γ e) -∗
         Φ (PairV #d #true))) -∗
      WP (ExternalOp tcpExt.name "Read" (Val (PairV #c #max))) {{ Φ }} := by
  unfold ownUploads2
  iintro #Hinv ⟨%own, Hc, %known⟩ HΦ
  obtain ⟨is, isRun⟩ := known
  iapply wp_tcpRead
  rw [Std.LawfulSet.diff_empty]
  inext
  imod uploadAll_recv limits hpack C γ (tcpConn GF c) own (fun h d isOwn wf => by
      rw [is.adds (e := .recv (tcpConn GF c) d) rfl]
      refine mayArriveAll_filter (c := tcpConn GF c) _ _ (H2.Uploading.step_conn _ _) ?_
      rw [is.filter unique isOwn wf]
      exact (is.knows.receive (tcpConn GF c) d).2) $$ Hinv Hc with ⟨%h, Hh, Hdone⟩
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
    iapply HΦ
    iexists own
    iframe Hc
    ipureintro; exact ⟨is, isRun⟩
  | true =>
    rw [ite_eq_left rfl]
    icases Hh with ⟨-, Hh⟩
    icases Hdone with ⟨-, Hdone⟩
    imod Hdone $$ %d Hlc Hh with ⟨Hc, Hgiven⟩
    iintro !> -
    icases HΦ with ⟨-, HΦ⟩
    rw [is.adds (e := .recv (tcpConn GF c) d) rfl, isRun]
    have isNext := is.step (e := .recv (tcpConn GF c) d) (by simp [NetEvent.carries])
      ((H2.Reading.receive_junk _ _).trans is.clean)
    have knows := is.knows
    rw [isRun] at knows
    iapply HΦ $$ %d %knows [Hc] Hgiven
    iexists own ++ [.recv (tcpConn GF c) d]
    iframe Hc
    ipureintro
    exact ⟨isNext, by rw [runOf_snoc, isRun]⟩

/-- Writing on a connection of HTTP/2, whose events are left as `leavesUploads` says. If the write
fails, the connection is lost, and the server sends nothing more on it. -/
theorem wp_uploads2Write (c : w64) (uploading : H2.Uploading hpack.Table)
    (uploads : List UploadEvent) (whole : uploading.reading.sent = []) (out : Bytes)
    (clean : (uploading.step limits hpack (tcpConn GF c)
      (.send (tcpConn GF c) out)).1.reading.junk = false)
    (parts : List (Nat × H2.Part)) (answer : Option H2.Answer) (owes : IProp GF)
    (Φ : val → IProp GF) :
    ⊢ uploadInvAllAt limits hpack γ C -∗
      ownUploads2 limits hpack γ (tcpConn GF c) uploading uploads -∗
      leavesUploads C (tcpConn GF c) parts answer owes uploads
        (uploading.step limits hpack (tcpConn GF c) (.send (tcpConn GF c) out)).2 -∗
      ((ownUploads2 limits hpack γ (tcpConn GF c)
            (uploading.step limits hpack (tcpConn GF c) (.send (tcpConn GF c) out)).1
            (uploads ++
              (uploading.step limits hpack (tcpConn GF c) (.send (tcpConn GF c) out)).2) -∗
          (⌜∀ one, answer = some one → (one.stream, .ended one.response) ∈ parts⌝ ∨ owes) -∗
          Φ #true) ∧ Φ #false) -∗
      WP (ExternalOp tcpExt.name "Write" (Val (PairV #c #(out : GoString)))) {{ Φ }} := by
  unfold ownUploads2
  iintro #Hinv ⟨%own, Hc, %known⟩ Hleaves HΦ
  obtain ⟨is, isRun⟩ := known
  iapply wp_tcpWrite c out (fun rest => iprop(∃ (a : Bytes) (own' : List NetEvent),
      ⌜out = a ++ rest ∧ IsUploads2 limits hpack (tcpConn GF c) own' ∧
        runOf limits hpack (tcpConn GF c) own' =
          ((uploading.step limits hpack (tcpConn GF c) (.send (tcpConn GF c) a)).1,
            uploads ++ (uploading.step limits hpack (tcpConn GF c) (.send (tcpConn GF c) a)).2)⌝ ∗
      ownOctets γ.conns (tcpConn GF c) own' ∗
      leavesUploads C (tcpConn GF c) parts answer owes (runOf limits hpack (tcpConn GF c) own').2
        ((runOf limits hpack (tcpConn GF c) own').1.step limits hpack (tcpConn GF c)
          (.send (tcpConn GF c) rest)).2)) Φ
    $$ [] [Hc Hleaves] [HΦ]
  · iintro !> %d₁ %d₂ - ⟨%a, %own', %now', Hc, Hleaves⟩ Hlc
    obtain ⟨isOut, is', isRun'⟩ := now'
    have cleanBoth := H2.Uploading.step_first uploading (tcpConn GF c) (a ++ d₁) d₂
      (by rw [List.append_assoc, ← isOut]; exact clean)
    have cleanFirst := H2.Uploading.step_first uploading (tcpConn GF c) a d₁ cleanBoth
    have two := H2.Uploading.step_two uploading (tcpConn GF c) a d₁ cleanFirst
    have cleanNow : ((runOf limits hpack (tcpConn GF c) own').1.step limits hpack (tcpConn GF c)
        (.send (tcpConn GF c) d₁)).1.reading.junk = false := by
      rw [isRun', ← congrArg Prod.fst two]; exact cleanBoth
    rw [H2.Uploading.step_two (runOf limits hpack (tcpConn GF c) own').1 (tcpConn GF c) d₁ d₂ cleanNow]
    imod uploads2_send limits hpack C γ unique (tcpConn GF c) own' is' d₁ parts answer owes _ _ rfl
      $$ Hinv Hc Hleaves Hlc with ⟨%h, Hh, Hdone⟩
    imodintro
    iexists h
    iframe Hh
    iintro - Hh
    imod Hdone $$ Hh with ⟨Hc, Hleaves⟩
    imodintro
    iexists a ++ d₁, own' ++ [.send (tcpConn GF c) d₁]
    rw [runOf_snoc]
    iframe Hc Hleaves
    ipureintro
    refine ⟨by rw [isOut, List.append_assoc], is'.step (by simp [NetEvent.carries]) cleanNow, ?_⟩
    rw [isRun', two]
    dsimp only
    rw [List.append_assoc]
  · iexists [], own
    rw [isRun]
    iframe Hc Hleaves
    ipureintro
    refine ⟨rfl, is, ?_⟩
    rw [H2.Uploading.step_nothing whole, List.append_nil]
  · isplit
    · iintro ⟨%a, %own', %now', Hc, Hleaves⟩
      obtain ⟨isOut, is', isRun'⟩ := now'
      rw [List.append_nil] at isOut
      subst isOut
      icases HΦ with ⟨HΦ, -⟩
      iapply HΦ $$ [Hc]
      · iexists own'
        iframe Hc
        ipureintro; exact ⟨is', isRun'⟩
      unfold leavesUploads
      icases Hleaves with (%nothing | ⟨%one, %message, %known, Howed, Hback⟩ | ⟨%one, %seen, %known,
        Howed, Hback⟩)
      · ileft; ipureintro; exact nothing.2
      · iright; iapply Hback $$ Howed
      · iright; iapply Hback $$ Howed
    · iintro %rest -
      icases HΦ with ⟨-, HΦ⟩
      iexact HΦ

end ops

end Wandler
