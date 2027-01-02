/-
The streams whose handlers read bodies that are arriving, between two frames and while the server reads one
of their frames.

Between two frames the server keeps such a stream as one whose request a handler has got, which is a stand-in
for the request. While it reads a frame on the stream, the server keeps the request itself, as for the
streams without a handler. So what is proved of a frame on those (`Serial.Agrees.content`, `.section`) holds
here:

* `arriving_takeBack`: before the frame.
* `arriving_hand`: after the frame, if the body goes on.
* `arriving_end`, `arriving_complete`: after the frame, if it was the last one of a request that the server
  serves.
-/
module

public import Wandler.Proof.H2Upload.Body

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
variable (config : Config) (C : UploadAllContract GF) (γ : UploadNames) (bodies : GName) (c : w64)

namespace github_com.iasakura.wandler

/-- The owner of the connection `c`. -/
def uploadsConn : Http2Conn config.words H2.hpack (uploadParts C γ bodies) :=
  Http2Conn.ofUploads config.words C γ bodies (tcpConn GF c) H2.hpack H2.hpack_unique

theorem uploadsConn_own (seen : H2.Reading H2.hpack.Table) (octets : Bytes)
    (heard : List (Nat × Except Refusal Wandler.Request)) :
    (uploadsConn config C γ bodies c).own (tcpConn GF c) seen octets heard =
      ownUploadConn config.words H2.hpack C γ bodies (tcpConn GF c) seen octets heard := rfl

/-- A stand-in names the stream of its request. -/
theorem uploadConn_stream (seen : H2.Reading H2.hpack.Table) (octets : Bytes)
    (heard : List (Nat × Except Refusal Wandler.Request)) (stream : Nat) (at' : Loc) (e : UploadEntry)
    (mem : (stream, .ok (e.standIn at')) ∈ heard) :
    (uploadsConn config C γ bodies c).own (tcpConn GF c) seen octets heard ⊢
      ⌜e.stream = stream⌝ := by
  show ownUploadConn config.words H2.hpack C γ bodies (tcpConn GF c) seen octets heard ⊢ _
  unfold ownUploadConn
  iintro ⟨%uploading, %uploads, %before, %handed, %kept, -, %known, -, -⟩
  obtain ⟨body, -, same, -⟩ := known.2.holds stream _ mem (H2.standIn_isStandIn _ _ _)
  ipureintro
  exact (H2.standIn_inj same).1

/-- What the client's side is when the request on `stream` has become `request`. -/
abbrev withRequest (seen : H2.Reading H2.hpack.Table) (stream : Nat) (request : H2.RequestState) :
    H2.Reading H2.hpack.Table :=
  { seen with state := { seen.state with client := seen.state.client.setRequest stream request } }

/-- Before a frame on the stream: the server has the request itself. -/
theorem arriving_takeBack {seen : H2.Reading H2.hpack.Table} {octets : Bytes}
    {heard : List (Nat × Except Refusal Wandler.Request)} {at' : Loc} {e : UploadEntry} {arrived : Bytes}
    {serial : H2.Serial H2.hpack.Table} {front back : List H2.Kept} {kept : H2.Kept}
    (agrees : serial.Agrees seen.state) (isAt : serial.streams = front ++ kept :: back)
    (isHandling : kept.progress = .handling (e.standIn at'))
    (mem : (kept.stream, .ok (e.standIn at')) ∈ heard) :
    (uploadsConn config C γ bodies c).own (tcpConn GF c) seen octets heard ∗
        isUploadBody bodies at' e ∗ uploadHalf e false arrived ⊢
      ⌜e.stream = kept.stream ∧ H2.Begins config.words e.fields arrived (e.far arrived) ∧
        (serial.keep (front ++
          { kept with progress := .receiving e.fields arrived } :: back)).Agrees
            (withRequest seen kept.stream (.started e.fields arrived)).state⌝ ∗
      (uploadsConn config C γ bodies c).own (tcpConn GF c)
        (withRequest seen kept.stream (.started e.fields arrived)) octets
        (H2.without heard kept.stream) ∗
      uploadHalf e false arrived ∗ uploadHalf e false arrived := by
  iintro ⟨Hc, #Hentry, Hhalf⟩
  ihave %same := uploadConn_stream config C γ bodies c seen octets heard kept.stream at' e mem $$ Hc
  obtain ⟨stream, credit, sent, consumed, progress, early⟩ := kept
  dsimp only at same isHandling mem ⊢
  subst same
  have progress := (agrees.at isAt).progress
  dsimp only at progress
  rw [isHandling] at progress
  have after := agrees.takeBack isAt isHandling e.fields arrived
  rw [uploadsConn_own, uploadsConn_own]
  ihave H := uploadConn_takeBack config.words H2.hpack C γ bodies (tcpConn GF c) seen octets heard at' e
    arrived mem progress.2.1 $$ [$Hc $Hhalf $Hentry]
  icases H with ⟨Hc, Hhalf, Hhalf', %facts⟩
  iframe Hhalf Hhalf'
  iframe Hc
  ipureintro; exact ⟨rfl, facts.1, after⟩

/-- The handler of the entry `e` has the request on a stream, of which more is to arrive. -/
theorem arriving_hand {p : Loc} {streams : GoSlice} {receiving : Option H2.Unfinished} {octets : Bytes}
    {heard : List (Nat × Except Refusal Wandler.Request)} {at' : Loc} {e : UploadEntry} {arrived : Bytes}
    {front back : List H2.Kept} {kept : H2.Kept}
    (isReceiving : kept.progress = .receiving e.fields arrived) (isStream : e.stream = kept.stream)
    (begins : H2.Begins config.words e.fields arrived (e.far arrived)) :
    ownSerial config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c p streams receiving
          octets heard (front ++ kept :: back) ∗
        isUploadBody bodies at' e ∗ uploadHalf e false arrived ⊢
      ownSerial config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c p streams receiving
        octets ((kept.stream, .ok (e.standIn at')) :: H2.without heard kept.stream)
        (front ++ { kept with progress := .handling (e.standIn at') } :: back) := by
  obtain ⟨stream, credit, sent, consumed, progress, early⟩ := kept
  dsimp only at isReceiving isStream ⊢
  subst isStream
  iintro ⟨Hserial, #Hentry, Hhalf⟩
  iunfold ownSerial at Hserial
  icases Hserial with ⟨%seen, %serial, Hc, Hp, %agrees, %isNext, %isAll⟩
  iunfold ownConn at Hp
  icases Hp with ⟨%pv, Hp, %same, Hdecoder, Hdates⟩
  have right := agrees.at isAll
  have progress := right.progress
  dsimp only at progress
  rw [isReceiving] at progress
  have after := agrees.handArriving isAll isReceiving e.request.method (locTag at')
  have opened := right.opened
  rw [uploadsConn_own]
  ihave Hc := uploadConn_hand config.words H2.hpack C γ bodies (tcpConn GF c) seen octets heard at' e
    arrived opened progress.1 begins $$ [$Hc $Hhalf $Hentry]
  rw [← uploadsConn_own]
  iapply ownSerial_intro config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c
    (seen := withRequest seen e.stream (.ended e.request.method)) (receiving := receiving)
    (all := front ++ ⟨e.stream, credit, sent, consumed, .handling (e.standIn at'), early⟩ :: back)
    (same.keep config c _) after isNext rfl
  iframe

/-- All of the request has arrived on a stream, and the handler of the entry `e` has it. -/
theorem arriving_end {p : Loc} {streams : GoSlice} {receiving : Option H2.Unfinished} {octets : Bytes}
    {heard : List (Nat × Except Refusal Wandler.Request)} {at' : Loc} {e : UploadEntry} {arrived : Bytes}
    {front back : List H2.Kept} {kept : H2.Kept}
    (isArrived : kept.progress = .arrived (.ok (e.far arrived))) (isStream : e.stream = kept.stream)
    (isHeard : (kept.stream, .ok (e.far arrived)) ∈ heard)
    (absent : ∀ request, (kept.stream, .ok request) ∈ heard → ¬ request.IsStandIn) :
    ownSerial config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c p streams receiving
          octets heard (front ++ kept :: back) ∗
        isUploadBody bodies at' e ∗ uploadHalf e true arrived ∗
        isWhole C γ (tcpConn GF c) e arrived ⊢
      ownSerial config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c p streams receiving
        octets ((kept.stream, .ok (e.standIn at')) :: heard)
        (front ++ { kept with progress := .handling (e.standIn at') } :: back) := by
  obtain ⟨stream, credit, sent, consumed, progress, early⟩ := kept
  dsimp only at isArrived isStream isHeard absent ⊢
  subst isStream
  iintro ⟨Hserial, #Hentry, Hhalf, #Hwhole⟩
  iunfold ownSerial at Hserial
  icases Hserial with ⟨%seen, %serial, Hc, Hp, %agrees, %isNext, %isAll⟩
  iunfold ownConn at Hp
  icases Hp with ⟨%pv, Hp, %same, Hdecoder, Hdates⟩
  have progress := (agrees.at isAll).progress
  dsimp only at progress
  rw [isArrived] at progress
  have after : (serial.keep
      (front ++ ⟨e.stream, credit, sent, consumed, .handling (e.standIn at'), early⟩ :: back)).Agrees
        seen.state := by
    have right := agrees.at isAll
    exact agrees.update isAll rfl { agrees.toAgreesWithout with } rfl
      ⟨Nat.le_refl _, fun _ _ => rfl, fun _ _ => Nat.le_refl _, fun _ => Nat.le_refl _,
        fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => id, fun _ isEarly => isEarly⟩
      ⟨right.opened, right.credit, right.sent, right.granted, progress, right.early⟩
  rw [uploadsConn_own]
  ihave Hc := uploadConn_end config.words H2.hpack C γ bodies (tcpConn GF c) seen octets heard at' e
    arrived isHeard absent $$ [$Hc $Hhalf $Hentry $Hwhole]
  rw [← uploadsConn_own]
  iapply ownSerial_intro config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c
    (seen := seen) (receiving := receiving)
    (all := front ++ ⟨e.stream, credit, sent, consumed, .handling (e.standIn at'), early⟩ :: back)
    (same.keep config c _) after isNext rfl
  iframe

/-- The last frame of a request that the server serves has arrived: what the application has given for the
request is for the handler of the entry `e`. -/
theorem arriving_complete {p : Loc} {streams : GoSlice} {receiving : Option H2.Unfinished} {octets : Bytes}
    {heard : List (Nat × Except Refusal Wandler.Request)} {at' : Loc} {e : UploadEntry} {before : Bytes}
    (more : Bytes) {front back : List H2.Kept} {kept : H2.Kept}
    (isArrived : kept.progress = .arrived (.ok (e.far (before ++ more))))
    (isStream : e.stream = kept.stream) :
    ownSerial config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c p streams receiving octets
          ((kept.stream, .ok (e.far (before ++ more))) :: H2.without heard kept.stream)
          (front ++ kept :: back) ∗
        (uploadParts C γ bodies).arrival
          (H2.arrivedEvent (tcpConn GF c) (kept.stream, .ok (e.far (before ++ more)))) ∗
        isUploadBody bodies at' e ∗ uploadHalf e false before ∗ uploadHalf e false before ⊢
      |={⊤}=> (ownSerial config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c p streams receiving octets
          ((kept.stream, .ok (e.standIn at')) :: (kept.stream, .ok (e.far (before ++ more))) ::
            H2.without heard kept.stream)
          (front ++ { kept with progress := .handling (e.standIn at') } :: back) ∗
        uploadHalf e true (before ++ more) ∗ isWhole C γ (tcpConn GF c) e (before ++ more)) := by
  iintro ⟨Hserial, Hgiven, #Hentry, Hhalf, Hhalf'⟩
  rw [show (uploadParts C γ bodies).arrival (H2.arrivedEvent (tcpConn GF c)
      (kept.stream, .ok (e.far (before ++ more)))) =
    iprop(⌜¬ (e.far (before ++ more)).IsStandIn⌝ ∗
      C.queued ⟨tcpConn GF c, kept.stream⟩ (e.far (before ++ more)) ∗
      isComplete γ ⟨tcpConn GF c, kept.stream⟩ (e.far (before ++ more))) from rfl, ← isStream]
  icases Hgiven with ⟨%isReal, Hqueued, #Hcomplete⟩
  imod uploadHalf_more e true before more $$ Hhalf Hhalf' with ⟨Hhalf, Hhalf', Hended⟩
  ihave #Hended := Hended $$ %rfl
  imod isWhole_alloc C γ (tcpConn GF c) e (before ++ more) $$ Hcomplete Hended Hqueued with #Hwhole
  imodintro
  iframe Hhalf Hwhole
  rw [isStream]
  iapply arriving_end config C γ bodies c (at' := at') (e := e) (arrived := before ++ more)
    isArrived isStream (by simp)
    (fun request mem => by
      rcases List.mem_cons.1 mem with same | old
      · cases same; exact isReal
      · exact absurd rfl (H2.mem_without.1 old).2)
  iframe Hserial Hentry Hhalf' Hwhole

end github_com.iasakura.wandler

end proof

end Perennial
