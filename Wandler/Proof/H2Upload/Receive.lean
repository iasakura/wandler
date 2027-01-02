/-
What the server does with the frames of a request whose handler reads the body (`receiveBody` in
`h2upload.go`).

* `Arrives`: the stream and its `h2Body`, before the frame.
* `wp_h2Link_receiveContent`: a frame with content.
* `wp_h2Link_receiveTrailers`: the trailers.
-/
module

public import Wandler.Proof.H2Upload.Arriving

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
variable (R : Qp → IProp GF) (total : Qp)

namespace github_com.iasakura.wandler

open github_com.mit_pdos.perennial.goose.model.strings (wp_string_len)

/-- The handler for the entry `e` has the request on the stream `v`, which the server keeps as
  `kept`. The
body is in `b`: `arrived` has arrived, and the handler has not taken `content`. More may come. -/
structure Arrives (heard : List (Nat × Except Refusal Wandler.Request)) (v : h2Stream) (kept : H2.Kept)
    (e : UploadEntry) (at' : Loc) (b : h2Body) (arrived got content : Bytes) : Prop where
  keeps : KeepsStream v kept
  isActive : v.progress' = W64 4
  isHandling : kept.progress = .handling (e.standIn at')
  unsent : kept.sent = 0
  mem : (kept.stream, .ok (e.standIn at')) ∈ heard
  noRest : v.rest' = []
  isOpen : b.state' = W64 0
  right : BodyIs config.words e b false arrived got content

omit [HasExt tcpExt] package_sem go_gctx names in
/-- The server has not heard of a body that is arriving on a stream of which it has forgotten all. -/
theorem clear_without (seen : H2.Reading H2.hpack.Table)
    (heard : List (Nat × Except Refusal Wandler.Request)) (stream : Nat) :
    H2.Clear seen (H2.without heard stream) stream := by
  rintro ⟨request, mem, -⟩
  exact absurd rfl (H2.mem_without.1 mem).2

/-- `receiveBody` reads content. -/
theorem wp_h2Link_receiveContent (mu : internal.sync.LockNames)
    (l s conn p reader jobs ended st at' : Loc) (longest maxBlock : Nat) (v : h2Stream) (b : h2Body)
    (kept : H2.Kept) (e : UploadEntry) (arrived got content : Bytes) (share : Qp)
    (streams settings : GoSlice) (endStream : Bool) (data : Bytes) (padding : Option Bytes)
    (fits : kept.stream < 2 ^ 31 ∧ H2.dataLength data padding ≤ 16384)
    {seen : H2.Reading H2.hpack.Table} {octets rest : Bytes}
    (heard : List (Nat × Except Refusal Wandler.Request))
    (facts : Arrives config heard v kept e at' b arrived got content)
    (next : H2.nextStep maxBlock seen.receiving octets =
      .piece (.frame (.data kept.stream endStream data padding)) rest)
    {serial : H2.Serial H2.hpack.Table} (agrees : serial.Agrees seen.state)
    (started : serial.started = true) {front back : List H2.Kept}
    (isAt : serial.streams = front ++ kept :: back) :
    {{ (uploadsConn config C γ bodies c).inv ∗
        isLink config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c R total mu l s conn p
          reader jobs ended longest ∗
        isUploadBody bodies at' e ∗ isHanded v.job' share (e.standIn at') ∗ ownTurn v.job' .whole ∗
        (uploadsConn config C γ bodies c).own (tcpConn GF c) seen octets heard ∗
        ownConn config c p streams serial ∗ st ↦ v ∗
        ownOthers config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c heard streams st
          front back ∗
        at' ↦ b ∗ ownContent b.parts' b.held' content ∗
        uploadHalf e false arrived ∗ ghostVar e.got (1 : Qp).half got }}
      (App (App (App (Val (l @!! go.GoType.PointerType h2Link.ty @!! go!"receiveBody"))
        (Val #((H2.Frame.data kept.stream endStream data padding).toGo settings))) (Val #st))
        (Val #at'))
    {{ (ok : Bool), RET #ok; ownBody config.words C γ (tcpConn GF c) at' e ∗
        if ok then ownServed config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c p rest
        else True }} := by
  wp_start as ⟨#Hinv, #Hlink, #Hentry, #Hhanded, Hturn, Hc, Hp, Hst, Hothers, Hbody, Hcontent,
    Hhalf, Hgot⟩
  ihave #Hfields :
    (isLink config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c R total mu
      l s conn p reader jobs ended longest : IProp GF) $$ []
  · iexact Hlink
  iunfold isLink at Hfields
  iNamed Hfields
  obtain ⟨keeps, isActive, isHandling, unsent, mem, noRest, isOpen, right⟩ := facts
  iunfold ownConn at Hp
  icases Hp with ⟨%pv, Hp, %same, Hdecoder, Hdates⟩
  obtain rfl := same.streams
  -- The server has the request itself while it reads the frame.
  icases arriving_takeBack config C γ bodies c agrees isAt isHandling mem $$ [$Hc $Hentry $Hhalf]
    with ⟨%taken, Hc, Hhalf, Hhalf'⟩
  obtain ⟨isStream, begins, agrees'⟩ := taken
  have distinct := others_of_nodup (by have := agrees.nodup; rwa [isAt] at this)
  ihave Hothers := ownOthers_forget config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c
    kept.stream pv.streams' st front back distinct $$ Hothers
  rw [show (heard.filter fun message => message.1 ≠ kept.stream) = H2.without heard kept.stream from
    rfl]
  have clear := clear_without (withRequest seen kept.stream (.started e.fields arrived)) heard
    kept.stream
  have small := keeps.consumedSmall isActive
  have isTotal := right.total (by rw [isOpen]; decide)
  have isMaxBody : config.words.body = uint.nat pv.maxBody' := by rw [same.maxBody]; rfl
  have arrivedFits := right.fits
  have dataFits : data.length ≤ H2.dataLength data padding := Nat.le_add_right _ _
  unfold H2.Frame.toGo
  dsimp only
  wp_auto
  wp_apply wp_string_len as -
  generalize isLength : W64 (data.length : Int) +
    W64 ((H2.dataLength data padding - data.length : Nat) : Int) = length
  have isLength : uint.nat length = H2.dataLength data padding := by word
  wp_apply wp_h2Conn_consume config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c p pv
    pv.streams' length _ isLength fits.2 octets _ kept.stream clear agrees' (same.keep config c _)
    $$ [$Hinv $Hc $Hp] as %ok Hafter
  cases ok with
  | false =>
    wp_auto
    iapply HΦ $$ %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    isplitl
    · iapply ownBody_arriving config.words C γ (tcpConn GF c) right isOpen
      iframe
    · itrivial
  | true =>
  simp only [↓reduceIte]
  icases Hafter with ⟨%consumed, %server, %after, Hp, Hc⟩
  obtain ⟨granted, clear', same'⟩ := after
  wp_auto
  rw [← uploadsConn_own]
  have next' : H2.nextStep maxBlock
      ((withRequest seen kept.stream (.started e.fields arrived)).withServer server).receiving octets =
    .piece (.frame (.data kept.stream endStream data padding)) rest := next
  obtain ⟨client, receives, after⟩ := granted.content (limits := config.words)
    (serial := { serial.keep (front ++
        { kept with progress := .receiving e.fields arrived } :: back) with
      consumed := (uint.nat consumed : Int) - (2 ^ 30 - 65535) - H2.dataLength data padding })
    (by exact started) rfl rfl endStream data padding
  have streamRead := keeps.consumed
  have atMost := widened_le v.large'
  have isRead : (uint.nat (v.consumed' + length) : Int) ≤
      kept.consumed + H2.dataLength data padding + widened v.large' := by
    word
  have keeps' (progress : H2.Progress) (notRefusing : ¬ refusing progress) :
      KeepsStream { v with
          progress' := W64 0, ended' := endStream, consumed' := v.consumed' + length, job' := null }
        { kept with
          consumed := kept.consumed + H2.dataLength data padding, progress
          early := H2.dataEarly config.words arrived endStream data } :=
    { keeps with
      consumed := isRead
      consumedSmall := fun is => absurd (show W64 0 = W64 4 from is) (by decide)
      early := fun is => absurd is notRefusing }
  have notRefusing : ¬ refusing (H2.withData config.words e.fields arrived endStream data) := by
    unfold H2.withData
    repeat' split
    all_goals exact id
  -- The step that reads the frame, if that makes `progress` of the request.
  have reads (progress : H2.Progress) (arrival : Option (Nat × Except Refusal Wandler.Request))
      (isProgress : H2.withData config.words e.fields arrived endStream data = progress)
      (isArrival : progress.request.map (kept.stream, ·) = arrival) :
      (uploadsConn config C γ bodies c).own (tcpConn GF c)
          ((withRequest seen kept.stream (.started e.fields arrived)).withServer server) octets
          (H2.without heard kept.stream) ∗
        p ↦ { pv with consumed' := consumed } ∗ hpack.ownDecoder pv.decoder' serial.decoder ∗
        ownNotes pv.dates' pv.log' pv.moved' ⊢
      ownSerial config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c p pv.streams'
        none rest (arrival.toList ++ H2.without heard kept.stream)
          (front ++ { kept with
            consumed := kept.consumed + H2.dataLength data padding, progress
            early := H2.dataEarly config.words arrived endStream data } :: back) ∗
        [∗list] _k ↦ request ∈ arrival.toList,
          (uploadParts C γ bodies).arrival (H2.arrivedEvent (tcpConn GF c) request) := by
    subst isProgress isArrival
    exact ownSerial_piece config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c next'
      receives (same'.keep config c _) after
      (fun _ is => by cases is; exact clear') rfl
  have mono : ∀ (arrival : Option (Nat × Except Refusal Wandler.Request)),
      ∀ request ∈ H2.without heard kept.stream,
        request ∈ arrival.toList ++ H2.without heard kept.stream :=
    fun _ _ mem => List.mem_append_right _ mem
  wp_apply wp_h2Conn_windowOf $$ [$Hp $Hst] as %window ⟨%isWindow, Hp, Hst⟩
  replace isWindow := isWindow same'.largeWindow
  by_cases over : uint.nat window < uint.nat (v.consumed' + length)
  · rw [decide_true_of (by word)]
    wp_auto
    icases reads _ _ rfl rfl $$ [$Hc $Hp $Hdecoder $Hdates] with ⟨Hserial, -⟩
    wp_apply wp_h2Link_takeBack config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c R
      total mu l s conn p reader jobs ended st at' longest _ b
      $$ [$Hlink $Hst $Hbody] as ⟨Hst, Hbody⟩
    wp_apply wp_h2Conn_reset config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c p st
      _ _ (keeps' _ notRefusing) _ (by decide)
      (fun refused => absurd refused (by decide)) (fun none => absurd none (by decide)) pv.streams'
        none rest _ front back
      $$ [$Hinv $Hserial $Hst] as %ok Hafter
    iapply HΦ $$ %ok
    isplitl [Hbody Hhalf Hhalf' Hgot]
    · iapply ownBody_taken config.words C γ (tcpConn GF c) right b.total'
      iframe
    cases ok with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    | true =>
      simp only [↓reduceIte]
      icases Hafter with ⟨Hserial, Hst⟩
      iapply ownServed_put config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c p st
        rest pv.streams' _ front back _
      iframe Hserial Hst
      iapply ownOthers_mono config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c (mono _)
      iexact Hothers
  rw [decide_false_of (by word)]
  wp_auto
  wp_apply wp_string_len as -
  have isMore : (arrived ++ data).length = arrived.length + data.length := List.length_append
  by_cases long : config.words.body < (arrived ++ data).length
  · -- The content is longer than the server allows.
    have isArrived : H2.withData config.words e.fields arrived endStream data =
        .arrived (.error .bodyTooLong) := by
      unfold H2.withData
      rw [readRequest_bodyTooLong right.opens.head long, ite_eq_left long, ite_self]
    icases reads _ (some (kept.stream, .error .bodyTooLong)) isArrived rfl
      $$ [$Hc $Hp $Hdecoder $Hdates] with ⟨Hserial, -⟩
    have isEarly : endStream = false → Refusal.bodyTooLong ≠ .malformed →
        H2.dataEarly config.words arrived endStream data = true := fun notEnded _ => by
      unfold H2.dataEarly
      rw [notEnded, decide_eq_true long]
      rfl
    rw [decide_true_of (by word)]
    unfold bodyTooLong
    wp_auto
    rw [show W64 413 = refusedWith .bodyTooLong by decide, Option.toList_some, List.singleton_append]
    wp_apply wp_h2Link_endBody_refuse config (uploadParts C γ bodies)
      (uploadsConn config C γ bodies c) c R total mu l s conn p reader jobs ended st at' longest b
      { v with ended' := endStream, consumed' := v.consumed' + length }
      { kept with
        consumed := kept.consumed + H2.dataLength data padding
        progress := .arrived (.error .bodyTooLong)
        early := H2.dataEarly config.words arrived endStream data }
      (keeps' _ id) pv.streams' rest (H2.without heard kept.stream) front
      back .bodyTooLong rfl unsent isEarly $$ [$Hinv $Hlink $Hserial $Hst $Hothers $Hbody] as %ok
        ⟨Hbody, Hafter⟩
    iapply HΦ $$ %ok
    iframe Hafter
    iapply ownBody_taken config.words C γ (tcpConn GF c) right b.total'
    iframe
  rw [decide_false_of (by word)]
  wp_auto
  wp_apply wp_string_len as -
  have moreFits : (arrived ++ data).length ≤ config.words.body := Nat.not_lt.1 long
  have isTotal' : uint.nat (b.total' + W64 (data.length : Int)) = (arrived ++ data).length := by word
  wp_join (v := #(b.sized' && decide (uint.nat b.length' < (arrived ++ data).length)))
    at (if: _ then _ else #false) with [body Hbody] as ⟨body, Hbody⟩
  · cases b.sized' with
    | false => wp_auto; iframe; ipureintro; rfl
    | true =>
      wp_auto
      iframe
      ipureintro
      rw [Bool.true_and]
      exact congrArg _ (decide_eq_decide.2 (by word))
  cases past : b.sized' && decide (uint.nat b.length' < (arrived ++ data).length) with
  | true =>
    -- The client sends more than it has said.
    rw [Bool.and_eq_true] at past
    have isPast := of_decide_eq_true past.2
    wp_auto
    cases endStream with
    | true =>
      have isArrived : H2.withData config.words e.fields arrived true data =
          .arrived (.error .malformed) := by
        rw [← right.opens.malformed moreFits past.1 (by omega)]; exact ite_eq_left rfl
      icases reads _ (some (kept.stream, .error .malformed)) isArrived rfl
        $$ [$Hc $Hp $Hdecoder $Hdates] with ⟨Hserial, -⟩
      unfold malformed
      wp_auto
      rw [show W64 400 = refusedWith .malformed by decide, Option.toList_some, List.singleton_append]
      wp_apply wp_h2Link_endBody_refuse config (uploadParts C γ bodies)
        (uploadsConn config C γ bodies c) c R total mu l s conn p reader jobs ended st at' longest _
        { v with ended' := true, consumed' := v.consumed' + length }
        { kept with
          consumed := kept.consumed + H2.dataLength data padding
          progress := .arrived (.error .malformed)
          early := H2.dataEarly config.words arrived true data }
        (keeps' _ id) pv.streams' rest (H2.without heard kept.stream) front
        back .malformed rfl unsent (fun _ isError => absurd rfl isError) $$
          [$Hinv $Hlink $Hserial $Hst $Hothers $Hbody]
        as %ok ⟨Hbody, Hafter⟩
      iapply HΦ $$ %ok
      iframe Hafter
      iapply ownBody_taken config.words C γ (tcpConn GF c) right
      iframe
    | false =>
      wp_auto
      icases reads _ _ rfl rfl $$ [$Hc $Hp $Hdecoder $Hdates] with ⟨Hserial, -⟩
      wp_apply wp_h2Link_takeBack config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c
        R total mu l s conn p reader jobs ended st at' longest _ _
        $$ [$Hlink $Hst $Hbody] as ⟨Hst, Hbody⟩
      wp_apply wp_h2Conn_reset config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c p
        st _ _ (keeps' _ notRefusing) _ (by decide)
        (fun refused => absurd refused (by decide)) (fun none => absurd none (by decide)) pv.streams'
          none rest _ front back
        $$ [$Hinv $Hserial $Hst] as %ok Hafter
      iapply HΦ $$ %ok
      isplitl [Hbody Hhalf Hhalf' Hgot]
      · iapply ownBody_taken config.words C γ (tcpConn GF c) right
        iframe
      cases ok with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
      | true =>
        simp only [↓reduceIte]
        icases Hafter with ⟨Hserial, Hst⟩
        iapply ownServed_put config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c p st
          rest pv.streams' _ front back _
        iframe Hserial Hst
        iapply ownOthers_mono config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c
          (mono _)
        iexact Hothers
  | false =>
  have isNow : arrived ++ data = got ++ (content ++ data) := by
    rw [right.taken (by rw [isOpen]; decide), List.append_assoc]
  have contentFits : content.length + data.length < 2 ^ 64 := by
    have isSum := congrArg List.length isNow
    simp only [List.length_append] at isSum moreFits
    have : config.words.body < 2 ^ 64 := by rw [isMaxBody]; word
    omega
  have notPast : b.sized' = true → (arrived ++ data).length ≤ uint.nat b.length' := by
    intro isSized
    rw [isSized, Bool.true_and] at past
    exact Nat.not_lt.1 (of_decide_eq_false past)
  wp_auto
  wp_apply wp_h2Body_add at' _ content data contentFits
    $$ [$Hbody $Hcontent] as %parts' %held' ⟨Hbody, Hcontent⟩
  have isPrefix : got <+: arrived ++ data := isNow ▸ List.prefix_append _ _
  -- The stream, when its handler has the request again.
  have active : KeepsStream { v with ended' := endStream, consumed' := v.consumed' + length }
      { kept with
        consumed := kept.consumed + H2.dataLength data padding
        progress := .handling (e.standIn at')
        early := H2.dataEarly config.words arrived endStream data } :=
    { keeps with
      consumed := isRead
      consumedSmall := fun _ => Nat.le_trans (Nat.not_lt.1 over) isWindow
      early := nofun }
  cases endStream with
  | true =>
    wp_auto
    wp_apply wp_h2Body_verdict $$ Hbody as Hbody
    by_cases isLess : b.sized' = true ∧ b.total' + W64 (data.length : Int) ≠ b.length'
    · -- The client has said that there is more.
      have isArrived : H2.withData config.words e.fields arrived true data =
          .arrived (.error .malformed) := by
        rw [← right.opens.malformed moreFits isLess.1 (by have := isLess.2; word)]; exact ite_eq_left
          rfl
      icases reads _ (some (kept.stream, .error .malformed)) isArrived rfl
        $$ [$Hc $Hp $Hdecoder $Hdates] with ⟨Hserial, -⟩
      rw [verdictOf_less (by exact isLess),
        show W64 400 = refusedWith .malformed by decide, Option.toList_some, List.singleton_append]
      wp_apply wp_h2Link_endBody_refuse config (uploadParts C γ bodies)
        (uploadsConn config C γ bodies c) c R total mu l s conn p reader jobs ended st at' longest _
        { v with ended' := true, consumed' := v.consumed' + length }
        { kept with
          consumed := kept.consumed + H2.dataLength data padding
          progress := .arrived (.error .malformed)
          early := H2.dataEarly config.words arrived true data }
        (keeps' _ id) pv.streams' rest (H2.without heard kept.stream) front
        back .malformed rfl unsent (fun _ isError => absurd rfl isError) $$
          [$Hinv $Hlink $Hserial $Hst $Hothers $Hbody]
        as %ok ⟨Hbody, Hafter⟩
      iapply HΦ $$ %ok
      iframe Hafter
      iapply ownBody_taken config.words C γ (tcpConn GF c) right
      iframe
    -- The whole request has arrived.
    have isLength : b.sized' = true → (arrived ++ data).length = uint.nat b.length' := by
      intro isSized
      have : b.total' + W64 (data.length : Int) = b.length' := by
        by_cases same : b.total' + W64 (data.length : Int) = b.length'
        · exact same
        · exact absurd ⟨isSized, same⟩ isLess
      rw [← this, isTotal']
    have isArrived : H2.withData config.words e.fields arrived true data =
        .arrived (.ok (e.far (arrived ++ data))) :=
      (ite_eq_left rfl).trans (congrArg _ (right.opens.whole moreFits isLength))
    icases reads _ (some (kept.stream, .ok (e.far (arrived ++ data)))) isArrived rfl
      $$ [$Hc $Hp $Hdecoder $Hdates] with ⟨Hserial, Hgiven⟩
    rw [verdictOf_whole (by exact isLess), Option.toList_some, List.singleton_append]
    icases BigSepL.bigSepL_singleton.1 $$ Hgiven with Hgiven
    imod arriving_complete config C γ bodies c (at' := at') (e := e) (before := arrived) data
      (kept := { kept with
        consumed := kept.consumed + H2.dataLength data padding
        progress := .arrived (.ok (e.far (arrived ++ data)))
        early := H2.dataEarly config.words arrived true data }) rfl isStream
      $$ [$Hserial $Hgiven $Hentry $Hhalf $Hhalf'] with ⟨Hserial, Hhalf, #Hwhole⟩
    wp_apply wp_h2Link_endBody_complete config (uploadParts C γ bodies)
      (uploadsConn config C γ bodies c) c R total mu l s conn p reader jobs ended st at' longest _
      $$ [$Hlink $Hbody] as Hbody
    iapply HΦ $$ %true
    isplitl [Hbody Hcontent Hhalf Hgot]
    · iapply ownBody_whole config.words C γ (tcpConn GF c) (at' := at') (e := e)
        (v := { b with state' := W64 2, total' := b.total' + W64 (data.length : Int), parts', held' })
        (arrived := arrived ++ data) (got := got) (content := content ++ data)
        { right with
          cut := fun is => absurd (show W64 2 = W64 1 from is) (by decide)
          total := fun _ => isTotal'
          fits := moreFits
          state := .inr (.inr rfl)
          arriving := fun is => absurd (show W64 2 = W64 0 from is) (by decide)
          complete := fun _ => rfl
          taken := fun _ => isNow
          prefix' := isPrefix } rfl
      iframe Hbody Hcontent Hhalf Hgot Hwhole
    simp only [↓reduceIte]
    iapply ownServed_put config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c p st
      rest pv.streams' _ front back _
    iframe Hserial
    isplitl [Hst Hturn]
    · iapply ownKept_intro config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c active
      iframe Hst
      unfold ownProgress
      dsimp only
      iframe Hturn
      isplitr
      · ipureintro; exact ⟨isActive, unsent, by simp, noRest⟩
      · iexists share; iexact Hhanded
    · iapply ownOthers_mono config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c (fun _ mem => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem))
      iexact Hothers
  | false =>
    wp_auto
    icases HisMoved with ⟨%moved, #moved, #HisMoved⟩
    wp_auto
    wp_apply sync.Cond.wp_Broadcast $$ HisMoved
    have isGoing : H2.withData config.words e.fields arrived false data =
        .receiving e.fields (arrived ++ data) := by
      unfold H2.withData
      rw [ite_eq_right (by decide), ite_eq_right long]
    icases reads _ none isGoing rfl $$ [$Hc $Hp $Hdecoder $Hdates] with ⟨Hserial, -⟩
    rw [Option.toList_none, List.nil_append]
    imod uploadHalf_more e false arrived data $$ Hhalf Hhalf' with ⟨Hhalf, Hhalf', -⟩
    ihave Hserial := arriving_hand config C γ bodies c (at' := at') (e := e)
      (arrived := arrived ++ data)
      (kept := { kept with
        consumed := kept.consumed + H2.dataLength data padding
        progress := .receiving e.fields (arrived ++ data)
        early := H2.dataEarly config.words arrived false data }) rfl isStream
      (right.opens.begins (arrived ++ data)) $$ [$Hserial $Hentry $Hhalf']
    wp_apply wp_h2Link_giveBack config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c R
      total mu l s conn p reader jobs ended st at' longest _ (content ++ data)
      { kept with
        consumed := kept.consumed + H2.dataLength data padding
        progress := .handling (e.standIn at')
        early := H2.dataEarly config.words arrived false data } trivial pv.streams' none rest
          _ front back
      $$ [$Hinv $Hlink $Hserial Hst Hturn Hothers $Hbody $Hcontent] as %ok ⟨Hbody, Hcontent, Hafter⟩
    · isplitl [Hst Hturn]
      · iapply ownKept_intro config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c active
        iframe Hst
        unfold ownProgress
        dsimp only
        iframe Hturn
        isplitr
        · ipureintro; exact ⟨isActive, unsent, by simp, noRest⟩
        · iexists share; iexact Hhanded
      · iapply ownOthers_mono config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c
          (fun message mem =>
            List.mem_cons_of_mem _ (H2.mem_without.2 ⟨mem, (H2.mem_without.1 mem).2⟩))
        iexact Hothers
    iapply HΦ $$ %ok
    isplitl [Hbody Hcontent Hhalf Hgot]
    · iapply ownBody_arriving config.words C γ (tcpConn GF c) (at' := at') (e := e)
        (v := { b with total' := b.total' + W64 (data.length : Int), parts', held' })
        (arrived := arrived ++ data) (got := got) (content := content ++ data)
        { right with
          cut := fun is => absurd (isOpen.symm.trans is) (by decide)
          total := fun _ => isTotal'
          fits := moreFits
          taken := fun _ => isNow
          prefix' := isPrefix } isOpen
      iframe
    cases ok with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    | true =>
      simp only [↓reduceIte]
      icases Hafter with ⟨%after, Hserial, Hst, Hothers⟩
      iapply ownServed_put config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c p st
        rest pv.streams' _ front back after
      iframe Hserial Hst Hothers

/-- What the trailers `trailer` make of a request of which `arrived` has arrived: the server refuses
  it, or
all of it has arrived. -/
theorem trailers_make (kept : H2.Kept) {e : UploadEntry} {b : h2Body} {arrived got content : Bytes}
    (right : BodyIs config.words e b false arrived got content) (isOpen : b.state' = W64 0)
    (endStream : Bool) (trailer : List Wandler.Field) :
    (∃ why, H2.withSection config.words e.fields arrived endStream trailer = .arrived (.error why) ∧
      (if endStream = false then W64 400
        else if decide (config.words.head < Hpack.listSize trailer) then W64 431
        else if H2.IsTrailerSection trailer then verdictOf b else W64 400) = refusedWith why ∧
      (endStream = false → why ≠ .malformed → kept.early = true)) ∨
    (endStream = true ∧
      H2.withSection config.words e.fields arrived true trailer = .arrived (.ok (e.far arrived)) ∧
      (if endStream = false then W64 400
        else if decide (config.words.head < Hpack.listSize trailer) then W64 431
        else if H2.IsTrailerSection trailer then verdictOf b else W64 400) = W64 2) := by
  have isTotal := right.total (by rw [isOpen]; decide)
  cases endStream with
  | false =>
    exact .inl ⟨.malformed, ite_eq_right (by decide), by rw [ite_eq_left rfl]; decide,
      fun _ isError => absurd rfl isError⟩
  | true =>
  rw [ite_eq_right (by decide), show H2.withSection config.words e.fields arrived true trailer =
    .arrived (H2.withTrailer config.words trailer (H2.readRequest config.words e.fields arrived)) from
      ite_eq_left rfl]
  unfold H2.withTrailer
  by_cases tooLong : config.words.head < Hpack.listSize trailer
  · rw [decide_true_of tooLong, ite_eq_left tooLong, ite_eq_left rfl]
    exact .inl ⟨.headTooLong, rfl, by decide, nofun⟩
  rw [decide_false_of tooLong, ite_eq_right tooLong, ite_eq_right (show ¬ false = true by decide)]
  by_cases isTrailer : H2.IsTrailerSection trailer
  case neg =>
    rw [ite_eq_right isTrailer, ite_eq_right isTrailer]
    exact .inl ⟨.malformed, rfl, by decide, nofun⟩
  rw [ite_eq_left isTrailer, ite_eq_left isTrailer]
  by_cases isLess : b.sized' = true ∧ b.total' ≠ b.length'
  · rw [verdictOf_less isLess,
      right.opens.malformed right.fits isLess.1 (by have := isLess.2; word)]
    exact .inl ⟨.malformed, rfl, by decide, nofun⟩
  · rw [verdictOf_whole isLess, right.opens.whole right.fits (fun isSized => by
      by_cases same : b.total' = b.length'
      · rw [← same, isTotal]
      · exact absurd ⟨isSized, same⟩ isLess)]
    exact .inr ⟨rfl, rfl, rfl⟩

/-- `receiveBody` reads the trailers. -/
theorem wp_h2Link_receiveTrailers (mu : internal.sync.LockNames)
    (l s conn p reader jobs ended st at' : Loc) (longest maxBlock : Nat) (v : h2Stream) (b : h2Body)
    (kept : H2.Kept) (e : UploadEntry) (arrived got content : Bytes) (share : Qp)
    (streams settings : GoSlice) (endStream : Bool) (block : Bytes)
    {seen : H2.Reading H2.hpack.Table} {octets rest : Bytes}
    (heard : List (Nat × Except Refusal Wandler.Request))
    (facts : Arrives config heard v kept e at' b arrived got content)
    (next : H2.nextStep maxBlock seen.receiving octets =
      .piece (.block kept.stream endStream block) rest)
    {serial : H2.Serial H2.hpack.Table} (agrees : serial.Agrees seen.state)
    (started : serial.started = true) {front back : List H2.Kept}
    (isAt : serial.streams = front ++ kept :: back) :
    {{ (uploadsConn config C γ bodies c).inv ∗
        isLink config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c R total mu l s conn p
          reader jobs ended longest ∗
        isUploadBody bodies at' e ∗ isHanded v.job' share (e.standIn at') ∗ ownTurn v.job' .whole ∗
        (uploadsConn config C γ bodies c).own (tcpConn GF c) seen octets heard ∗
        ownConn config c p streams serial ∗ st ↦ v ∗
        ownOthers config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c heard streams st
          front back ∗
        at' ↦ b ∗ ownContent b.parts' b.held' content ∗
        uploadHalf e false arrived ∗ ghostVar e.got (1 : Qp).half got }}
      (App (App (App (Val (l @!! go.GoType.PointerType h2Link.ty @!! go!"receiveBody"))
        (Val #((h2.pieceFrame (.block kept.stream endStream block)).toGo settings))) (Val #st))
        (Val #at'))
    {{ (ok : Bool), RET #ok; ownBody config.words C γ (tcpConn GF c) at' e ∗
        if ok then ownServed config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c p rest
        else True }} := by
  wp_start as ⟨#Hinv, #Hlink, #Hentry, #Hhanded, Hturn, Hc, Hp, Hst, Hothers, Hbody, Hcontent,
    Hhalf, Hgot⟩
  ihave #Hfields :
    (isLink config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c R total mu
      l s conn p reader jobs ended longest : IProp GF) $$ []
  · iexact Hlink
  iunfold isLink at Hfields
  iNamed Hfields
  obtain ⟨keeps, isActive, isHandling, unsent, mem, noRest, isOpen, right⟩ := facts
  iunfold ownConn at Hp
  icases Hp with ⟨%pv, Hp, %same, Hdecoder, Hdates⟩
  obtain rfl := same.streams
  have distinct := others_of_nodup (by have := agrees.nodup; rwa [isAt] at this)
  have isMaxHead : config.words.head = uint.nat pv.maxHead' := by rw [same.maxHead]; rfl
  have isFrame : (h2.pieceFrame (.block kept.stream endStream block)).toGo settings =
    (⟨W64 1, W64 (kept.stream : Int), endStream, true, false, block, W64 0, slice.nil, W64 0, W64 0,
      W64 0⟩ : h2.Frame) := rfl
  rw [isFrame]
  wp_auto
  wp_apply hpack.wp_Decoder_Decode pv.decoder' serial.decoder block pv.maxHead' $$ Hdecoder
    as %section' %long %ok Hdecoded
  cases ok with
  | false =>
    wp_auto
    wp_apply wp_h2Conn_goaway config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c p
      pv same.number _ (by decide) seen octets heard serial agrees
      same.last $$ [$Hinv $Hc $Hp]
    iapply HΦ $$ %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    isplitl
    · iapply ownBody_arriving config.words C γ (tcpConn GF c) right isOpen
      iframe
    · itrivial
  | true =>
  simp only [↓reduceIte]
  icases Hdecoded with ⟨%fields, %decoder, Hdecoder, Hsection, %isBlock, %isLong⟩
  rw [← isMaxHead] at isLong
  wp_auto
  wp_apply wp_trailersVerdict endStream long section' fields at' b $$ [$Hsection $Hbody] as Hbody
  rw [isLong]
  -- The server has the request itself while it reads the frame.
  icases arriving_takeBack config C γ bodies c agrees isAt isHandling mem $$ [$Hc $Hentry $Hhalf]
    with ⟨%taken, Hc, Hhalf, Hhalf'⟩
  obtain ⟨isStream, begins, agrees'⟩ := taken
  ihave Hothers := ownOthers_forget config (uploadParts C γ bodies) (uploadsConn config C γ bodies c)
    c kept.stream pv.streams' st front back distinct $$ Hothers
  rw [show (heard.filter fun message => message.1 ≠ kept.stream) = H2.without heard kept.stream from
    rfl]
  have clear := clear_without (withRequest seen kept.stream (.started e.fields arrived)) heard
    kept.stream
  have next' : H2.nextStep maxBlock
      (withRequest seen kept.stream (.started e.fields arrived)).receiving octets =
    .piece (.block kept.stream endStream block) rest := next
  obtain ⟨client, receives, after⟩ := agrees'.section (limits := config.words)
    (serial := serial.keep (front ++ { kept with progress := .receiving e.fields arrived } :: back))
    H2.hpack_unique (by exact started) rfl rfl endStream isBlock
  have same' : Keeps config c pv pv.streams' { serial with decoder } := { same with }
  -- The step that reads the frame, if that makes `progress` of the request.
  have reads (request : Except Refusal Wandler.Request)
      (isRequest : H2.withSection config.words e.fields arrived endStream fields = .arrived request) :
      (uploadsConn config C γ bodies c).own (tcpConn GF c)
          (withRequest seen kept.stream (.started e.fields arrived)) octets
          (H2.without heard kept.stream) ∗
        p ↦ pv ∗ hpack.ownDecoder pv.decoder' decoder ∗
        ownNotes pv.dates' pv.log' pv.moved' ⊢
      ownSerial config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c p pv.streams'
        none rest
          ((kept.stream, request) :: H2.without heard kept.stream)
          (front ++ { kept with progress := .arrived request } :: back) ∗
        (uploadParts C γ bodies).arrival (H2.arrivedEvent (tcpConn GF c) (kept.stream, request)) := by
    rw [isRequest] at receives after
    refine (ownSerial_piece config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c
      (arrived := some (kept.stream, request)) next' receives
      (same'.keep config c _) after (fun _ is => by cases is; exact clear) rfl).trans ?_
    rw [Option.toList_some, List.singleton_append]
    exact sep_mono_right BigSepL.bigSepL_singleton.1
  rcases trailers_make config kept right isOpen endStream fields with
    ⟨why, isRefused, isVerdict, flags⟩ |
    ⟨rfl, isWhole, isVerdict⟩
  · rw [isVerdict]
    icases reads (.error why) isRefused $$ [$Hc $Hp $Hdecoder $Hdates] with ⟨Hserial, -⟩
    wp_apply wp_h2Link_endBody_refuse config (uploadParts C γ bodies)
      (uploadsConn config C γ bodies c) c R total mu l s conn p reader jobs ended st at' longest b
      { v with ended' := endStream } { kept with progress := .arrived (.error why) }
      { keeps with
        consumedSmall := fun is => absurd (show W64 0 = W64 4 from is) (by decide)
        early := nofun }
      pv.streams' rest (H2.without heard kept.stream) front back why rfl unsent flags
      $$ [$Hinv $Hlink $Hserial $Hst $Hothers $Hbody] as %ok ⟨Hbody, Hafter⟩
    iapply HΦ $$ %ok
    iframe Hafter
    iapply ownBody_taken config.words C γ (tcpConn GF c) right b.total'
    iframe
  rw [isVerdict]
  icases reads (.ok (e.far arrived)) isWhole $$ [$Hc $Hp $Hdecoder $Hdates] with ⟨Hserial, Hgiven⟩
  have isSame : arrived ++ [] = arrived := List.append_nil _
  have complete := arriving_complete config C γ bodies c (at' := at') (e := e) (before := arrived) []
    (p := p) (streams := pv.streams') (receiving := none) (octets := rest) (heard := heard)
    (front := front) (back := back)
    (kept := { kept with progress := .arrived (.ok (e.far arrived)) }) (by rw [isSame]) isStream
  rw [isSame] at complete
  imod complete $$ [$Hserial $Hgiven $Hentry $Hhalf $Hhalf'] with ⟨Hserial, Hhalf, #Hwhole⟩
  wp_apply wp_h2Link_endBody_complete config (uploadParts C γ bodies)
    (uploadsConn config C γ bodies c) c R total mu l s conn p reader jobs ended st at' longest b
    $$ [$Hlink $Hbody] as Hbody
  iapply HΦ $$ %true
  isplitl [Hbody Hcontent Hhalf Hgot]
  · iapply ownBody_whole config.words C γ (tcpConn GF c) (at' := at') (e := e)
      (v := { b with state' := W64 2 }) (arrived := arrived) (got := got) (content := content)
      { right with
        total := fun _ => right.total (by rw [isOpen]; decide)
        state := .inr (.inr rfl)
        arriving := fun is => absurd (show W64 2 = W64 0 from is) (by decide)
        complete := fun _ => rfl
        taken := fun _ => right.taken (by rw [isOpen]; decide)
        cut := fun is => absurd (show W64 2 = W64 1 from is) (by decide) } rfl
    iframe Hbody Hcontent Hhalf Hgot Hwhole
  simp only [↓reduceIte]
  iapply ownServed_put config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c p st rest
    pv.streams' _ front back _
  iframe Hserial
  isplitl [Hst Hturn]
  · iapply ownKept_intro config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c
      (v := { v with ended' := true })
      (kept := { kept with progress := .handling (e.standIn at') }) { keeps with early := nofun }
    iframe Hst
    unfold ownProgress
    dsimp only
    iframe Hturn
    isplitr
    · ipureintro; exact ⟨isActive, unsent, by simp, noRest⟩
    · iexists share; iexact Hhanded
  · iapply ownOthers_mono config (uploadParts C γ bodies) (uploadsConn config C γ bodies c) c (fun _ mem => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem))
    iexact Hothers

end github_com.iasakura.wandler

end proof

end Perennial
