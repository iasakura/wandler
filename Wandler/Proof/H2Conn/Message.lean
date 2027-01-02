/-
The methods of `h2Conn` (`h2conn.go`) for the frames that carry a request: HEADERS and DATA. Each
reads one frame. If the frame completes a request, the server calls the handler and sends the
response, as much of it as the client allows. Then what the program keeps is right again
(`ownServed`). If a method returns false, a write has failed or the server has ended the connection,
and the caller closes it.
-/
module

public import Wandler.Proof.H2Conn.Receive
public import Wandler.Proof.H2Message.Expect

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

/-! ## Streams whose request the server does not wait for -/

/-- `progress` is not `receiving` on a stream whose request the server does not wait for. -/
theorem ownProgress_past (heard : List (Nat × Except Refusal Wandler.Request)) (v : h2Stream)
    (kept : H2.Kept) (progress : H2.Progress) (past : progress.Past) :
    ownProgress config C W c heard v kept progress ⊢ ⌜v.progress' ≠ W64 0⌝ := by
  unfold ownProgress
  cases progress with
  | receiving fields content => exact absurd past id
  | arrived request => exact absurd past id
  | handling request =>
    iintro ⟨%right, -⟩
    ipureintro
    rw [right.1]; decide
  | streaming request soFar rest =>
    iintro ⟨%right, -⟩
    ipureintro
    rw [right.1]; decide
  | sending request response rest =>
    iintro ⟨%right, -⟩
    ipureintro
    rw [right.1]; decide
  | answered => iintro H; iexfalso; iexact H
  | discarding =>
    iintro %right
    ipureintro
    rw [right]; split <;> decide

/-- The client ends a stream on which the server is sending. -/
theorem ownProgress_ended (heard : List (Nat × Except Refusal Wandler.Request)) (v : h2Stream)
    (kept : H2.Kept) (progress : H2.Progress) (ended' : Bool) (past : progress.Past)
    (opened : v.ended' = false) (more : v.progress' ≠ W64 2) :
    ownProgress config C W c heard v kept progress ⊢
      ownProgress config C W c heard { v with ended' } kept progress := by
  unfold ownProgress
  cases progress with
  | receiving fields content => exact absurd past id
  | arrived request => exact absurd past id
  | handling request => exact BIBase.Entails.rfl
  | streaming request soFar rest => exact BIBase.Entails.rfl
  | sending request response rest => exact BIBase.Entails.rfl
  | answered => exact BIBase.Entails.rfl
  | discarding =>
    iintro %right
    rw [opened] at right
    exact absurd right more

omit [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] go_gctx in
/-- The server waits for the request of a stream, has it, or does not wait for it. -/
theorem progress_cases (progress : H2.Progress) :
    (∃ fields content, progress = .receiving fields content) ∨
      (∃ request, progress = .arrived request) ∨ progress.Past := by
  cases progress with
  | receiving fields content => exact .inl ⟨fields, content, rfl⟩
  | arrived request => exact .inr (.inl ⟨request, rfl⟩)
  | handling => exact .inr (.inr trivial)
  | streaming => exact .inr (.inr trivial)
  | sending => exact .inr (.inr trivial)
  | answered => exact .inr (.inr trivial)
  | discarding => exact .inr (.inr trivial)

/-- `ignore` reads a header section or content on a stream whose request the server does not wait
for. -/
theorem wp_h2Conn_ignore (p st : Loc) (streams : GoSlice) (endStream : Bool) (octets : Bytes)
    (heard : List (Nat × Except Refusal Wandler.Request)) (front back : List H2.Kept)
    (kept : H2.Kept) (past : kept.progress.Past) :
    {{ W.inv ∗
        ownSerial config C W c p streams none octets heard (front ++ kept :: back) ∗
        ownKept config C W c heard st kept ∗ ownOthers config C W c heard streams st front back }}
      (App (App (Val (p @!! go.GoType.PointerType h2Conn.ty @!! go!"ignore")) (Val #st))
        (Val #endStream))
    {{ (ok : Bool), RET #ok; if ok then ownServed config C W c p octets else True }} := by
  wp_start as ⟨#Hinv, Hserial, Hst, Hothers⟩
  iunfold ownKept at Hst
  icases Hst with ⟨%v, Hst, %keeps, Hmessage⟩
  unfold discarding
  wp_auto
  cases isEnded : v.ended' with
  | true =>
    wp_auto
    wp_apply wp_h2Conn_reset config C W c p st v kept keeps _ (by decide)
      (fun refused => absurd refused (by decide)) (fun none => absurd none (by decide)) streams
      none octets heard front back $$ [$Hinv $Hserial $Hst] as %ok Hafter
    iapply HΦ
    cases ok with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    | true =>
      simp only [↓reduceIte]
      icases Hafter with ⟨Hserial, Hst⟩
      iapply ownServed_put config C W c p st octets streams heard front back _
      iframe
  | false =>
    wp_auto
    by_cases isDiscarding : v.progress' = W64 2
    · rw [decide_true_of isDiscarding]
      ihave %same := ownProgress_discarding config C W c heard v kept kept.progress isDiscarding
        $$ Hmessage
      wp_auto
      wp_apply wp_h2Conn_drop config C W c p st { v with ended' := endStream } kept
        { keeps with early := fun answers _ => keeps.early answers isEnded }
        streams none octets heard _ $$ [$Hserial $Hst] as ⟨Hserial, Hst⟩
      rw [show ({ kept with progress := .discarding } : H2.Kept) = kept by rw [← same]]
      iapply HΦ $$ %true
      simp only [↓reduceIte]
      iapply ownServed_put config C W c p st octets streams heard front back kept
      iframe
    · rw [decide_false_of isDiscarding]
      wp_auto
      iapply HΦ $$ %true
      simp only [↓reduceIte]
      iapply ownServed_put config C W c p st octets streams heard front back kept
      iframe Hserial Hothers
      iapply ownKept_intro config C W c (v := { v with ended' := endStream })
        { keeps with early := fun answers _ => keeps.early answers isEnded }
      iframe Hst
      iapply ownProgress_ended config C W c heard v kept kept.progress endStream past isEnded
        isDiscarding $$ Hmessage

omit [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] go_gctx in
theorem readRequest_bodyTooLong {limits : Limits} {fields : List Wandler.Field} {content : Bytes}
    (fits : Hpack.listSize fields ≤ limits.head) (long : limits.body < content.length) :
    H2.readRequest limits fields content = .error .bodyTooLong := by
  unfold H2.readRequest
  rw [ite_eq_right (Nat.not_lt.2 fits), ite_eq_left long]

/-! ## Messages that have arrived -/

/-- `refuse`, for a message that has just arrived on a stream that the server keeps. -/
theorem wp_h2Conn_refuse_arrived (p st : Loc) (v : h2Stream) (kept : H2.Kept)
    (keeps : KeepsStream v kept) (streams : GoSlice) (octets : Bytes)
    (heard : List (Nat × Except Refusal Wandler.Request)) (front back : List H2.Kept)
    (why : Refusal) (isArrived : kept.progress = .arrived (.error why)) (unsent : kept.sent = 0)
    (flags : v.ended' = false → why ≠ .malformed → kept.early = true) :
    {{ W.inv ∗
        ownSerial config C W c p streams none octets ((kept.stream, .error why) :: heard)
          (front ++ kept :: back) ∗
        st ↦ v ∗ ownOthers config C W c heard streams st front back }}
      (App (App (Val (p @!! go.GoType.PointerType h2Conn.ty @!! go!"refuse")) (Val #st))
        (Val #(refusedWith why)))
    {{ (ok : Bool), RET #ok; if ok then ownServed config C W c p octets else True }} := by
  iintro %Φ ⟨#Hinv, Hserial, Hst, Hothers⟩ HΦ
  wp_apply wp_h2Conn_refuse config C W c p st v kept keeps streams none octets
    ((kept.stream, .error why) :: heard) front back why isArrived unsent (by simp) flags
    $$ [$Hinv $Hserial $Hst] as %ok Hafter
  iapply HΦ
  cases ok with
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
  | true =>
    simp only [↓reduceIte]
    icases Hafter with ⟨%after, Hserial, Hst⟩
    iapply ownServed_put config C W c p st octets streams _ front back after
    iframe Hserial Hst
    iapply ownOthers_mono config C W c (fun _ mem => List.mem_cons_of_mem _ mem)
    iexact Hothers

/-- `answer`, for a message that has just arrived on a stream that the server keeps. -/
theorem wp_h2Conn_answer_arrived (R : Qp → IProp GF) [Fractional R] (q : Qp) (h : GoInterfaceOk)
    (p st l jobs : Loc)
    (v : h2Stream) (kept : H2.Kept) (keeps : KeepsStream v kept) (streams : GoSlice)
    (octets : Bytes) (heard : List (Nat × Except Refusal Wandler.Request))
    (front back : List H2.Kept) (fields : List Wandler.Field) (content : Bytes)
    (isArrived : kept.progress = .arrived (H2.readRequest config.words fields content))
    (unsent : kept.sent = 0) (few : uint.nat v.consumed' ≤ 65535 + widened v.large')
    (notLong : Hpack.listSize fields ≤ config.words.head) (ended : v.ended' = true) :
    {{ W.inv ∗ isHandle R C W.parts c h l ∗
        structFieldRef h2Link go!"jobs" l ↦□ jobs ∗
        ownSerial config C W c p streams none octets
          ((kept.stream, H2.readRequest config.words fields content) :: heard)
          (front ++ kept :: back) ∗
        st ↦ v ∗ v.fields' ↦* fields.map Wandler.Field.toHpack ∗ v.content' ↦* content ∗
        C.arrival (H2.arrivedEvent (tcpConn GF c)
          (kept.stream, H2.readRequest config.words fields content)) ∗ ownJobs W.body R q jobs ∗
        ownOthers config C W c heard streams st front back }}
      (App (App (App (Val (p @!! go.GoType.PointerType h2Conn.ty @!! go!"answer")) (Val #st))
        (Val #l)) (Val #(interface.ok h)))
    {{ (ok : Bool), RET #ok; ownJobs W.body R q jobs ∗
        if ok then ownServed config C W c p octets else True }} := by
  iintro %Φ ⟨#Hinv, #Hhandler, #Hjobs, Hserial, Hst, Hfields, Hcontent, Hgiven, HR, Hothers⟩ HΦ
  wp_apply wp_h2Conn_answer config C W c R q h p st l jobs v kept keeps streams none octets
    ((kept.stream, H2.readRequest config.words fields content) :: heard) front back fields content
    isArrived unsent few notLong (by simp) ended
    $$ [$Hinv $Hhandler $Hjobs $Hserial $Hst $Hfields $Hcontent $Hgiven $HR] as %ok ⟨HR, Hafter⟩
  iapply HΦ
  iframe HR
  cases ok with
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
  | true =>
    simp only [↓reduceIte]
    icases Hafter with ⟨%after, Hserial, Hst⟩
    iapply ownServed_put config C W c p st octets streams _ front back after
    iframe Hserial Hst
    iapply ownOthers_mono config C W c (fun _ mem => List.mem_cons_of_mem _ mem)
    iexact Hothers

/-! ## DATA -/

/-- `consume` counts the octets of a frame that is being read, for the window of the connection. In this
proof the server lets the client send the octets of the frame again before the step that reads the frame,
so what it keeps is behind by them. -/
theorem wp_h2Conn_consume (p : Loc) (pv : h2Conn) (streams : GoSlice) (length : w64) (read : Nat)
    (isLength : uint.nat length = read) (few : read ≤ 16384) {seen : H2.Reading H2.hpack.Table} (octets : Bytes)
    (heard : List (Nat × Except Refusal Wandler.Request)) (stream : Nat)
    (clear : W.Clear seen heard stream) {serial : H2.Serial H2.hpack.Table}
    (agrees : serial.Agrees seen.state) (same : Keeps config c pv streams serial) :
    {{ W.inv ∗ W.own (tcpConn GF c) seen octets heard ∗ p ↦ pv }}
      (App (Val (p @!! go.GoType.PointerType h2Conn.ty @!! go!"consume")) (Val #length))
    {{ (ok : Bool), RET #ok;
        if ok then ∃ (consumed : w64) (server : H2.ServerSide H2.hpack.Table),
          ⌜{ serial with consumed := (uint.nat consumed : Int) - (2 ^ 30 - 65535) - read }.Agrees
              { seen.state with server } ∧ W.Clear (seen.withServer server) heard stream ∧
            Keeps config c { pv with consumed' := consumed } streams
              (H2.Serial.reads
                { serial with consumed := (uint.nat consumed : Int) - (2 ^ 30 - 65535) - read }
                read)⌝ ∗
          p ↦ { pv with consumed' := consumed } ∗
          W.own (tcpConn GF c) (seen.withServer server) octets heard
        else True }} := by
  wp_start as ⟨#Hinv, Hc, Hp⟩
  have isConsumed := same.consumed
  have consumedSmall := same.consumedSmall
  unfold refillAfter
  wp_auto
  have keeps (consumed : w64) (small : uint.nat consumed < 2 ^ 20) :
      Keeps config c { pv with consumed' := consumed } streams
        (H2.Serial.reads { serial with consumed := (uint.nat consumed : Int) - (2 ^ 30 - 65535) - read }
          read) :=
    { same with
      consumed := by dsimp only [H2.Serial.reads]; omega
      consumedSmall := small }
  by_cases more : 2 ^ 20 ≤ uint.nat (pv.consumed' + length)
  · rw [decide_false_of (by word)]
    wp_auto
    obtain ⟨server, maySend, granted⟩ := agrees.sendWindow
      (increment := uint.nat (pv.consumed' + length)) (rest := 0 - (2 ^ 30 - 65535) - read)
      ⟨by omega, by word⟩ (by word) (by omega)
    wp_apply wp_h2Conn_grant config C W c p (W64 0) _ (by decide) ⟨by omega, by word⟩ _
      (by exact same.number) seen octets heard server maySend $$ [$Hinv $Hc $Hp]
      as %ok ⟨Hp, Hc⟩
    iapply HΦ
    cases ok with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    | true =>
      simp only [↓reduceIte]
      iexists W64 0, server
      iframe
      ipureintro
      refine ⟨?_, W.clearServer maySend clear, keeps _ (by decide)⟩
      exact granted
  · rw [decide_true_of (by word)]
    wp_auto
    iapply HΦ $$ %true
    simp only [↓reduceIte]
    iexists _, seen.state.server
    iframe
    ipureintro
    refine ⟨agrees.others (stream := 0) rfl ?_ agrees.ne_zero
      (H2.elsewhere_server (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => id), clear,
      keeps _ (by omega)⟩
    exact
      { agrees.toAgreesWithout with
        window := agrees.window
        granted := by
          have granted := agrees.granted
          dsimp only
          have : uint.nat (pv.consumed' + length) = uint.nat pv.consumed' + uint.nat length := by
            word
          omega }

/-- `receiveData` reads content. If it is the last of a request, the handler gets the share of the
connection while it runs. -/
theorem wp_h2Conn_receiveData (R : Qp → IProp GF) [Fractional R] (q : Qp) (h : GoInterfaceOk)
    (p l jobs : Loc)
    (streams s : GoSlice) (stream : Nat) (endStream : Bool) (data : Bytes)
    (padding : Option Bytes)
    (fits : stream < 2 ^ 31 ∧ H2.dataLength data padding ≤ 16384)
    {seen : H2.Reading H2.hpack.Table} {octets rest : Bytes}
    (heard : List (Nat × Except Refusal Wandler.Request)) {maxBlock : Nat}
    (next : H2.nextStep maxBlock seen.receiving octets =
      .piece (.frame (.data stream endStream data padding)) rest)
    (clear : W.Clear seen heard stream)
    {serial : H2.Serial H2.hpack.Table} (agrees : serial.Agrees seen.state)
    (started : serial.started = true) :
    {{ W.inv ∗ isHandle R C W.parts c h l ∗
        structFieldRef h2Link go!"jobs" l ↦□ jobs ∗
        W.own (tcpConn GF c) seen octets heard ∗
        ownConn config c p streams serial ∗
        ownStreams config C W c heard streams serial.streams ∗ ownJobs W.body R q jobs }}
      (App (App (App (Val (p @!! go.GoType.PointerType h2Conn.ty @!! go!"receiveData"))
        (Val #((H2.Frame.data stream endStream data padding).toGo s))) (Val #l))
        (Val #(interface.ok h)))
    {{ (ok : Bool), RET #ok; ownJobs W.body R q jobs ∗
        if ok then ownServed config C W c p rest else True }} := by
  wp_start as ⟨#Hinv, #Hhandler, #Hjobs, Hc, Hp, Hstreams, HR⟩
  iunfold ownConn at Hp
  icases Hp with ⟨%pv, Hp, %same, Hdecoder, Hdates⟩
  obtain rfl := same.streams
  have bounds := agrees.bounds
  have isLast := same.last
  have isConsumed := same.consumed
  have consumedSmall := same.consumedSmall
  have dataFits : data.length ≤ H2.dataLength data padding := Nat.le_add_right _ _
  unfold H2.Frame.toGo
  dsimp only
  wp_auto
  wp_apply wp_h2Conn_isIdle p pv _ $$ Hp as Hp
  rw [show uint.nat (W64 (stream : Int)) = stream by word,
    show uint.nat pv.last' = serial.last by word]
  by_cases opened : H2.byClient stream ∧ stream ≤ serial.last
  case neg =>
    rw [decide_false_of opened]
    wp_auto
    wp_apply wp_h2Conn_goaway config C W c p pv same.number _ (by decide) seen
      octets heard serial agrees same.last $$ [$Hinv $Hc $Hp]
    iapply HΦ $$ %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    iframe HR
  rw [decide_true_of opened]
  wp_auto
  wp_apply wp_string_len as -
  generalize isLength : W64 (data.length : Int) +
    W64 ((H2.dataLength data padding - data.length : Nat) : Int) = length
  have isLength : uint.nat length = H2.dataLength data padding := by word
  wp_apply wp_h2Conn_consume config C W c p pv pv.streams' length _ isLength fits.2 octets heard stream clear
    agrees same $$ [$Hinv $Hc $Hp] as %ok Hafter
  cases ok with
  | false =>
    wp_auto
    iapply HΦ $$ %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    iframe HR
  | true =>
  simp only [↓reduceIte]
  icases Hafter with ⟨%consumed, %server, %after, Hp, Hc⟩
  obtain ⟨granted, clear', same'⟩ := after
  clear clear
  have clear := clear'
  clear clear'
  clear isConsumed consumedSmall agrees
  have agrees := granted
  clear granted
  replace next : H2.nextStep maxBlock (seen.withServer server).receiving octets =
    .piece (.frame (.data stream endStream data padding)) rest := next
  wp_auto
  wp_apply wp_h2Conn_find config C W c p { pv with consumed' := consumed } _ serial.streams
    heard $$ [$Hp $Hstreams] as %st ⟨Hp, Hfound⟩
  rw [show uint.nat (W64 (stream : Int)) = stream by word]
  icases Hfound with (⟨⟨%isNull, %absent⟩, Hstreams⟩ | ⟨%front, %kept, %back, %found, Hst, Hothers⟩)
  · subst isNull
    wp_auto
    obtain ⟨client, arrived, receives, after⟩ := agrees.contentElsewhere (limits := config.words)
      (serial := { serial with
        consumed := (uint.nat consumed : Int) - (2 ^ 30 - 65535) - H2.dataLength data padding })
      (by exact started) opened absent endStream data padding
    obtain ⟨server', maySend, reset⟩ := after.sendResetElsewhere (code := 5) (by decide)
      (by decide) (by decide) opened absent
    icases http2_piece config.words H2.hpack C W (tcpConn GF c) heard next receives
      (fun _ is => by cases is; exact clear) $$ Hc with ⟨Hc, -⟩
    rw [H2.Step.still_of_none rfl]
    have sub : ∀ request ∈ heard, request ∈ arrived.toList ++ heard :=
      fun _ mem => List.mem_append_right _ mem
    have nonzero : stream ≠ 0 := by rintro rfl; exact absurd opened.1 (by decide)
    wp_apply h2.wp_Encode_plain (.rstStream stream 5) trivial ⟨nonzero, fits.1, by decide⟩ rfl
      (by unfold H2.Frame.toGo; rfl)
    wp_apply wp_h2Conn_write config C W c p _ (by exact same.number)
      ((seen.withServer server).withClient client) rest _ _ server' maySend
      $$ [$Hinv $Hc $Hp] as %ok ⟨Hp, Hc⟩
    iapply HΦ
    iframe HR
    cases ok with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    | true =>
      simp only [↓reduceIte]
      unfold ownServed
      iexists pv.streams', arrived.toList ++ heard, serial.streams
      isplitl [Hp Hc Hdecoder Hdates]
      · iapply ownSerial_intro config C W c
          (seen := ((seen.withServer server).withClient client).withServer server')
          (receiving := none) same' reset rfl rfl
        iframe
      · iapply ownStreams_mono config C W c sub
        iexact Hstreams
  obtain ⟨notNull, isAt, rfl⟩ := found
  iunfold ownKept at Hst
  icases Hst with ⟨%v, Hst, %keeps, Hmessage⟩
  rw [decide_false_of notNull]
  unfold receiving
  wp_auto
  rcases progress_cases kept.progress with
    ⟨fields, content, isReceiving⟩ | ⟨request, isArrived⟩ | past
  rotate_left
  · rw [isArrived]
    iunfold ownProgress at Hmessage
    iexfalso
    iexact Hmessage
  · ihave %notReceiving := ownProgress_past config C W c heard v kept kept.progress past
      $$ Hmessage
    rw [decide_false_of notReceiving]
    wp_auto
    obtain ⟨client, arrived, receives, after⟩ := agrees.pastContent (limits := config.words)
      (serial := { serial with
        consumed := (uint.nat consumed : Int) - (2 ^ 30 - 65535) - H2.dataLength data padding })
      (by exact started) isAt past endStream data padding
    icases ownSerial_piece config C W c next receives same' after
      (fun _ is => by cases is; exact clear) rfl $$ [$Hc $Hp $Hdecoder $Hdates] with ⟨Hserial, -⟩
    dsimp only [H2.Serial.reads]
    rw [isAt]
    have sub : ∀ request ∈ heard, request ∈ arrived.toList ++ heard :=
      fun _ mem => List.mem_append_right _ mem
    wp_apply wp_h2Conn_ignore config C W c p st pv.streams' endStream rest _ front back kept
      past $$ [$Hinv $Hserial Hst Hmessage Hothers] as %ok Hafter
    · isplitl [Hst Hmessage]
      · iapply ownKept_mono config C W c sub
        iapply ownKept_intro config C W c keeps
        iframe
      · iapply ownOthers_mono config C W c sub
        iexact Hothers
    iapply HΦ
    iframe HR Hafter
  rw [isReceiving]
  iunfold ownProgress at Hmessage
  icases Hmessage with ⟨%right, Hfields, Hcontent, Hcap⟩
  obtain ⟨isProgress, isOpen, streamConsumed, unsent, headFits, bodyFits⟩ := right
  rw [decide_true_of isProgress]
  wp_auto
  ihave %contentLength := ownSlice_len $$ Hcontent
  have isMaxBody : config.words.body = uint.nat pv.maxBody' := by rw [same.maxBody]; rfl
  obtain ⟨client, receives, after⟩ := agrees.content (limits := config.words)
      (serial := { serial with
        consumed := (uint.nat consumed : Int) - (2 ^ 30 - 65535) - H2.dataLength data padding })
    (by exact started) isAt
    isReceiving endStream data padding
  have streamRead := keeps.consumed
  have keeps' (progress : H2.Progress) (content' : GoSlice) (consumed' : w64) (read : Int)
      (isRead : (uint.nat consumed' : Int) ≤ read + widened v.large') (notRefusing : ¬ refusing progress) :
      KeepsStream { v with ended' := endStream, content', consumed' }
        { kept with
          consumed := read, progress
          early := H2.dataEarly config.words content endStream data } :=
    { keeps with
      consumed := isRead
      consumedSmall := fun is => absurd (isProgress.symm.trans is) (by decide)
      early := fun answers => absurd answers notRefusing }
  have notRefusing : ¬ refusing (H2.withData config.words fields content endStream data) := by
    unfold H2.withData
    repeat' split
    all_goals exact id
  have small := widened_le v.large'
  have isRead : (uint.nat (v.consumed' + length) : Int) ≤
      kept.consumed + H2.dataLength data padding + widened v.large' := by
    word
  wp_apply wp_h2Conn_windowOf $$ [$Hp $Hst] as %window ⟨%isWindow, Hp, Hst⟩
  replace isWindow := isWindow same'.largeWindow
  by_cases over : uint.nat window < uint.nat (v.consumed' + length)
  · rw [decide_true_of (by word)]
    wp_auto
    icases ownSerial_piece config C W c next receives (same'.keep config c _) after
      (fun _ is => by cases is; exact clear) rfl $$ [$Hc $Hp $Hdecoder $Hdates] with ⟨Hserial, -⟩
    have sub : ∀ request ∈ heard, request ∈
        ((H2.withData config.words fields content endStream data).request.map
          (kept.stream, ·)).toList ++ heard :=
      fun _ mem => List.mem_append_right _ mem
    wp_apply wp_h2Conn_reset config C W c p st _ _
      (keeps' (H2.withData config.words fields content endStream data) v.content'
        (v.consumed' + length) _ isRead notRefusing) _ (by decide)
      (fun refused => absurd refused (by decide)) (fun none => absurd none (by decide))
      pv.streams' none rest _ front back
      $$ [$Hinv Hserial Hst] as %ok Hafter
    · isplitl [Hserial]
      · iexact Hserial
      iframe
    wp_auto
    iapply HΦ
    iframe HR
    cases ok with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    | true =>
      simp only [↓reduceIte]
      icases Hafter with ⟨Hserial, Hst⟩
      iapply ownServed_put config C W c p st rest pv.streams' _ front back _
      iframe Hserial Hst
      iapply ownOthers_mono config C W c sub
      iexact Hothers
  rw [decide_false_of (by word)]
  wp_auto
  wp_apply wp_string_len as -
  by_cases long : config.words.body < (content ++ data).length
  · have isArrived : H2.withData config.words fields content endStream data =
        .arrived (.error .bodyTooLong) := by
      unfold H2.withData
      rw [readRequest_bodyTooLong headFits long, ite_eq_left long, ite_self]
    rw [isArrived] at receives after
    icases ownSerial_piece config C W c
      (arrived := some (kept.stream, .error .bodyTooLong)) next receives
      (same'.keep config c _) after
      (fun _ is => by cases is; exact clear) rfl $$ [$Hc $Hp $Hdecoder $Hdates] with ⟨Hserial, -⟩
    have isEarly : endStream = false →
        H2.dataEarly config.words content endStream data = true := fun notEnded => by
      unfold H2.dataEarly
      rw [notEnded, decide_eq_true long]
      rfl
    rw [List.length_append] at long
    rw [decide_true_of (by word)]
    unfold bodyTooLong
    wp_auto
    rw [show W64 413 = refusedWith .bodyTooLong by decide, Option.toList_some,
      List.singleton_append]
    wp_apply wp_h2Conn_refuse_arrived config C W c p st _ _
      (keeps' (.arrived (.error .bodyTooLong)) v.content' (v.consumed' + length) _ isRead id)
      pv.streams' rest heard front back .bodyTooLong rfl unsent (fun notEnded _ => isEarly notEnded)
      $$ [$Hinv Hserial Hst Hothers] as %ok Hafter
    · isplitl [Hserial]
      · iexact Hserial
      iframe
    iapply HΦ
    iframe HR Hafter
  have isBody : data.length ≤ uint.nat pv.maxBody' - content.length := by
    rw [List.length_append] at long; omega
  rw [decide_false_of (by word)]
  wp_auto
  wp_apply wp_string_to_bytes as %more ⟨Hmore, -⟩
  wp_apply wp_slice_append $$ [$Hcontent $Hcap $Hmore] as %content' ⟨Hcontent, Hcap, -⟩
  cases endStream with
  | true =>
    have isArrived : H2.withData config.words fields content true data =
        .arrived (H2.readRequest config.words fields (content ++ data)) := ite_eq_left rfl
    rw [isArrived] at receives after
    icases ownSerial_piece config C W c
      (arrived := some (kept.stream, H2.readRequest config.words fields (content ++ data))) next
      receives (same'.keep config c _) after
      (fun _ is => by cases is; exact clear) rfl $$ [$Hc $Hp $Hdecoder $Hdates]
      with ⟨Hserial, Hgiven⟩
    rw [Option.toList_some, List.singleton_append]
    icases BigSepL.bigSepL_singleton.1 $$ Hgiven with Hgiven
    wp_auto
    wp_apply wp_h2Conn_answer_arrived config C W c R q h p st l jobs _ _
      (keeps' (.arrived (H2.readRequest config.words fields (content ++ data)))
        content' (v.consumed' + length) _ isRead id)
      pv.streams' rest heard front back fields (content ++ data) rfl unsent
      (Nat.le_trans (Nat.not_lt.1 over) isWindow) headFits rfl
      $$ [$Hinv $Hhandler $Hjobs Hserial Hst Hfields Hcontent Hgiven $HR Hothers] as %ok Hafter
    · isplitl [Hserial]
      · iexact Hserial
      iframe
    iapply HΦ $$ Hafter
  | false =>
    have isMore : H2.withData config.words fields content false data =
        .receiving fields (content ++ data) := by
      unfold H2.withData
      rw [ite_eq_right (by decide), ite_eq_right long]
    rw [isMore] at receives after
    icases http2_piece config.words H2.hpack C W (tcpConn GF c) heard (arrived := none) next
      receives
      (fun _ is => by cases is; exact clear) $$ Hc with ⟨Hc, -⟩
    rw [Option.toList_none, List.nil_append, H2.Step.still_of_none rfl]
    wp_auto
    iapply HΦ $$ %true
    iframe HR
    simp only [↓reduceIte]
    iapply ownServed_put config C W c p st rest pv.streams' heard front back
      { kept with
        consumed := kept.consumed + H2.dataLength data padding
        progress := .receiving fields (content ++ data)
        early := H2.dataEarly config.words content false data }
    iframe Hothers
    isplitl [Hc Hp Hdecoder Hdates]
    · iapply ownSerial_intro config C W c
        (seen := (seen.withServer server).withClient client)
        (receiving := none) (same'.keep config c _) after rfl rfl
      iframe
    iapply ownKept_intro config C W c (keeps' _ content' (v.consumed' + length) _ isRead id)
    unfold ownProgress
    dsimp only
    iframe
    ipureintro
    exact ⟨isProgress, rfl, Nat.le_trans (Nat.not_lt.1 over) isWindow, unsent, headFits, Nat.not_lt.1 long⟩

/-! ## HEADERS -/

omit [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] go_gctx in
theorem opening_tooLong {limits : Limits} {fields : List Wandler.Field} (endStream : Bool)
    (long : limits.head < Hpack.listSize fields) :
    H2.opening limits endStream fields = .arrived (.error .headTooLong) := by
  unfold H2.opening H2.readRequest
  rw [ite_eq_left long, ite_eq_left long, ite_self]

omit [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] go_gctx in
theorem opening_notPast (limits : Limits) (endStream : Bool) (fields : List Wandler.Field) :
    ¬ (H2.opening limits endStream fields).Past := by
  unfold H2.opening
  split
  · exact id
  · split <;> exact id

/-- The server adds a stream at the end of those that it keeps. -/
theorem ownOthers_add (heard : List (Nat × Except Refusal Wandler.Request)) (streams : GoSlice)
    (st : Loc) (pointers : List Loc) (all : List H2.Kept) :
    streams ↦* (pointers ++ [st]) ∗ ownSliceCap Loc streams (DFrac.own 1) ∗
        ([∗list] st;kept ∈ pointers;all, ownKept config C W c heard st kept) ⊢
      ownOthers config C W c heard streams st all [] := by
  iintro ⟨Hs, Hcap, Hall⟩
  unfold ownOthers
  iexists pointers, []
  iframe
  iapply BigSepL2.bigSepL2_nil.2
  itrivial

/-- `open` opens a stream. The decoder has read the header section `fields` of the frame. -/
theorem wp_h2Conn_open (R : Qp → IProp GF) [Fractional R] (q : Qp) (h : GoInterfaceOk)
    (p l jobs : Loc)
    (s section' : GoSlice) (stream : Nat) (endStream : Bool) (block : Bytes) (long : Bool)
    (byClient : H2.byClient stream) (small : stream < 2 ^ 31) (fields : List Wandler.Field)
    (decoder : H2.hpack.Table)
    {seen : H2.Reading H2.hpack.Table} {octets rest : Bytes}
    (heard : List (Nat × Except Refusal Wandler.Request)) {maxBlock : Nat}
    (next : H2.nextStep maxBlock seen.receiving octets =
      .piece (.block stream endStream block) rest)
    (clear : W.Clear seen heard stream)
    {serial : H2.Serial H2.hpack.Table} (agrees : serial.Agrees seen.state)
    (started : serial.started = true) (isNew : serial.last < stream)
    (isBlock : H2.hpack.IsFieldBlock H2.serverSettings.headerTableSize serial.decoder block fields
      decoder)
    (isLong : long = decide (config.words.head < Hpack.listSize fields))
    (pv : h2Conn) (same : Keeps config c pv pv.streams' serial) :
    {{ W.inv ∗ isHandle R C W.parts c h l ∗
        structFieldRef h2Link go!"jobs" l ↦□ jobs ∗
        W.own (tcpConn GF c) seen octets heard ∗ p ↦ pv ∗
        hpack.ownDecoder pv.decoder' decoder ∗ ownNotes pv.dates' pv.log' pv.moved' ∗
        ownStreams config C W c heard pv.streams' serial.streams ∗
        section' ↦* (if long then [] else fields).map Wandler.Field.toHpack ∗ ownJobs W.body R q jobs }}
      (App (App (App (App (App (Val (p @!! go.GoType.PointerType h2Conn.ty @!! go!"open"))
        (Val #((h2.pieceFrame (.block stream endStream block)).toGo s))) (Val #section'))
        (Val #long)) (Val #l)) (Val #(interface.ok h)))
    {{ (ok : Bool), RET #ok; ownJobs W.body R q jobs ∗
        if ok then ownServed config C W c p rest else True }} := by
  wp_start as ⟨#Hinv, #Hhandler, #Hjobs, Hc, Hp, Hdecoder, Hdates, Hstreams, Hsection, HR⟩
  unfold h2.pieceFrame H2.Frame.toGo receiving maxStreams
  dsimp only
  wp_auto
  wp_apply wp_h2Conn_active config C W c p pv serial.streams heard $$ [$Hp $Hstreams]
    as %count ⟨Hp, Hstreams⟩
  icases ownJobs_running W.body R q jobs $$ HR with ⟨%running, Hrunning, Hclose⟩
  wp_apply wp_map_len $$ Hrunning as Hrunning
  ihave HR := Hclose $$ Hrunning
  ihave #Hlog := ownNotes_log _ _ _ $$ Hdates
  wp_apply wp_h2Log_inside $$ Hlog as %calls -
  iunfold ownStreams at Hstreams
  icases Hstreams with ⟨%pointers, Hs, Hcap, Hall⟩
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %one ⟨Hone, -⟩
  wp_auto
  wp_apply wp_slice_append $$ [$Hs $Hcap $Hone] as %streams ⟨Hs, Hcap, -⟩
  obtain ⟨client, receives, after, mayContinue⟩ := agrees.opens (limits := config.words)
    H2.hpack_unique started byClient isNew small endStream isBlock
  have same' : Keeps config c { pv with last' := W64 (stream : Int), streams' := streams } streams
      { serial with
        decoder, last := stream
        streams := serial.streams ++
          [H2.Kept.new stream (H2.opening config.words endStream fields)
            (H2.opensEarly config.words endStream fields)] } :=
    { same with last := rfl, streams := rfl }
  have keeps (progress : H2.Progress) (notRefusing : ¬ refusing progress) : KeepsStream
      (⟨W64 (stream : Int), W64 0, endStream, W64 0, W64 0, W64 0, section', slice.nil, [], null,
        false, false⟩ :
        h2Stream)
      (H2.Kept.new stream progress (H2.opensEarly config.words endStream fields)) :=
    ⟨rfl, small, rfl, rfl, (by decide : ((uint.nat (W64 0) : Nat) : Int) ≤ 0 + (widened false : Nat)), fun _ => Nat.zero_le _, Nat.zero_le _, by show 0 < 2 ^ 63; decide,
      fun answers => absurd answers notRefusing⟩
  have notRefusing : ¬ refusing (H2.opening config.words endStream fields) := by
    unfold H2.opening
    repeat' split
    all_goals exact id
  ihave Hst : («$r0_ptr» ↦ (⟨W64 (stream : Int), W64 0, endStream, W64 0, W64 0, W64 0, section',
    slice.nil, [], null, false, false⟩ : h2Stream) : IProp GF) $$ [«$r0»]
  · rw [show (0 : w64) = W64 0 by decide]
    iexact «$r0»
  ihave Hp : (p ↦ { pv with last' := W64 (stream : Int), streams' := streams } : IProp GF) $$ [Hp]
  · iexact Hp
  wp_bind (If _ (Val #true) _)
  iapply wp_wand (Φ := fun answer => iprop(∃ (refuses : Bool) (all : w64), ⌜answer = #refuses⌝ ∗
    p_ptr ↦ p ∗ count_ptr ↦ all ∗
    p ↦ { pv with last' := W64 (stream : Int), streams' := streams }))
    $$ [p count Hp]
  · dsimp only
    cases pv.stopping' with
    | true =>
      wp_auto
      iexists true, _
      iframe
      itrivial
    | false =>
      wp_auto
      iexists _, _
      iframe
      itrivial
  iintro %answer ⟨%refuses, %all, %isAnswer, p, count, Hp⟩
  subst isAnswer
  cases refuses with
  | true =>
    wp_auto
    icases ownSerial_piece config C W c next receives same' after
      (fun _ is => by cases is; exact clear) rfl $$ [$Hc $Hp $Hdecoder $Hdates] with ⟨Hserial, -⟩
    have sub : ∀ request ∈ heard, request ∈
        ((H2.opening config.words endStream fields).request.map (stream, ·)).toList ++ heard :=
      fun _ mem => List.mem_append_right _ mem
    wp_apply wp_h2Conn_reset config C W c p «$r0_ptr» _ _
      (keeps (H2.opening config.words endStream fields) notRefusing) _ (by decide)
      (fun _ => opening_notPast _ _ _) (fun none => absurd none (by decide)) streams none rest _
      serial.streams [] $$ [$Hinv $Hserial $Hst] as %ok Hafter
    iapply HΦ
    iframe HR
    cases ok with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    | true =>
      simp only [↓reduceIte]
      icases Hafter with ⟨Hserial, Hst⟩
      iapply ownServed_put config C W c p «$r0_ptr» rest streams _ serial.streams [] _
      iframe Hserial Hst
      iapply ownOthers_mono config C W c sub
      iapply ownOthers_add config C W c heard streams «$r0_ptr» pointers serial.streams
      iframe
  | false =>
  wp_auto
  by_cases tooLong : config.words.head < Hpack.listSize fields
  · rw [opening_tooLong endStream tooLong] at receives after same'
    rw [show long = true by rw [isLong]; exact decide_true_of tooLong]
    icases ownSerial_piece config C W c (arrived := some (stream, .error .headTooLong)) next
      receives same' after
      (fun _ is => by cases is; exact clear) rfl $$ [$Hc $Hp $Hdecoder $Hdates] with ⟨Hserial, -⟩
    unfold headTooLong
    wp_auto
    rw [show W64 431 = refusedWith .headTooLong by decide, Option.toList_some,
      List.singleton_append]
    ihave Hothers : (ownOthers config C W c heard streams «$r0_ptr» serial.streams [] :
        IProp GF) $$ [Hs Hcap Hall]
    · iapply ownOthers_add config C W c heard streams «$r0_ptr» pointers serial.streams
      iframe
    wp_apply wp_h2Conn_refuse_arrived config C W c p «$r0_ptr» _ _
      (keeps (.arrived (.error .headTooLong)) id) streams rest heard serial.streams []
      .headTooLong rfl rfl
      (fun notEnded _ => by
        show H2.opensEarly config.words endStream fields = true
        unfold H2.opensEarly
        rw [show endStream = false from notEnded, decide_eq_true tooLong]
        rfl)
      $$ [$Hinv Hserial $Hst $Hothers] as %ok Hafter
    · unfold H2.Kept.new
      iexact Hserial
    iapply HΦ
    iframe HR Hafter
  rw [show long = false by rw [isLong]; exact decide_false_of tooLong]
  simp only [Bool.false_eq_true, ↓reduceIte]
  wp_auto
  cases endStream with
  | true =>
    rw [show H2.opening config.words true fields =
      .arrived (H2.readRequest config.words fields []) from ite_eq_left rfl] at receives after same'
    icases ownSerial_piece config C W c
      (arrived := some (stream, H2.readRequest config.words fields [])) next receives same' after
      (fun _ is => by cases is; exact clear) rfl $$ [$Hc $Hp $Hdecoder $Hdates] with ⟨Hserial, Hgiven⟩
    rw [Option.toList_some, List.singleton_append]
    icases BigSepL.bigSepL_singleton.1 $$ Hgiven with Hgiven
    wp_auto
    ihave Hothers : (ownOthers config C W c heard streams «$r0_ptr» serial.streams [] :
        IProp GF) $$ [Hs Hcap Hall]
    · iapply ownOthers_add config C W c heard streams «$r0_ptr» pointers serial.streams
      iframe
    wp_apply wp_h2Conn_answer_arrived config C W c R q h p «$r0_ptr» l jobs _ _
      (keeps (.arrived (H2.readRequest config.words fields [])) id) streams rest heard
      serial.streams []
      fields [] rfl rfl (Nat.zero_le _) (Nat.not_lt.1 tooLong) rfl
      $$ [$Hinv $Hhandler $Hjobs Hserial $Hst $Hsection Hgiven $HR $Hothers] as %ok Hafter
    · unfold H2.Kept.new
      isplitl [Hserial]
      · iexact Hserial
      isplitr
      · iapply ownSlice_nil
      iexact Hgiven
    iapply HΦ $$ Hafter
  | false =>
  have isOpening : H2.opening config.words false fields = .receiving fields [] := by
    unfold H2.opening
    rw [ite_eq_right (by decide), ite_eq_right tooLong]
  have notEarly : H2.opensEarly config.words false fields = false := by
    unfold H2.opensEarly
    rw [decide_eq_false tooLong]
    rfl
  rw [isOpening] at receives after same' mayContinue
  rw [notEarly] at after same' keeps
  icases http2_piece config.words H2.hpack C W (tcpConn GF c) heard (arrived := none) next
    receives
      (fun _ is => by cases is; exact clear) $$ Hc with ⟨Hc, -⟩
  rw [Option.toList_none, List.nil_append, H2.Step.still_of_none rfl]
  wp_auto
  wp_apply wp_h2ExpectsContinue section' fields _ $$ Hsection as Hsection
  ihave Hkept : (ownKept config C W c heard «$r0_ptr»
      (H2.Kept.new stream (.receiving fields [])) : IProp GF) $$ [Hst Hsection]
  · iapply ownKept_intro config C W c (keeps (.receiving fields []) id)
    unfold ownProgress H2.Kept.new
    dsimp only
    iframe Hst Hsection
    isplitr
    · ipureintro
      exact ⟨rfl, rfl, by decide, rfl, Nat.not_lt.1 tooLong, Nat.zero_le _⟩
    isplitr
    · iapply ownSlice_nil
    · iapply ownSliceCap_nil
  ihave Hothers : (ownOthers config C W c heard streams «$r0_ptr» serial.streams [] : IProp GF)
    $$ [Hs Hcap Hall]
  · iapply ownOthers_add config C W c heard streams «$r0_ptr» pointers serial.streams
    iframe
  by_cases expects : H2.ExpectsContinue fields
  · rw [decide_true_of expects]
    wp_auto
    have isLast : stream ≠ 0 ∧ stream ≤ stream :=
      ⟨by rintro rfl; exact absurd byClient (by decide), Nat.le_refl _⟩
    obtain ⟨server, maySend, continued⟩ := after.sendContinue (mayContinue rfl expects) isLast
      (Hpack.encode_ok _ _ H2.continueSection) (Hpack.encode_signals _ _ _)
    have sizes := agrees.sizes
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %status ⟨Hstatus, -⟩
    wp_auto
    wp_apply hpack.wp_Encode _ H2.continueSection (DFrac.own 1) $$ [Hstatus] as -
    · rw [show H2.continueSection.map Wandler.Field.toHpack = [⟨go!":status", go!"100"⟩] by
        with_unfolding_all rfl]
      iexact Hstatus
    rw [same.maxFrame]
    wp_apply h2.wp_EncodeBlock stream false (Hpack.encode H2.continueSection) serial.maxFrame
      ⟨isLast.1, small⟩ ⟨by omega, by omega⟩
    wp_apply wp_h2Conn_write config C W c p _ (by exact same.number) (seen.withClient client)
      rest heard _ server maySend $$ [$Hinv $Hc $Hp] as %ok ⟨Hp, Hc⟩
    iapply HΦ
    iframe HR
    cases ok with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    | true =>
      simp only [↓reduceIte]
      iapply ownServed_put config C W c p «$r0_ptr» rest streams heard serial.streams [] _
      iframe Hkept Hothers
      iapply ownSerial_intro config C W c
        (seen := (seen.withClient client).withServer server) (receiving := none) same' continued rfl
        rfl
      rw [← same.maxFrame]
      iframe
  rw [decide_false_of expects]
  wp_auto
  iapply HΦ $$ %true
  iframe HR
  simp only [↓reduceIte]
  iapply ownServed_put config C W c p «$r0_ptr» rest streams heard serial.streams [] _
  iframe Hkept Hothers
  iapply ownSerial_intro config C W c (seen := seen.withClient client) (receiving := none)
    same' after rfl rfl
  iframe

/-- `receiveHeaders` reads a header section. If it completes a request, the handler gets the share
of the connection while it runs. -/
theorem wp_h2Conn_receiveHeaders (R : Qp → IProp GF) [Fractional R] (q : Qp) (h : GoInterfaceOk)
    (p l jobs : Loc)
    (streams s : GoSlice) (stream : Nat) (endStream : Bool) (block : Bytes)
    (small : stream < 2 ^ 31)
    {seen : H2.Reading H2.hpack.Table} {octets rest : Bytes}
    (heard : List (Nat × Except Refusal Wandler.Request)) {maxBlock : Nat}
    (next : H2.nextStep maxBlock seen.receiving octets =
      .piece (.block stream endStream block) rest)
    (clear : W.Clear seen heard stream)
    {serial : H2.Serial H2.hpack.Table} (agrees : serial.Agrees seen.state)
    (started : serial.started = true) :
    {{ W.inv ∗ isHandle R C W.parts c h l ∗
        structFieldRef h2Link go!"jobs" l ↦□ jobs ∗
        W.own (tcpConn GF c) seen octets heard ∗
        ownConn config c p streams serial ∗
        ownStreams config C W c heard streams serial.streams ∗ ownJobs W.body R q jobs }}
      (App (App (App (Val (p @!! go.GoType.PointerType h2Conn.ty @!! go!"receiveHeaders"))
        (Val #((h2.pieceFrame (.block stream endStream block)).toGo s))) (Val #l))
        (Val #(interface.ok h)))
    {{ (ok : Bool), RET #ok; ownJobs W.body R q jobs ∗
        if ok then ownServed config C W c p rest else True }} := by
  wp_start as ⟨#Hinv, #Hhandler, #Hjobs, Hc, Hp, Hstreams, HR⟩
  iunfold ownConn at Hp
  icases Hp with ⟨%pv, Hp, %same, Hdecoder, Hdates⟩
  obtain rfl := same.streams
  have bounds := agrees.bounds
  have isLast := same.last
  have isMaxHead : config.words.head = uint.nat pv.maxHead' := by rw [same.maxHead]; rfl
  have isFrame : (h2.pieceFrame (.block stream endStream block)).toGo s =
    (⟨W64 1, W64 (stream : Int), endStream, true, false, block, W64 0, slice.nil, W64 0, W64 0,
      W64 0⟩ : h2.Frame) := rfl
  rw [isFrame]
  wp_auto
  wp_apply hpack.wp_Decoder_Decode pv.decoder' serial.decoder block pv.maxHead' $$ Hdecoder
    as %section' %long %ok Hdecoded
  cases ok with
  | false =>
    wp_auto
    wp_apply wp_h2Conn_goaway config C W c p pv same.number _ (by decide) seen
      octets heard serial agrees same.last $$ [$Hinv $Hc $Hp]
    iapply HΦ $$ %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    iframe HR
  | true =>
  simp only [↓reduceIte]
  icases Hdecoded with ⟨%fields, %decoder, Hdecoder, Hsection, %isBlock, %isLong⟩
  rw [← isMaxHead] at isLong
  wp_auto
  by_cases byClient : H2.byClient stream
  case neg =>
    rw [decide_true_of (show W64 (stream : Int) % W64 2 = W64 0
          by unfold H2.byClient at byClient; word)]
    wp_auto
    wp_apply wp_h2Conn_goaway config C W c p pv same.number _ (by decide) seen
      octets heard serial agrees same.last $$ [$Hinv $Hc $Hp]
    iapply HΦ $$ %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    iframe HR
  rw [decide_false_of (show ¬ W64 (stream : Int) % W64 2 = W64 0
        by unfold H2.byClient at byClient; word)]
  wp_auto
  by_cases isNew : serial.last < stream
  · rw [decide_true_of (by word)]
    wp_auto
    rw [← isFrame]
    wp_apply wp_h2Conn_open config C W c R q h p l jobs s section' stream endStream block long byClient
      small fields decoder heard next clear agrees started isNew isBlock isLong pv same
      $$ [$Hinv $Hhandler $Hjobs $Hc $Hp $Hdecoder $Hdates $Hstreams $Hsection $HR] as %ok Hafter
    iapply HΦ $$ Hafter
  rw [decide_false_of (by word)]
  wp_auto
  wp_apply wp_h2Conn_find config C W c p pv _ serial.streams heard
    $$ [$Hp $Hstreams] as %st ⟨Hp, Hfound⟩
  rw [show uint.nat (W64 (stream : Int)) = stream by word]
  icases Hfound with (⟨⟨%isNull, %absent⟩, Hstreams⟩ | ⟨%front, %kept, %back, %found, Hst, Hothers⟩)
  · subst isNull
    wp_auto
    wp_apply wp_h2Conn_goaway config C W c p pv same.number _ (by decide) seen
      octets heard serial agrees same.last $$ [$Hinv $Hc $Hp]
    iapply HΦ $$ %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    iframe HR
  obtain ⟨notNull, isAt, rfl⟩ := found
  iunfold ownKept at Hst
  icases Hst with ⟨%v, Hst, %keeps, Hmessage⟩
  rw [decide_false_of notNull]
  unfold receiving
  wp_auto
  have same' : Keeps config c pv pv.streams' { serial with decoder } := { same with }
  rcases progress_cases kept.progress with
    ⟨request, content, isReceiving⟩ | ⟨request, isArrived⟩ | past
  rotate_left
  · rw [isArrived]
    iunfold ownProgress at Hmessage
    iexfalso
    iexact Hmessage
  · ihave %notReceiving := ownProgress_past config C W c heard v kept kept.progress past
      $$ Hmessage
    rw [decide_false_of notReceiving]
    wp_auto
    obtain ⟨client, arrived, receives, after⟩ := agrees.pastSection (limits := config.words)
      H2.hpack_unique started isAt past endStream isBlock
    icases ownSerial_piece config C W c next receives same' after
      (fun _ is => by cases is; exact clear) rfl $$ [$Hc $Hp $Hdecoder $Hdates] with ⟨Hserial, -⟩
    rw [isAt]
    have sub : ∀ request ∈ heard, request ∈ arrived.toList ++ heard :=
      fun _ mem => List.mem_append_right _ mem
    wp_apply wp_h2Conn_ignore config C W c p st pv.streams' endStream rest _ front back kept
      past $$ [$Hinv $Hserial Hst Hmessage Hothers] as %ok Hafter
    · isplitl [Hst Hmessage]
      · iapply ownKept_mono config C W c sub
        iapply ownKept_intro config C W c keeps
        iframe
      · iapply ownOthers_mono config C W c sub
        iexact Hothers
    iapply HΦ
    iframe HR Hafter
  rw [isReceiving]
  iunfold ownProgress at Hmessage
  icases Hmessage with ⟨%right, Hfields, Hcontent, Hcap⟩
  obtain ⟨isProgress, isOpen, streamConsumed, unsent, headFits, -⟩ := right
  rw [decide_true_of isProgress]
  wp_auto
  obtain ⟨client, receives, after⟩ := agrees.section (limits := config.words) H2.hpack_unique
    started isAt isReceiving endStream isBlock
  have keeps' (progress : H2.Progress) (notRefusing : ¬ refusing progress) :
      KeepsStream { v with ended' := endStream } { kept with progress } :=
    { keeps with early := fun answers => absurd answers notRefusing }
  cases endStream with
  | false =>
    rw [show H2.withSection config.words request content false fields =
      .arrived (.error .malformed) from ite_eq_right (by decide)] at receives after
    icases ownSerial_piece config C W c (arrived := some (kept.stream, .error .malformed))
      next receives (same'.keep config c _) after
      (fun _ is => by cases is; exact clear) rfl $$ [$Hc $Hp $Hdecoder $Hdates] with ⟨Hserial, -⟩
    rw [Option.toList_some, List.singleton_append]
    unfold malformed
    wp_auto
    rw [show W64 400 = refusedWith .malformed by decide]
    wp_apply wp_h2Conn_refuse_arrived config C W c p st _ _
      (keeps' (.arrived (.error .malformed)) id) pv.streams' rest heard front back .malformed rfl
      unsent (fun _ isError => absurd rfl isError) $$ [$Hinv Hserial Hst Hothers]
      as %ok Hafter
    · isplitl [Hserial]
      · iexact Hserial
      iframe
    iapply HΦ
    iframe HR Hafter
  | true =>
  rw [show H2.withSection config.words request content true fields =
    .arrived (H2.withTrailer config.words fields (H2.readRequest config.words request content)) from
      ite_eq_left rfl] at receives after
  wp_auto
  by_cases tooLong : config.words.head < Hpack.listSize fields
  · rw [show long = true by rw [isLong]; exact decide_true_of tooLong]
    have isRefused :
        H2.withTrailer config.words fields (H2.readRequest config.words request content) =
          .error .headTooLong := ite_eq_left tooLong
    rw [isRefused] at receives after
    icases ownSerial_piece config C W c (arrived := some (kept.stream, .error .headTooLong))
      next receives (same'.keep config c _) after
      (fun _ is => by cases is; exact clear) rfl $$ [$Hc $Hp $Hdecoder $Hdates] with ⟨Hserial, -⟩
    rw [Option.toList_some, List.singleton_append]
    unfold headTooLong
    wp_auto
    rw [show W64 431 = refusedWith .headTooLong by decide]
    wp_apply wp_h2Conn_refuse_arrived config C W c p st _ _
      (keeps' (.arrived (.error .headTooLong)) id) pv.streams' rest heard front back .headTooLong
      rfl unsent (fun notEnded _ => Bool.noConfusion notEnded)
      $$ [$Hinv Hserial Hst Hothers] as %ok Hafter
    · isplitl [Hserial]
      · iexact Hserial
      iframe
    iapply HΦ
    iframe HR Hafter
  rw [show long = false by rw [isLong]; exact decide_false_of tooLong]
  simp only [Bool.false_eq_true, ↓reduceIte]
  wp_auto
  wp_apply wp_isH2Trailer section' fields _ $$ Hsection as -
  by_cases isTrailer : H2.IsTrailerSection fields
  case neg =>
    have isRefused :
        H2.withTrailer config.words fields (H2.readRequest config.words request content) =
          .error .malformed := by
      unfold H2.withTrailer
      rw [ite_eq_right tooLong, ite_eq_right isTrailer]
    rw [isRefused] at receives after
    icases ownSerial_piece config C W c (arrived := some (kept.stream, .error .malformed))
      next receives (same'.keep config c _) after
      (fun _ is => by cases is; exact clear) rfl $$ [$Hc $Hp $Hdecoder $Hdates] with ⟨Hserial, -⟩
    rw [Option.toList_some, List.singleton_append, decide_false_of isTrailer]
    unfold malformed
    wp_auto
    rw [show W64 400 = refusedWith .malformed by decide]
    wp_apply wp_h2Conn_refuse_arrived config C W c p st _ _
      (keeps' (.arrived (.error .malformed)) id) pv.streams' rest heard front back .malformed rfl
      unsent (fun _ isError => absurd rfl isError) $$ [$Hinv Hserial Hst Hothers]
      as %ok Hafter
    · isplitl [Hserial]
      · iexact Hserial
      iframe
    iapply HΦ
    iframe HR Hafter
  have isDropped :
      H2.withTrailer config.words fields (H2.readRequest config.words request content) =
        H2.readRequest config.words request content := by
    unfold H2.withTrailer
    rw [ite_eq_right tooLong, ite_eq_left isTrailer]
  rw [isDropped] at receives after
  icases ownSerial_piece config C W c
    (arrived := some (kept.stream, H2.readRequest config.words request content)) next
    receives (same'.keep config c _) after
      (fun _ is => by cases is; exact clear) rfl $$ [$Hc $Hp $Hdecoder $Hdates] with ⟨Hserial, Hgiven⟩
  rw [Option.toList_some, List.singleton_append, decide_true_of isTrailer]
  icases BigSepL.bigSepL_singleton.1 $$ Hgiven with Hgiven
  wp_auto
  wp_apply wp_h2Conn_answer_arrived config C W c R q h p st l jobs _ _
    (keeps' (.arrived (H2.readRequest config.words request content)) id) pv.streams' rest heard
    front back request content rfl unsent streamConsumed headFits rfl
    $$ [$Hinv $Hhandler $Hjobs Hserial Hst Hfields Hcontent Hgiven $HR Hothers] as %ok Hafter
  · isplitl [Hserial]
    · iexact Hserial
    iframe
  iapply HΦ $$ Hafter

end github_com.iasakura.wandler

end proof

end Perennial
