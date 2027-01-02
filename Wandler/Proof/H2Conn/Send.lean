/-
The methods of `h2Conn` (`h2conn.go`) that send. Each sends what the server may send by what it has
read, and then what the program keeps is right again (`ownSerial`). If a method returns false, a
write has failed or the server has ended the connection, and the caller closes it.
-/
module

public import Wandler.Proof.H2Conn.Jobs
public import Wandler.Proof.H2Message
public import Wandler.Http.H2.SerialParts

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
open github_com.iasakura.wandler.h2 (slice_to_word)

/-! ## The ends of streams -/

/-- `reset` ends a stream. It does not say that the server refuses a stream whose response has begun,
and it says NO_ERROR only after the whole response to a request, or to a message that the server has
refused before the message ended. -/
theorem wp_h2Conn_reset (p st : Loc) (v : h2Stream) (kept : H2.Kept) (keeps : KeepsStream v kept)
    (code : w64) (isCode : uint.nat code < 2 ^ 32)
    (notRefused : uint.nat code = 7 → ¬ kept.progress.Past)
    (noError : uint.nat code = 0 → ∃ request, kept.progress = .answered request ∧
      ∀ why, request = .error why → kept.early = true)
    (streams : GoSlice)
    (receiving : Option H2.Unfinished) (octets : Bytes)
    (heard : List (Nat × Except Refusal Wandler.Request)) (front back : List H2.Kept) :
    {{ W.inv ∗
        ownSerial config C W c p streams receiving octets heard (front ++ kept :: back) ∗ st ↦ v }}
      (App (App (Val (p @!! go.GoType.PointerType h2Conn.ty @!! go!"reset")) (Val #st))
        (Val #code))
    {{ (ok : Bool), RET #ok;
        if ok then
          ownSerial config C W c p streams receiving octets heard
            (front ++ { kept with progress := .discarding } :: back) ∗
          ownKept config C W c heard st { kept with progress := .discarding }
        else True }} := by
  wp_start as ⟨#Hinv, Hserial, Hst⟩
  wp_auto
  wp_apply wp_h2Conn_drop config C W c p st v kept keeps streams receiving octets heard _
    $$ [$Hserial $Hst] as ⟨Hserial, Hst⟩
  iunfold ownKept at Hst
  icases Hst with ⟨%w, Hst, %right, Hmessage⟩
  wp_auto
  iunfold ownSerial at Hserial
  icases Hserial with ⟨%seen, %serial, Hc, Hp, %agrees, %isReceiving, %isAll⟩
  iunfold ownConn at Hp
  icases Hp with ⟨%pv, Hp, %same, Hdecoder, Hdates⟩
  obtain ⟨server, maySend, next⟩ := agrees.sendReset isAll isCode notRefused noError
  have isStream := agrees.isStream (kept := kept) (by rw [isAll]; simp)
  wp_apply h2.wp_Encode_plain (.rstStream kept.stream (uint.nat code)) trivial
    ⟨isStream.1, isStream.2, isCode⟩ rfl (by
      unfold H2.Frame.toGo
      dsimp only
      rw [word_nat, right.id]
      rfl)
  wp_apply wp_h2Conn_write config C W c p pv same.number seen octets heard _ server maySend
    $$ [$Hinv $Hc $Hp] as %ok ⟨Hp, Hc⟩
  iapply HΦ
  cases ok with
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
  | true =>
    simp only [↓reduceIte]
    isplitl [Hc Hp Hdecoder Hdates]
    · iapply ownSerial_intro config C W c (seen := seen.withServer server)
        (same.keep config c _) next isReceiving rfl
      iframe
    · iapply ownKept_intro config C W c right
      iframe

omit names in
/-- `grant` lets the client send more content. -/
theorem wp_h2Conn_grant (p : Loc) (id octets' : w64) (isStream : uint.nat id < 2 ^ 31)
    (isIncrement : uint.nat octets' ≠ 0 ∧ uint.nat octets' < 2 ^ 31) (pv : h2Conn)
    (number : pv.number' = c) (seen : H2.Reading H2.hpack.Table) (octets : Bytes)
    (heard : List (Nat × Except Refusal Wandler.Request)) (server : H2.ServerSide H2.hpack.Table)
    (maySend : H2.MaySendAll H2.hpack seen.state
      (H2.Frame.windowUpdate (uint.nat id) (uint.nat octets')).encode server []) :
    {{ W.inv ∗
        W.own (tcpConn GF c) seen octets heard ∗ p ↦ pv }}
      (App (App (Val (p @!! go.GoType.PointerType h2Conn.ty @!! go!"grant")) (Val #id))
        (Val #octets'))
    {{ (ok : Bool), RET #ok; p ↦ pv ∗
        if ok then
          W.own (tcpConn GF c) (seen.withServer server) octets heard
        else True }} := by
  wp_start as ⟨#Hinv, Hc, Hp⟩
  wp_auto
  wp_apply h2.wp_Encode_plain (.windowUpdate (uint.nat id) (uint.nat octets')) trivial
    ⟨isStream, isIncrement.1, isIncrement.2⟩ rfl (by
      unfold H2.Frame.toGo
      dsimp only
      rw [word_nat, word_nat]
      rfl)
  wp_apply wp_h2Conn_write config C W c p pv number seen octets heard _ server maySend
    $$ [$Hinv $Hc $Hp] as %ok ⟨Hp, Hc⟩
  iapply HΦ
  iframe Hp Hc

/-- `finish` ends a stream after the last frame of its response. If the client has not ended the
stream, it resets it: with PROTOCOL_ERROR after the response to a malformed message (8.1.1), and
with NO_ERROR after the response to a request, or to a message that the server has refused before it
ended (8.1). -/
theorem wp_h2Conn_finish (p st : Loc) (v : h2Stream) (kept : H2.Kept) (keeps : KeepsStream v kept)
    (answered : ∃ request, kept.progress = .answered request)
    (streams : GoSlice) (receiving : Option H2.Unfinished) (octets : Bytes)
    (heard : List (Nat × Except Refusal Wandler.Request)) (front back : List H2.Kept) :
    {{ W.inv ∗
        ownSerial config C W c p streams receiving octets heard (front ++ kept :: back) ∗ st ↦ v }}
      (App (Val (p @!! go.GoType.PointerType h2Conn.ty @!! go!"finish")) (Val #st))
    {{ (ok : Bool), RET #ok;
        if ok then
          ownSerial config C W c p streams receiving octets heard
            (front ++ { kept with progress := .discarding } :: back) ∗
          ownKept config C W c heard st { kept with progress := .discarding }
        else True }} := by
  wp_start as ⟨#Hinv, Hserial, Hst⟩
  iunfold ownSerial at Hserial
  icases Hserial with ⟨%seen, %serial, Hc, Hp, %agrees, %isReceiving, %isAll⟩
  iunfold ownConn at Hp
  icases Hp with ⟨%pv, Hp, %same, Hdecoder, Hdates⟩
  ihave #Hlog := ownNotes_log $$ Hdates
  wp_auto
  wp_apply wp_h2Log_end $$ Hlog
  cases isEnded : v.ended' with
  | true =>
    -- The client has ended the stream, and the server forgets it.
    ihave Hserial : (ownSerial config C W c p streams receiving octets heard
        (front ++ { kept with progress := .discarding } :: back) : IProp GF)
      $$ [Hc Hp Hdecoder Hdates]
    · iapply ownSerial_intro config C W c (same.keep config c _) (agrees.discard isAll)
        isReceiving rfl
      iframe
    wp_auto
    wp_apply wp_h2Conn_drop config C W c p st v kept keeps streams receiving octets heard _
      $$ [$Hserial $Hst] as ⟨Hserial, Hst⟩
    iapply HΦ $$ %true
    simp only [↓reduceIte]
    iframe
  | false =>
    ihave Hserial : (ownSerial config C W c p streams receiving octets heard
        (front ++ kept :: back) : IProp GF) $$ [Hc Hp Hdecoder Hdates]
    · iapply ownSerial_intro config C W c same agrees isReceiving isAll
      iframe
    wp_auto
    cases isMalformed : v.malformed' with
    | true =>
      wp_auto
      wp_apply wp_h2Conn_reset config C W c p st v kept keeps (W64 1) (by decide)
        (fun refused => absurd refused (by decide)) (fun none => absurd none (by decide)) streams
        receiving octets heard front back $$ [$Hinv $Hserial $Hst] as %ok Hafter
      iapply HΦ $$ Hafter
    | false =>
      wp_auto
      wp_apply wp_h2Conn_reset config C W c p st v kept keeps (W64 0) (by decide)
        (fun refused => absurd refused (by decide))
        (fun _ => answered.imp fun request isAnswered => ⟨isAnswered, fun why isError =>
          keeps.early (by rw [isAnswered, isError]; trivial) isEnded isMalformed⟩) streams
        receiving octets heard front back $$ [$Hinv $Hserial $Hst] as %ok Hafter
      iapply HΦ $$ Hafter

/-! ## Content -/

/-- `sendable` returns how much of a response may leave. -/
theorem wp_h2Conn_sendable (p st : Loc) (pv : h2Conn) (v : h2Stream) (streams : GoSlice)
    (serial : H2.Serial H2.hpack.Table) (kept : H2.Kept)
    (same : Keeps config c pv streams serial) (keeps : KeepsStream v kept)
    (small : serial.initial < 2 ^ 31 ∧ serial.maxFrame < 2 ^ 24) :
    {{ (p ↦ pv ∗ st ↦ v : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType h2Conn.ty @!! go!"sendable")) (Val #st))
    {{ (size : w64), RET #size; p ↦ pv ∗ st ↦ v ∗
        ⌜uint.nat size ≤ v.rest'.length ∧ uint.nat size ≤ serial.maxFrame ∧
          uint.nat size ≤ serial.window ∧
          (uint.nat size ≠ 0 →
            kept.sent + uint.nat size ≤ serial.initial + kept.credit)⌝ }} := by
  wp_start as ⟨Hp, Hst⟩
  have isInitial := same.initial
  have isWindow := same.window
  have windowSmall := same.windowSmall
  have isMaxFrame := same.maxFrame
  have isCredit := keeps.credit
  have creditSmall := keeps.creditSmall
  have isSent := keeps.sent
  have sentSmall := keeps.sentSmall
  wp_auto
  by_cases none : uint.Z (pv.initial' + v.credit') ≤ uint.Z v.sent'
  · rw [decide_true_of none]
    wp_auto
    iapply HΦ
    iframe
    ipureintro
    exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, fun h => absurd rfl h⟩
  rw [decide_false_of none]
  wp_auto
  wp_bind (If _ _ _)
  iapply wp_wand (Φ := fun answer => iprop(⌜answer = executeVal⌝ ∗ ∃ size : w64,
    p_ptr ↦ p ∗ p ↦ pv ∗ size_ptr ↦ size ∗
    ⌜uint.nat size ≤ uint.nat (pv.initial' + v.credit' - v.sent') ∧
      uint.nat size ≤ serial.window⌝)) $$ [p Hp size]
  · by_cases more : uint.Z pv.window' < uint.Z (pv.initial' + v.credit' - v.sent')
    · rw [decide_true_of more]
      wp_auto
      iframe
      ipureintro; exact ⟨rfl, by word⟩
    · rw [decide_false_of more]
      wp_auto
      iframe
      ipureintro; exact ⟨rfl, by word⟩
  iintro %answer ⟨%isAnswer, %size, p, Hp, size, %first⟩
  subst isAnswer
  wp_auto
  wp_bind (If _ _ _)
  iapply wp_wand (Φ := fun answer => iprop(⌜answer = executeVal⌝ ∗ ∃ least : w64,
    p_ptr ↦ p ∗ p ↦ pv ∗ size_ptr ↦ least ∗
    ⌜uint.nat least ≤ uint.nat size ∧ uint.nat least ≤ serial.maxFrame⌝)) $$ [p Hp size]
  · by_cases more : uint.Z pv.maxFrame' < uint.Z size
    · rw [decide_true_of more]
      wp_auto
      iframe
      ipureintro; exact ⟨rfl, by word⟩
    · rw [decide_false_of more]
      wp_auto
      iframe
      ipureintro; exact ⟨rfl, by word⟩
  iintro %answer ⟨%isAnswer, %least, p, Hp, size, %second⟩
  subst isAnswer
  wp_auto
  wp_apply wp_string_len as %Hl
  by_cases more : uint.Z (W64 (v.rest'.length : Int)) < uint.Z least
  · rw [decide_true_of more]
    wp_auto
    wp_apply wp_string_len as -
    iapply HΦ
    iframe
    ipureintro
    exact ⟨by word, by word, by word, fun _ => by word⟩
  · rw [decide_false_of more]
    wp_auto
    iapply HΦ
    iframe
    ipureintro
    exact ⟨by word, by word, by word, fun _ => by word⟩

omit sem package_sem names in
/-- The server still has what it needs for the answer, if the last octets of the response have not
left. -/
theorem owesAnswer_after (heard : List (Nat × Except Refusal Wandler.Request)) (stream : Nat)
    (message : Except Refusal Wandler.Request) (mem : (stream, message) ∈ heard)
    (response : Response) (parts : List (Nat × H2.Part)) (goesOn : (stream, .ended response) ∉ parts) :
    C.owesAfter (tcpConn GF c) parts (some ⟨stream, message, response, true⟩) ⊢
      owesAnswer C c heard stream response := by
  unfold PartsContract.owesAfter PartsContract.owes owesAnswer
  dsimp only
  iintro Hafter
  icases Hafter with (%ended | Howed)
  · exact absurd ended goesOn
  iexists message
  iframe Howed
  ipureintro; exact mem

/-- What `send` needs to send the next `size` octets of what has not left on a stream, and what it
has afterwards: of the whole response of a handler that has returned, or of what a handler has given
to `Flush`. The octets `head`, which are left, leave with them. `last` says that these octets are the
end of the response. Then nothing is left to do, and else the stream is as the program keeps it. -/
theorem ownProgress_send (heard : List (Nat × Except Refusal Wandler.Request)) (v : h2Stream)
    (kept : H2.Kept) {state : H2.State H2.hpack.Table} {head : Bytes}
    {made : H2.ServerSide H2.hpack.Table} {serial : H2.Serial H2.hpack.Table}
    {front back : List H2.Kept} (ahead : H2.Ahead (hpack := H2.hpack) state kept head made)
    (agrees : serial.Agrees { state with server := made })
    (isAll : serial.streams = front ++ kept :: back) {size : Nat}
    (isActive : v.progress' = W64 1 ∨ v.progress' = W64 4) (positive : size ≠ 0)
    (isPart : size ≤ v.rest'.length) (fits : size ≤ serial.maxFrame) (window : size ≤ serial.window)
    (streamWindow : kept.sent + size ≤ serial.initial + kept.credit) {last : Bool}
    (isLast : last = (decide (v.rest'.drop size = []) && decide (v.progress' = W64 1)))
    {sent' : w64} {octets : Bytes} (begins : head ≠ [] → H2.MayBegin octets heard kept.stream) :
    ownProgress config C W c heard v kept kept.progress ⊢
      ∃ (parts : List (Nat × H2.Part)) (answer : H2.Answer) (after : H2.Progress)
        (server : H2.ServerSide H2.hpack.Table),
        ⌜kept.sent + v.rest'.length < 2 ^ 63 ∧
          H2.MaySendAll H2.hpack state
            (head ++ (H2.Frame.data kept.stream last (v.rest'.take size) none).encode) server parts ∧
          H2.Answers (tcpConn GF c) heard state.server.responses parts (some answer) ∧
          H2.Late octets heard state.server.responses (some answer) ∧
          { serial with
            window := serial.window - size
            streams := front ++ { kept with sent := kept.sent + size, progress := after } ::
              back }.Agrees { state with server } ∧
          (last = true → ∃ request, after = .answered request) ∧
          (refusing after → refusing kept.progress)⌝ ∗
        C.owes (tcpConn GF c) (some answer) ∗
        (C.owesAfter (tcpConn GF c) parts (some answer) -∗
          ⌜last = true⌝ ∨
            ownProgress config C W c heard { v with sent', rest' := v.rest'.drop size }
              { kept with sent := kept.sent + size, progress := after } after) := by
  obtain ⟨stream, credit, sent, consumed, progress, early⟩ := kept
  have right := (agrees.streams ⟨stream, credit, sent, consumed, progress, early⟩
    (by rw [isAll]; simp)).progress
  dsimp only at right ⊢
  cases progress with
  | receiving fields content =>
    unfold ownProgress
    iintro ⟨%no, -⟩
    rcases isActive with is | is <;> exact absurd (no.1.symm.trans is) (by decide)
  | arrived request => unfold ownProgress; iintro H; iexfalso; iexact H
  | answered => unfold ownProgress; iintro H; iexfalso; iexact H
  | discarding =>
    unfold ownProgress
    iintro %no
    rcases isActive with is | is <;> rw [is] at no <;>
      exact absurd no (by cases v.ended' <;> decide)
  | handling request =>
    unfold ownProgress
    iintro ⟨%no, -⟩
    rw [no.2.2.2] at isPart
    exact absurd (Nat.le_zero.1 isPart) positive
  | streaming request soFar rest =>
    obtain ⟨rfl, rfl⟩ : head = [] ∧ made = state.server := by
      rcases ahead with none | ⟨_, _, _, -, no, -⟩
      · exact none
      · cases no
    iintro H
    iunfold ownProgress at H
    icases H with ⟨⟨%isHandling, %inMemory, %mem, %isRest⟩, Hjob, #Hparts, Hturn⟩
    subst isRest
    dsimp only at inMemory
    obtain ⟨server, maySend, next⟩ := agrees.sendGiven isAll rfl isPart fits window streamWindow
    obtain ⟨-, -, fields, content, isStarted, whole, grows⟩ := right
    obtain rfl : last = false := by rw [isLast, isHandling]; simp
    icases Hturn with (⟨%none, -⟩ | ⟨%ended, Hturn, Howed⟩)
    · rw [none] at isPart
      exact absurd (Nat.le_zero.1 isPart) positive
    iexists _, ⟨stream, .ok request, soFar, ended⟩, _, server
    have noEnd : (stream, H2.Part.ended soFar) ∉ H2.dataPart stream (v.rest'.take size) := by
      unfold H2.dataPart; split <;> simp
    have late : H2.Late octets heard state.server.responses
        (some ⟨stream, .ok request, soFar, ended⟩) := fun _ same isNone => by
      cases same
      cases isStarted.symm.trans isNone
    isplitr
    · ipureintro
      exact ⟨inMemory, maySend, ⟨mem, by rw [isStarted]; exact nofun, by
        rw [isStarted]
        exact H2.mayLeaveAfter_part (rest := v.rest'.drop size) (by
          rw [List.append_assoc, List.take_append_drop, ← whole]; exact grows.isResponse),
        fun ends => absurd ends noEnd⟩, late, next, nofun, id⟩
    unfold PartsContract.owesAfter PartsContract.owes StreamContract.owed PartsContract.toStream
    dsimp only
    iframe Howed
    iintro Hafter
    icases Hafter with (%ends | Howed)
    · exact absurd ends noEnd
    iright
    unfold ownProgress
    dsimp only
    iframe Hjob Hparts
    isplitr
    · ipureintro
      exact ⟨isHandling, by rw [List.length_drop]; omega, mem, rfl⟩
    iright
    iexists ended
    iframe
  | sending request response rest =>
    iintro H
    iunfold ownProgress at H
    icases H with ⟨⟨%isSending, %isRest, %inMemory⟩, Howed⟩
    subst isRest
    dsimp only at inMemory
    obtain ⟨server, maySend, next⟩ := agrees.sendData isAll rfl isPart fits window streamWindow
    obtain ⟨-, -, -, fields, content, isStarted, isResponse⟩ := right
    dsimp only at isStarted
    replace isLast : last = decide (v.rest'.drop size = []) := by
      rw [isLast, isSending]; simp
    rw [← isLast] at maySend
    iunfold owesAnswer at Howed
    icases Howed with ⟨%message, %mem, Howed⟩
    obtain ⟨parts, sends, answers, sameEnd⟩ := ahead.append (connection := tcpConn GF c)
      (heard := heard) (answer := ⟨stream, message, response, true⟩) rfl
      (fun _ _ _ same => by cases same; rfl) maySend
      ⟨mem, by rw [isStarted]; exact nofun, by
        rw [isStarted]
        exact H2.mayLeaveAfter_data (by
          rw [List.append_assoc, List.take_append_drop]; exact isResponse), fun _ => rfl⟩
    iexists parts, ⟨stream, message, response, true⟩, _, server
    isplitr
    · ipureintro
      have late : H2.Late octets heard state.server.responses
          (some ⟨stream, message, response, true⟩) := fun _ same none => by
        cases same
        refine begins fun noHead => ?_
        rcases ahead with ⟨-, isMade⟩ | ⟨_, _, _, some, -⟩
        · rw [isMade] at isStarted; cases isStarted.symm.trans none
        · exact some noHead
      exact ⟨inMemory, sends, answers, late, next,
        fun ends => ⟨_, ite_eq_left (of_decide_eq_true (isLast.symm.trans ends))⟩, fun is => by
          unfold H2.leftover at is
          cases request <;> split at is <;> first | exact is | trivial⟩
    isplitl
    · unfold PartsContract.owes
      iexact Howed
    iintro Hafter
    by_cases isEnd : v.rest'.drop size = []
    · ileft
      ipureintro
      rw [isLast]; exact decide_eq_true isEnd
    iright
    ihave Howed := owesAnswer_after C c heard stream message mem response _ (by
      rw [sameEnd]
      unfold H2.dataPart H2.lastPart
      rw [ite_eq_right isEnd]
      split <;> simp) $$ Hafter
    unfold H2.leftover
    rw [ite_eq_right isEnd]
    unfold ownProgress
    dsimp only
    iframe
    ipureintro
    exact ⟨isSending, rfl, by rw [List.length_drop]; omega⟩

/-- What `send` needs to send the header section of a response without content, as the windows allow
none, and what it has afterwards. -/
theorem ownProgress_head (heard : List (Nat × Except Refusal Wandler.Request)) (v : h2Stream)
    (kept : H2.Kept) {state : H2.State H2.hpack.Table} {head : Bytes}
    {made : H2.ServerSide H2.hpack.Table}
    (ahead : H2.Ahead (hpack := H2.hpack) state kept head made) (isLeft : head ≠ [])
    {octets : Bytes} (begins : H2.MayBegin octets heard kept.stream) :
    ownProgress config C W c heard v kept kept.progress ⊢
      ∃ (parts : List (Nat × H2.Part)) (answer : H2.Answer),
        ⌜H2.MaySendAll H2.hpack state head made parts ∧
          H2.Answers (tcpConn GF c) heard state.server.responses parts (some answer) ∧
          H2.Late octets heard state.server.responses (some answer)⌝ ∗
        C.owes (tcpConn GF c) (some answer) ∗
        (C.owesAfter (tcpConn GF c) parts (some answer) -∗
          ownProgress config C W c heard v kept kept.progress) := by
  rcases ahead with ⟨none, -⟩ | ⟨request, response, rest, -, sending, none, sends, -⟩
  · exact absurd none isLeft
  rw [sending]
  unfold ownProgress owesAnswer
  dsimp only
  iintro ⟨%known, %message, %mem, Howed⟩
  iexists _, ⟨kept.stream, message, response, true⟩
  isplitr
  · ipureintro
    exact ⟨sends, ⟨mem, by rw [none]; exact nofun, by rw [none]; exact H2.mayLeaveAfter_openHead,
      fun _ => rfl⟩, fun _ same _ => by cases same; exact begins⟩
  isplitl
  · unfold PartsContract.owes
    iexact Howed
  iintro Hafter
  ihave Howed := owesAnswer_after C c heard kept.stream message mem response _ (by simp) $$ Hafter
  unfold owesAnswer
  iframe Howed
  ipureintro; exact known

/-- The connection, and what the program keeps of it, when the program has made the octets `head` of
the response on the stream of `kept`, which have not left (`H2.Ahead`). -/
def ownAhead (p : Loc) (streams : GoSlice) (receiving : Option H2.Unfinished) (octets : Bytes)
    (heard : List (Nat × Except Refusal Wandler.Request)) (all : List H2.Kept) (kept : H2.Kept)
    (head : Bytes) : IProp GF :=
  iprop(∃ (seen : H2.Reading H2.hpack.Table) (made : H2.ServerSide H2.hpack.Table)
      (serial : H2.Serial H2.hpack.Table),
    W.own (tcpConn GF c) seen octets heard ∗
    ownConn config c p streams serial ∗
    ⌜H2.Ahead (hpack := H2.hpack) seen.state kept head made ∧
      serial.Agrees { seen.state with server := made } ∧ seen.receiving = receiving ∧
      serial.streams = all⌝)

omit names in
/-- Nothing is left. -/
theorem ownAhead_nothing (p : Loc) (streams : GoSlice) (receiving : Option H2.Unfinished)
    (octets : Bytes) (heard : List (Nat × Except Refusal Wandler.Request)) (all : List H2.Kept)
    (kept : H2.Kept) :
    ownSerial config C W c p streams receiving octets heard all ⊣⊢
      ownAhead config C W c p streams receiving octets heard all kept [] := by
  unfold ownSerial ownAhead
  constructor
  · iintro ⟨%seen, %serial, Hc, Hp, %known⟩
    iexists seen, seen.state.server, serial
    iframe
    ipureintro; exact ⟨.none, known⟩
  · iintro ⟨%seen, %made, %serial, Hc, Hp, %ahead, %known⟩
    obtain rfl : made = seen.state.server := by
      rcases ahead with ⟨-, same⟩ | ⟨_, _, _, isLeft, -⟩
      · exact same
      · exact absurd rfl isLeft
    iexists seen, serial
    iframe
    ipureintro; exact known

/-- `send` sends as much of the response of a stream as the windows allow, or of what the handler has
given to `Flush`. The octets `head`, which are left of the response, leave first. -/
theorem wp_h2Conn_send (p st : Loc) (streams : GoSlice)
    (receiving : Option H2.Unfinished) (octets : Bytes)
    (heard : List (Nat × Except Refusal Wandler.Request)) (front back : List H2.Kept)
    (kept : H2.Kept) (head : GoString)
    (begins : head ≠ [] → H2.MayBegin octets heard kept.stream) :
    {{ W.inv ∗
        ownAhead config C W c p streams receiving octets heard (front ++ kept :: back) kept head ∗
        ownKept config C W c heard st kept }}
      (App (App (Val (p @!! go.GoType.PointerType h2Conn.ty @!! go!"send")) (Val #st))
        (Val #head))
    {{ (ok : Bool), RET #ok;
        if ok then ∃ kept,
          ownSerial config C W c p streams receiving octets heard (front ++ kept :: back) ∗
          ownKept config C W c heard st kept
        else True }} := by
  wp_start as ⟨#Hinv, Hserial, Hst⟩
  unfold sending handling
  wp_auto
  ihave HI : (∃ (kept : H2.Kept) (head : GoString), "head" ∷ head_ptr ↦ head ∗
      "Hserial" ∷ ownAhead config C W c p streams receiving octets heard (front ++ kept :: back) kept
        head ∗
      "Hst" ∷ ownKept config C W c heard st kept ∗
      "%Hbegins" ∷ ⌜head ≠ [] → H2.MayBegin octets heard kept.stream⌝ : IProp GF)
    $$ [head Hserial Hst]
  · iexists kept, head; iframe; ipureintro; exact begins
  clear begins kept head
  wp_for HI
  iunfold ownKept at Hst
  icases Hst with ⟨%v, Hst, %keeps, Hmessage⟩
  wp_auto
  wp_join (v := #(decide (v.progress' = W64 1 ∨ v.progress' = W64 4))) at
    (if: _ then #true else _) with [st Hst]
  · by_cases first : v.progress' = W64 1
    · rw [decide_true_of first, decide_true_of (.inl first)]
      wp_auto
      iframe
      itrivial
    · rw [decide_false_of first]
      wp_auto
      iframe
      ipureintro
      rw [decide_eq_decide.2 (or_iff_right first)]
  by_cases isActive : v.progress' = W64 1 ∨ v.progress' = W64 4
  case neg =>
    rw [decide_false_of isActive, loop_false]
    wp_auto
    by_cases nothing : head = []
    · subst nothing
      wp_auto
      iapply HΦ $$ %true
      simp only [↓reduceIte]
      iexists kept
      isplitl [Hserial]
      · iapply (ownAhead_nothing config C W c p streams receiving octets heard _ kept).2
        iexact Hserial
      iapply ownKept_intro config C W c keeps
      iframe
    -- The header section of a response without content does not wait.
    iunfold ownAhead at Hserial
    icases Hserial with ⟨%seen, %made, %serial, -, -, %ahead, -⟩
    obtain ⟨_, _, _, sending, -⟩ : ∃ request response rest,
        kept.progress = .sending request response rest ∧ True := by
      rcases ahead with ⟨none, -⟩ | ⟨_, _, _, -, sending, -⟩
      · exact absurd none nothing
      · exact ⟨_, _, _, sending, trivial⟩
    rw [sending]
    iunfold ownProgress at Hmessage
    icases Hmessage with ⟨%known, -⟩
    exact absurd (.inl known.1) isActive
  rw [decide_true_of isActive, loop_true]
  iunfold ownAhead at Hserial
  icases Hserial with ⟨%seen, %made, %serial, Hc, Hp, %ahead, %agrees, %isReceiving, %isAll⟩
  iunfold ownConn at Hp
  icases Hp with ⟨%pv, Hp, %same, Hdecoder, Hdates⟩
  ihave #Hlog := ownNotes_log $$ Hdates
  ihave #Hmoved := ownNotes_moved $$ Hdates
  icases Hmoved with ⟨%lock, #Hmoved⟩
  wp_auto
  wp_apply wp_h2Conn_sendable config c p st pv v streams serial _ same keeps
    ⟨agrees.bounds.2, agrees.sizes.2⟩ $$ [$Hp $Hst] as %size ⟨Hp, Hst, %may⟩
  obtain ⟨isPart, fits, window, streamWindow⟩ := may
  by_cases blocked : size = W64 0
  · rw [decide_true_of blocked]
    wp_auto
    wp_for_post
    by_cases nothing : head = []
    · subst nothing
      wp_auto
      iapply HΦ $$ %true
      simp only [↓reduceIte]
      iexists kept
      isplitl [Hc Hp Hdecoder Hdates]
      · iapply (ownAhead_nothing config C W c p streams receiving octets heard _ kept).2
        unfold ownAhead ownConn
        iexists seen, made, serial
        iframe Hc
        isplitl
        · iexists pv
          iframe
          ipureintro; exact same
        ipureintro; exact ⟨ahead, agrees, isReceiving, isAll⟩
      · iapply ownKept_intro config C W c keeps
        iframe
    rw [decide_false_of nothing]
    wp_auto
    icases ownProgress_head config C W c heard v kept ahead nothing (Hbegins nothing) $$ Hmessage
      with ⟨%parts, %answer, %sends, Howed, Hmessage⟩
    wp_apply wp_h2Conn_write_parts config C W c p _ (by exact same.number) seen octets heard head made
      parts sends.1 (some answer) sends.2.1 sends.2.2 $$ [$Hinv $Hc $Hp $Howed] as %ok ⟨Hp, Hc⟩
    iapply HΦ
    cases ok with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    | true =>
      simp only [↓reduceIte]
      icases Hc with ⟨Hc, Howed⟩
      ihave Hmessage := Hmessage $$ Howed
      iexists kept
      isplitl [Hc Hp Hdecoder Hdates]
      · iapply ownSerial_intro config C W c (seen := seen.withServer made) same agrees isReceiving
          isAll
        iframe
      · iapply ownKept_intro config C W c keeps
        iframe
  rw [decide_false_of blocked]
  have positive : uint.nat size ≠ 0 := fun h => blocked (by word)
  wp_auto
  wp_apply wp_string_len as %Hl
  have isWhole : decide (size = W64 (v.rest'.length : Int)) =
      decide (v.rest'.drop (uint.nat size) = []) := decide_eq_decide.2 (by
    rw [List.drop_eq_nil_iff]; constructor <;> intro _ <;> word)
  rw [isWhole]
  generalize isAllLeft : decide (v.rest'.drop (uint.nat size) = []) = all
  generalize isLast : (all && decide (v.progress' = W64 1)) = last
  wp_join (v := #last) at (if: _ then _ else #false) with [st Hst]
  · rw [← isLast]
    cases all with
    | true => wp_auto; iframe; itrivial
    | false => wp_auto; iframe; itrivial
  rw [slice_to_word (b := uint.nat size) (by word) (by omega)]
  wp_auto
  wp_apply wp_string_len as -
  rw [slice_from_word (k := uint.nat size) Hl (by word) (by omega) rfl]
  wp_auto
  icases ownProgress_send config C W c heard v kept ahead agrees isAll isActive positive isPart fits window
    (streamWindow positive) (last := last) (by rw [isAllLeft, isLast]) (sent' := v.sent' + size)
    Hbegins $$ Hmessage with ⟨%parts, %answer, %after, %server, %sends, Howed, Hprogress⟩
  obtain ⟨inMemory, maySend, answers, late, next, ends, refuses⟩ := sends
  have isStream := agrees.isStream (kept := kept) (by rw [isAll]; simp)
  have maxFrame := agrees.sizes.2
  rw [keeps.id]
  wp_apply h2.wp_DataHeader kept.stream isStream.2 last size (v.rest'.take (uint.nat size))
    (by rw [List.length_take]; omega) (by rw [List.length_take]; word) as %frameHead %isFrame
  rw [← keeps.id]
  wp_apply wp_h2Conn_writeData config C W c p _ (by exact same.number) seen octets heard _
    (v.rest'.take (uint.nat size)) server parts (by rw [List.append_assoc, isFrame]; exact maySend)
    (some answer) answers late $$ [$Hinv $Hc $Hp $Howed] as %ok ⟨Hp, Hc⟩
  cases ok with
  | false =>
    wp_auto
    wp_for_post
    iapply HΦ $$ %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    itrivial
  | true =>
  simp only [↓reduceIte]
  icases Hc with ⟨Hc, Howed⟩
  ihave Hprogress := Hprogress $$ Howed
  wp_auto
  wp_apply wp_h2Log_sent $$ Hlog
  have right : KeepsStream
      { v with sent' := v.sent' + size, rest' := v.rest'.drop (uint.nat size) }
      { kept with sent := kept.sent + uint.nat size, progress := after } := by
    have isSent := keeps.sent
    have sentSmall := keeps.sentSmall
    have creditSmall := keeps.creditSmall
    exact ⟨keeps.id, keeps.stream, keeps.credit, by dsimp only; word, keeps.consumed,
      keeps.consumedSmall, by dsimp only; omega, by dsimp only; omega,
      fun isRefusing => keeps.early (refuses isRefusing)⟩
  have keeps' : Keeps config c { pv with window' := pv.window' - size } streams
      { serial with
        window := serial.window - uint.nat size
        streams := front ++ { kept with sent := kept.sent + uint.nat size, progress := after } ::
          back } := by
    have isWindow := same.window
    have windowSmall := same.windowSmall
    exact { same with window := by dsimp only; word, windowSmall := by dsimp only; omega }
  have close := ownSerial_intro config C W c (p := p) (octets := octets) (heard := heard)
    (seen := seen.withServer server) keeps' next isReceiving rfl
  cases last with
  | true =>
    wp_auto
    ihave Hserial := close $$ [Hc Hp Hdecoder Hdates]
    · iframe
    obtain ⟨request, rfl⟩ := ends rfl
    obtain rfl : all = true := by cases all <;> simp_all
    wp_apply wp_h2Conn_finish config C W c p st _ _ right ⟨_, rfl⟩ streams receiving octets heard front
      back $$ [$Hinv $Hserial $Hst] as %ok Hafter
    cases ok with
    | false =>
      wp_auto
      wp_for_post
      iapply HΦ $$ %false
      simp only [Bool.false_eq_true, ↓reduceIte]
      itrivial
    | true =>
      simp only [↓reduceIte]
      icases Hafter with ⟨Hserial, Hst⟩
      ihave Hserial := (ownAhead_nothing config C W c p streams receiving octets heard _
        { kept with sent := kept.sent + uint.nat size, progress := .discarding }).1 $$ Hserial
      wp_auto
      wp_for_post
      iframe
      iexists _, _
      iframe
      ipureintro; exact fun no => absurd rfl no
  | false =>
    icases Hprogress with (%no | Hprogress)
    · cases no
    wp_auto
    ihave Hst : (ownKept config C W c heard st
        { kept with sent := kept.sent + uint.nat size, progress := after } : IProp GF)
      $$ [Hst Hprogress]
    · iapply ownKept_intro config C W c right
      iframe
    cases all with
    | true =>
      wp_auto
      wp_apply sync.Cond.wp_Broadcast $$ Hmoved
      wp_for_post
      ihave Hserial := close $$ [Hc Hp Hdecoder Hdates]
      · iframe
      ihave Hserial := (ownAhead_nothing config C W c p streams receiving octets heard _
        { kept with sent := kept.sent + uint.nat size, progress := after }).1 $$ Hserial
      iframe
      iexists _, _
      iframe
      ipureintro; exact fun no => absurd rfl no
    | false =>
      wp_auto
      wp_for_post
      ihave Hserial := close $$ [Hc Hp Hdecoder Hdates]
      · iframe
      ihave Hserial := (ownAhead_nothing config C W c p streams receiving octets heard _
        { kept with sent := kept.sent + uint.nat size, progress := after }).1 $$ Hserial
      iframe
      iexists _, _
      iframe
      ipureintro; exact fun no => absurd rfl no

/-- `sendAll` sends as much of all responses as the windows allow. -/
theorem wp_h2Conn_sendAll (p : Loc) (streams : GoSlice)
    (receiving : Option H2.Unfinished) (octets : Bytes)
    (heard : List (Nat × Except Refusal Wandler.Request)) (all : List H2.Kept) :
    {{ W.inv ∗
        ownSerial config C W c p streams receiving octets heard all ∗
        ownStreams config C W c heard streams all }}
      (App (Val (p @!! go.GoType.PointerType h2Conn.ty @!! go!"sendAll")) (Val #()))
    {{ (ok : Bool), RET #ok;
        if ok then ∃ all,
          ownSerial config C W c p streams receiving octets heard all ∗
          ownStreams config C W c heard streams all
        else True }} := by
  wp_start as ⟨#Hinv, Hserial, Hstreams⟩
  iunfold ownStreams at Hstreams
  icases Hstreams with ⟨%pointers, Hs, Hcap, Hall⟩
  iunfold ownSerial at Hserial
  icases Hserial with ⟨%seen, %serial, Hc, Hp, %agrees, %isReceiving, %isAll⟩
  iunfold ownConn at Hp
  icases Hp with ⟨%pv, Hp, %same, Hdecoder, Hdates⟩
  have isStreams := same.streams
  wp_auto
  rw [isStreams]
  ihave %Hlen := ownSlice_len $$ Hs
  ihave %Hsame := BigSepL2.bigSepL2_length $$ Hall
  ihave Hserial : (ownSerial config C W c p streams receiving octets heard all : IProp GF)
    $$ [Hc Hp Hdecoder Hdates]
  · iapply ownSerial_intro config C W c same agrees isReceiving isAll
    iframe
  ihave HI : (∃ (before after : List Loc) (front back : List H2.Kept) (st : Loc),
      "i" ∷ i_ptr ↦ W64 (before.length : Int) ∗ "st" ∷ st_ptr ↦ st ∗
      "Hserial" ∷ ownSerial config C W c p streams receiving octets heard (front ++ back) ∗
      "Hfront" ∷ ([∗list] st;kept ∈ before;front, ownKept config C W c heard st kept) ∗
      "Hback" ∷ ([∗list] st;kept ∈ after;back, ownKept config C W c heard st kept) ∗
      "%Hsplit" ∷ ⌜pointers = before ++ after ∧ before.length = front.length ∧
        after.length = back.length⌝ : IProp GF)
    $$ [i st Hserial Hall]
  · iexists [], pointers, [], all, _
    rw [List.nil_append]
    iframe i st Hserial Hall
    isplitl []
    · iapply BigSepL2.bigSepL2_nil.2; itrivial
    ipureintro; exact ⟨rfl, rfl, Hsame⟩
  clear Hsame isAll agrees same isStreams isReceiving
  wp_for HI
  obtain ⟨rfl, sameFront, sameBack⟩ := Hsplit
  cases after with
  | nil =>
    obtain rfl : back = [] := List.eq_nil_of_length_eq_zero sameBack.symm
    simp only [List.append_nil] at Hlen ⊢
    rw [decide_false_of (P := sint.Z (W64 (before.length : Int)) < sint.Z streams.len) (by word),
      ite_eq_right (by simp), ite_eq_right (by simp)]
    wp_auto
    iapply HΦ $$ %true
    simp only [↓reduceIte]
    iexists front
    iframe Hserial
    unfold ownStreams
    iexists before
    iframe
  | cons st' after =>
    cases back with
    | nil => cases sameBack
    | cons kept back =>
    simp only [List.length_append, List.length_cons] at Hlen sameBack
    rw [decide_true_of (P := sint.Z (W64 (before.length : Int)) < sint.Z streams.len) (by word),
      ite_eq_left rfl]
    wp_auto
    have Hi : sint.Z (W64 (before.length : Int)) = (before.length : Int) := by word
    rw [ite_eq_left (by word)]
    wp_apply wp_load_slice_index streams _ _ _ st' (by omega) $$ [Hs] as Hs
    · iframe Hs
      ipureintro
      rw [Hi]; simp
    icases BigSepL2.bigSepL2_cons.1 $$ Hback with ⟨Hst, Hback⟩
    ihave Hserial := (ownAhead_nothing config C W c p streams receiving octets heard _ kept).1
      $$ Hserial
    wp_apply wp_h2Conn_send config C W c p st' streams receiving octets heard front back kept _
      (fun no => absurd rfl no) $$ [$Hinv $Hserial $Hst] as %ok Hafter
    cases ok with
    | false =>
      wp_auto
      wp_for_post
      iapply HΦ $$ %false
      simp only [Bool.false_eq_true, ↓reduceIte]
      itrivial
    | true =>
      simp only [↓reduceIte]
      icases Hafter with ⟨%next, Hserial, Hst⟩
      wp_auto
      wp_for_post
      iframe HΦ Hs Hcap
      iframe
      iexists before ++ [st'], after, front ++ [next], back, _
      rw [show W64 (before.length : Int) + W64 1 = W64 ((before ++ [st']).length : Int) by
        simp only [List.length_append, List.length_singleton]; word, List.append_assoc,
        List.singleton_append]
      iframe i st Hserial Hback
      isplitl [Hfront Hst]
      · iapply BigSepL2.bigSepL2_app_wand $$ Hfront
        iapply BigSepL2.bigSepL2_singleton.2
        iexact Hst
      ipureintro
      exact ⟨by simp, by simp [sameFront], by omega⟩

/-! ## Responses -/

/-- `respond` sends a response, as much of it as the windows allow. `request` is what has arrived on
the stream. -/
theorem wp_h2Conn_respond (p st : Loc) (v : h2Stream) (kept : H2.Kept) (keeps : KeepsStream v kept)
    (streams : GoSlice) (receiving : Option H2.Unfinished) (octets : Bytes)
    (heard : List (Nat × Except Refusal Wandler.Request)) (front back : List H2.Kept)
    (request : Except Refusal Wandler.Request) (arrived : kept.progress = .arrived request)
    (unsent : kept.sent = 0) (response : Response) (valid : response.Valid) (fields : GoSlice)
    (dq : DFrac) (headOnly : Bool)
    (isHead : headOnly = decide ((H2.RequestState.arrived request).method = ascii "HEAD"))
    (begins : H2.MayBegin octets heard kept.stream)
    (flags : ∀ why, request = .error why → v.ended' = false → v.malformed' = false →
      kept.early = true) :
    {{ W.inv ∗
        ownSerial config C W c p streams receiving octets heard (front ++ kept :: back) ∗ st ↦ v ∗
        fields ↦*{dq} response.fields.map Wandler.Field.toGo ∗
        owesAnswer C c heard kept.stream
          (response.onWire (H2.RequestState.arrived request).method) }}
      (App (App (App (App (App (Val (p @!! go.GoType.PointerType h2Conn.ty @!! go!"respond"))
        (Val #st)) (Val #(W64 (response.status : Int)))) (Val #fields))
        (Val #(response.body : GoString))) (Val #headOnly))
    {{ (ok : Bool), RET #ok;
        if ok then ∃ kept,
          ownSerial config C W c p streams receiving octets heard (front ++ kept :: back) ∗
          ownKept config C W c heard st kept
        else True }} := by
  wp_start as ⟨#Hinv, Hserial, Hst, Hfields, Hdone⟩
  unfold sending
  iunfold ownSerial at Hserial
  icases Hserial with ⟨%seen, %serial, Hc, Hp, %agrees, %isReceiving, %isAll⟩
  iunfold ownConn at Hp
  icases Hp with ⟨%pv, Hp, %same, Hdecoder, Hdates⟩
  wp_auto
  generalize isSized : Bool.or (!headOnly) (!decide (response.body = [])) = sized
  wp_join (v := #sized) at (if: _ then #true else _) with [headOnly body]
  · rw [← isSized]
    cases headOnly with
    | false => wp_auto; iframe; ipureintro; rfl
    | true =>
      wp_auto
      wp_apply wp_string_len as %small
      have isEmpty : decide (W64 (response.body.length : Int) = W64 0) =
          decide (response.body = []) := by
        rw [decide_eq_decide, ← List.length_eq_zero_iff]
        constructor <;> intro h <;> word
      iframe
      ipureintro
      rw [← isEmpty]
      rfl
  wp_apply wp_string_len as %bodySmall
  wp_apply wp_unixTime as %now -
  iunfold ownNotes at Hdates
  icases Hdates with ⟨Hdates, #Hnotes⟩
  wp_apply wp_dateCache_at $$ Hdates as Hdates
  ihave Hdates : (ownNotes pv.dates' pv.log' pv.moved' : IProp GF) $$ [Hdates]
  · unfold ownNotes
    iframe Hdates Hnotes
  wp_apply wp_h2ResponseFields (uint.nat now) response sized fields dq
    (by have := valid.1.2.1; omega) (by word) $$ Hfields as %section' ⟨Hsection, -⟩
  wp_apply hpack.wp_Encode $$ Hsection as -
  wp_bind (If _ _ _)
  iapply wp_wand (Φ := fun answer => iprop(⌜answer = executeVal⌝ ∗
    content_ptr ↦ (response.onWire (H2.RequestState.arrived request).method).body))
    $$ [status body content]
  · have onWire : (response.onWire (H2.RequestState.arrived request).method).body =
        if headOnly then [] else response.body := by
      unfold Response.onWire
      rw [isHead]
      simp only [decide_eq_true_eq]
    rw [onWire]
    cases headOnly with
    | true =>
      rw [ite_eq_left rfl]
      wp_auto
      iframe content
      ipureintro; rfl
    | false =>
      rw [ite_eq_right (by decide)]
      wp_auto
      wp_apply wp_noBody
      have Hno : Bool.or (decide (W64 (response.status : Int) = W64 204))
          (decide (W64 (response.status : Int) = W64 304)) = response.noBody := by
        rw [Response.noBody, Bool.eq_iff_iff]
        have := valid.1.2.1
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        constructor <;> rintro (h | h) <;> first | (left; word) | (right; word)
      rw [Hno]
      cases without : response.noBody with
      | true =>
        rw [valid.1.2.2 without]
        wp_auto
        iframe content
        ipureintro; rfl
      | false =>
        wp_auto
        iframe content
        ipureintro; rfl
  iintro %answer ⟨%isAnswer, content⟩
  subst isAnswer
  have isResponse := H2.isResponse_datedSection (method := (H2.RequestState.arrived request).method)
    (uint.nat now) valid sized
  generalize isAnswer : response.onWire (H2.RequestState.arrived request).method = answer
    at isResponse ⊢
  obtain ⟨server, maySend, next, started⟩ := agrees.sendHead isAll arrived
    (Hpack.encode_ok seen.state.peer.headerTableSize seen.state.server.encoder
      (H2.datedSection (uint.nat now) response sized)) (Hpack.encode_signals _ _ _) isResponse
  have isStream := agrees.isStream (kept := kept) (by rw [isAll]; simp)
  wp_auto
  ihave Hst : (st ↦ (⟨v.id', W64 1, v.ended', v.credit', v.sent', v.consumed', slice.nil,
    slice.nil, answer.body, null, v.large', v.malformed'⟩ : h2Stream) : IProp GF) $$ [Hst]
  · iexact Hst
  have sizes := agrees.sizes
  rw [keeps.id, same.maxFrame]
  wp_apply h2.wp_EncodeBlock kept.stream (decide (answer.body = []))
    (Hpack.encode (H2.datedSection (uint.nat now) response sized)) serial.maxFrame isStream
    ⟨by omega, by omega⟩
  have isNone : seen.state.server.responses kept.stream = .none := by
    have progress := (agrees.streams kept (by rw [isAll]; simp)).progress
    rw [arrived] at progress
    exact progress.2.1
  have right : KeepsStream (⟨W64 (kept.stream : Int), W64 1, v.ended', v.credit', v.sent',
      v.consumed', slice.nil, slice.nil, answer.body, null, v.large', v.malformed'⟩ : h2Stream)
      { kept with progress := H2.leftover request answer answer.body } :=
    { keeps with
      id := rfl
      consumedSmall := fun is => absurd (show W64 1 = W64 4 from is) (by decide)
      early := fun is => by
        unfold H2.leftover at is
        cases request with
        | ok request => split at is <;> exact is.elim
        | error why => exact flags why rfl }
  by_cases isEmpty : answer.body = []
  · rw [decide_true_of isEmpty]
    wp_auto
    iunfold owesAnswer at Hdone
    icases Hdone with ⟨%message, %mem, Howed⟩
    rw [decide_true_of isEmpty] at maySend
    wp_apply wp_h2Conn_write_parts config C W c p pv same.number seen octets heard _ server _
      maySend (some ⟨kept.stream, message, answer, true⟩)
      ⟨mem, by rw [isNone]; exact nofun, by
        rw [isNone]; exact H2.mayLeaveAfter_head _ rfl, fun _ => rfl⟩
      (fun _ same _ => by cases same; exact begins)
      $$ [$Hinv $Hc $Hp Howed] as %ok ⟨Hp, Hc⟩
    · unfold PartsContract.owes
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
    ihave Hserial : (ownSerial config C W c p streams receiving octets heard
        (front ++ { kept with progress := H2.leftover request answer answer.body } :: back) :
          IProp GF) $$ [Hc Hp Hdecoder Hdates]
    · iapply ownSerial_intro config C W c (seen := seen.withServer server) (same.keep config c _)
        next isReceiving rfl
      iframe
    rw [show H2.leftover request answer answer.body = .answered request from ite_eq_left isEmpty]
      at right ⊢
    wp_auto
    wp_apply wp_h2Conn_finish config C W c p st _ _ right ⟨_, rfl⟩ streams receiving octets heard front
      back $$ [$Hinv $Hserial $Hst] as %ok Hafter
    iapply HΦ
    cases ok with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    | true =>
      simp only [↓reduceIte]
      iexists _
      iexact Hafter
  · rw [decide_false_of isEmpty]
    rw [show H2.leftover request answer answer.body = .sending request answer answer.body from
      ite_eq_right isEmpty] at right next
    rw [decide_false_of isEmpty, show H2.lastPart kept.stream answer answer.body = [] from
      ite_eq_right isEmpty] at maySend
    wp_auto
    wp_apply wp_h2Conn_send config C W c p st streams receiving octets heard front back
      { kept with progress := .sending request answer answer.body } _ (fun _ => begins)
      $$ [$Hinv Hc Hp Hdecoder Hdates Hst Hdone] as %ok Hafter
    · isplitl [Hc Hp Hdecoder Hdates]
      · unfold ownAhead ownConn
        iexists seen, server, serial.keep (front ++
          { kept with progress := .sending request answer answer.body } :: back)
        iframe Hc
        isplitl
        · iexists pv
          iframe
          ipureintro; exact same.keep config c _
        ipureintro
        exact ⟨.inr ⟨request, answer, answer.body, H2.encodeBlock_some _ _ _ _, rfl, isNone, maySend, _, _, _,
          started isEmpty, isResponse⟩, next, isReceiving, rfl⟩
      iapply ownKept_intro config C W c right
      unfold ownProgress
      dsimp only
      iframe
      ipureintro
      refine ⟨rfl, rfl, ?_⟩
      rw [unsent, ← isAnswer]
      unfold Response.onWire
      dsimp only
      split
      · decide
      · omega
    iapply HΦ $$ Hafter

/-- `refuse` answers a message that the server refuses. -/
theorem wp_h2Conn_refuse (p st : Loc) (v : h2Stream) (kept : H2.Kept) (keeps : KeepsStream v kept)
    (streams : GoSlice) (receiving : Option H2.Unfinished) (octets : Bytes)
    (heard : List (Nat × Except Refusal Wandler.Request)) (front back : List H2.Kept)
    (why : Refusal) (arrived : kept.progress = .arrived (.error why)) (unsent : kept.sent = 0)
    (mem : (kept.stream, .error why) ∈ heard)
    (flags : v.ended' = false → why ≠ .malformed → kept.early = true) :
    {{ W.inv ∗
        ownSerial config C W c p streams receiving octets heard (front ++ kept :: back) ∗
        st ↦ v }}
      (App (App (Val (p @!! go.GoType.PointerType h2Conn.ty @!! go!"refuse")) (Val #st))
        (Val #(refusedWith why)))
    {{ (ok : Bool), RET #ok;
        if ok then ∃ kept,
          ownSerial config C W c p streams receiving octets heard (front ++ kept :: back) ∗
          ownKept config C W c heard st kept
        else True }} := by
  wp_start as ⟨#Hinv, Hserial, Hst⟩
  iunfold ownSerial at Hserial
  icases Hserial with ⟨%seen, %serial, Hc, Hp, %agrees, %isReceiving, %isAll⟩
  iunfold ownConn at Hp
  icases Hp with ⟨%pv, Hp, %same, Hdecoder, Hdates⟩
  ihave #Hlog := ownNotes_log $$ Hdates
  ihave #Hfields : (isH2Log pv.log' : IProp GF) $$ []
  · iexact Hlog
  iunfold isH2Log at Hfields
  icases Hfields with ⟨%log, %lock, -, -, #Hfunction, -⟩
  wp_auto
  wp_apply wp_refusedEntry as %e -
  wp_apply wp_h2Log_begin $$ Hlog
  ihave Hserial : (ownSerial config C W c p streams receiving octets heard
      (front ++ kept :: back) : IProp GF) $$ [Hc Hp Hdecoder Hdates]
  · iapply ownSerial_intro config C W c same agrees isReceiving isAll
    iframe
  wp_apply wp_refusal why
  -- `h2ResponseFields` adds the type, so the server passes the response without it.
  let bare : Response := { Response.refusal why with fields := [] }
  ihave Hnil : (slice.nil ↦* bare.fields.map Wandler.Field.toGo : IProp GF) $$ []
  · rw [show bare.fields.map Wandler.Field.toGo = [] from rfl]; iapply ownSlice_nil
  unfold refusedWith
  have marks : decide (W64 ((Response.refusal why).status : Int) = W64 400) = false →
      why ≠ .malformed := by
    rintro notMalformed rfl
    exact absurd notMalformed (by decide)
  generalize decide (W64 ((Response.refusal why).status : Int) = W64 400) = isMalformed at marks
  wp_apply wp_h2Conn_respond config C W c p st { v with malformed' := isMalformed } kept
    { keeps with early := fun answers => by rw [arrived] at answers; exact answers.elim }
    streams receiving octets heard front back (.error why) arrived unsent bare (by cases why <;> decide)
    slice.nil _ false rfl (.inr ⟨why, mem⟩) 
    (fun _ _ notEnded notMalformed => flags notEnded (marks notMalformed))
    $$ [$Hinv $Hserial $Hst $Hnil] as %ok Hafter
  · unfold owesAnswer
    iexists .error why
    isplitr
    · ipureintro; exact mem
    unfold StreamContract.owed
    ipureintro
    cases why <;> rfl
  iapply HΦ $$ Hafter

/-- `answer` has the message on a stream answered whose header section has the fields `fields`. If it
is a request that Wandler serves, a handler gets it: `answer` starts the goroutine of the handler,
with a part of the share of the connection, and the stream waits for it. -/
theorem wp_h2Conn_answer (R : Qp → IProp GF) [Fractional R] (total : Qp) (h : GoInterfaceOk)
    (p st l jobs : Loc) (v : h2Stream) (kept : H2.Kept) (keeps : KeepsStream v kept)
    (streams : GoSlice) (receiving : Option H2.Unfinished) (octets : Bytes)
    (heard : List (Nat × Except Refusal Wandler.Request)) (front back : List H2.Kept)
    (fields : List Wandler.Field) (content : Bytes)
    (isArrived : kept.progress = .arrived (H2.readRequest config.words fields content))
    (unsent : kept.sent = 0) (few : uint.nat v.consumed' ≤ 65535 + widened v.large')
    (notLong : Hpack.listSize fields ≤ config.words.head)
    (mem : (kept.stream, H2.readRequest config.words fields content) ∈ heard)
    (ended : v.ended' = true) :
    {{ W.inv ∗ isHandle R C W.parts c h l ∗
        structFieldRef h2Link go!"jobs" l ↦□ jobs ∗
        ownSerial config C W c p streams receiving octets heard (front ++ kept :: back) ∗
        st ↦ v ∗ v.fields' ↦* fields.map Wandler.Field.toHpack ∗ v.content' ↦* content ∗
        C.arrival (H2.arrivedEvent (tcpConn GF c)
          (kept.stream, H2.readRequest config.words fields content)) ∗ ownJobs W.body R total jobs }}
      (App (App (App (Val (p @!! go.GoType.PointerType h2Conn.ty @!! go!"answer")) (Val #st))
        (Val #l)) (Val #(interface.ok h)))
    {{ (ok : Bool), RET #ok; ownJobs W.body R total jobs ∗
        if ok then ∃ kept,
          ownSerial config C W c p streams receiving octets heard (front ++ kept :: back) ∗
          ownKept config C W c heard st kept
        else True }} := by
  wp_start as ⟨#Hinv, #Hhandle, #Hjobs, Hserial, Hst, Hfields, Hcontent, Hgiven, Hrunning⟩
  iunfold isHandle at Hhandle
  unfold handling
  iunfold ownSerial at Hserial
  icases Hserial with ⟨%seen, %serial, Hc, Hp, %agrees, %isReceiving, %isAll⟩
  iunfold ownConn at Hp
  icases Hp with ⟨%pv, Hp, %same, Hdecoder, Hdates⟩
  wp_auto
  wp_apply wp_bytes_to_string $$ Hcontent as -
  wp_apply wp_readH2Request config.words v.fields' fields false content pv.maxBody' (DFrac.own 1)
    (decide_false_of (by omega)).symm (by rw [same.maxBody]; rfl) $$ [Hfields]
    as %verdict %request Hr
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iexact Hfields
  generalize H2.readRequest config.words fields content = message at isArrived mem ⊢
  cases message with
  | error why =>
    ihave Hserial : (ownSerial config C W c p streams receiving octets heard
        (front ++ kept :: back) : IProp GF) $$ [Hc Hp Hdecoder Hdates]
    · iapply ownSerial_intro config C W c same agrees isReceiving isAll
      iframe
    iunfold arrived at Hr
    icases Hr with %isVerdict
    subst isVerdict
    rw [decide_false_of (refusedWith_ne_complete why)]
    wp_auto
    wp_apply wp_h2Conn_refuse config C W c p st v kept keeps streams receiving octets heard
      front back why isArrived unsent mem
      (fun notEnded _ => absurd (notEnded.symm.trans ended) (by decide))
      $$ [$Hinv $Hserial $Hst] as %ok Hafter
    iapply HΦ
    iframe Hrunning Hafter
  | ok r =>
    iunfold arrived at Hr
    icases Hr with ⟨%isVerdict, Hr⟩
    subst isVerdict
    iunfold ownRequest at Hr
    icases Hr with ⟨%reqFields, %-, Hr, HreqFields⟩
    ihave #Hlog := ownNotes_log $$ Hdates
    iunfold isH2Log at Hlog
    icases Hlog with ⟨%function, %lock, -, -, #Hfunction, -⟩
    wp_auto
    wp_apply wp_startEntry as %e -
    irename «$r0» => Hjob
    generalize «$r0_ptr» = job at *
    iStructNamed Hjob
    rw [show go!"HEAD" = ascii "HEAD" by decide]
    rw [show C.arrival (H2.arrivedEvent (tcpConn GF c) (kept.stream, .ok r)) =
      C.pre ⟨tcpConn GF c, kept.stream⟩ r from rfl]
    icases W.whole ⟨tcpConn GF c, kept.stream⟩ r $$ Hgiven with ⟨Hgiven, #Hbody, #Hparts⟩
    ipersist body
    imod ownJobs_hand W.body R total jobs job v.id' (decide (r.method = ascii "HEAD")) r
      $$ Hrunning stream headOnly [entry] [body]
      with ⟨%share, %running, #HisJob, #Hhanded, Hturn, Hturn', Hlent, Hrunning, Hclose⟩
    · iexists _; iexact entry
    · iexists _; iframe body Hbody
    wp_apply wp_mapInsert $$ Hrunning with Hrunning
    ihave Hrunning := Hclose $$ Hrunning
    have isStream : uint.nat v.id' = kept.stream := by
      rw [keeps.id]; have := keeps.stream; word
    wp_apply wp_fork $$ [Hr HreqFields Hgiven Hlent Hturn]
    · wp_apply Hhandle $$ [Hr HreqFields Hgiven $Hlent $Hturn]
      · iframe #
        rw [isStream]
        iframe Hparts Hgiven
        unfold ownRequest
        iexists reqFields, _
        iframe
      itrivial
    iapply HΦ $$ %true
    simp only [↓reduceIte]
    iframe Hrunning
    have right : KeepsStream (⟨v.id', W64 4, v.ended', v.credit', v.sent', v.consumed', slice.nil,
        slice.nil, [], job, v.large', v.malformed'⟩ : h2Stream) { kept with progress := .handling r } :=
      { keeps with
        consumedSmall := fun _ => few
        early := fun _ notEnded => absurd (notEnded.symm.trans ended) (by decide) }
    iexists { kept with progress := .handling r }
    isplitl [Hc Hp Hdecoder Hdates]
    · iapply ownSerial_intro config C W c (same.keep config c _) (agrees.hand isAll isArrived)
        isReceiving rfl
      iframe
    · iapply ownKept_intro config C W c right
      iframe Hst
      unfold ownProgress
      dsimp only
      isplitr
      · ipureintro; exact ⟨rfl, unsent, mem, rfl⟩
      iframe Hturn'
      iexists share
      iexact Hhanded

end github_com.iasakura.wandler

end proof

end Perennial
