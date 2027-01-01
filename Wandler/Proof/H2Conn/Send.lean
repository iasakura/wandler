/-
The methods of `h2Conn` (`h2conn.go`) that send. Each sends what the server may send by what it has
read, and then what the program keeps is right again (`ownSerial`). If a method returns false, a
write has failed or the server has ended the connection, and the caller closes it.
-/
module

public import Wandler.Proof.H2Conn.Keep
public import Wandler.Proof.H2Message
public import Wandler.Proof.Serve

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
variable (config : Config) (C : Contract GF) (γ : GName) (c : w64)

namespace github_com.iasakura.wandler

open github_com.mit_pdos.perennial.goose.model.strings (wp_string_len)
open github_com.iasakura.wandler.h2 (slice_to_word)

/-! ## The ends of streams -/

/-- `reset` ends a stream. -/
theorem wp_h2Conn_reset (p st : Loc) (v : h2Stream) (kept : H2.Kept) (keeps : KeepsStream v kept)
    (code : w64) (isCode : uint.nat code < 2 ^ 32) (streams : GoSlice)
    (receiving : Option H2.Unfinished) (octets : Bytes)
    (heard : List (Nat × Except Refusal Wandler.Request)) (front back : List H2.Kept) :
    {{ httpInvAllAt config.words H2.hpack γ C ∗
        ownSerial config C γ c p streams receiving octets heard (front ++ kept :: back) ∗ st ↦ v }}
      (App (App (Val (p @!! go.GoType.PointerType h2Conn.ty @!! go!"reset")) (Val #st))
        (Val #code))
    {{ (ok : Bool), RET #ok;
        if ok then
          ownSerial config C γ c p streams receiving octets heard
            (front ++ { kept with progress := .discarding } :: back) ∗
          ownKept config C c heard st { kept with progress := .discarding }
        else True }} := by
  wp_start as ⟨#Hinv, Hserial, Hst⟩
  wp_auto
  wp_apply wp_h2Conn_drop config C c p st v kept keeps heard $$ [$Hst] as Hst
  iunfold ownKept at Hst
  icases Hst with ⟨%w, Hst, %right, Hmessage⟩
  wp_auto
  iunfold ownSerial at Hserial
  icases Hserial with ⟨%seen, %serial, Hc, Hp, %agrees, %isReceiving, %isAll⟩
  iunfold ownConn at Hp
  icases Hp with ⟨%pv, Hp, %same, Hdecoder, Hdates⟩
  obtain ⟨server, maySend, next⟩ := agrees.sendReset isAll isCode
  have isStream := agrees.isStream (kept := kept) (by rw [isAll]; simp)
  wp_apply h2.wp_Encode_plain (.rstStream kept.stream (uint.nat code)) trivial
    ⟨isStream.1, isStream.2, isCode⟩ rfl (by
      unfold H2.Frame.toGo
      dsimp only
      rw [word_nat, right.id]
      rfl)
  wp_apply wp_h2Conn_write config C γ c p pv same.number seen octets heard _ server [] maySend
    $$ [$Hinv $Hc $Hp] as %ok ⟨Hp, Hc⟩
  · iapply BigSepL.bigSepL_nil.2; itrivial
  iapply HΦ
  cases ok with
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
  | true =>
    simp only [↓reduceIte]
    isplitl [Hc Hp Hdecoder Hdates]
    · iapply ownSerial_intro config C γ c (seen := seen.withServer server)
        (same.keep config c _) next isReceiving rfl
      iframe
    · iapply ownKept_intro config C c right
      iframe

/-- `grant` lets the client send more content. -/
theorem wp_h2Conn_grant (p : Loc) (id octets' : w64) (isStream : uint.nat id < 2 ^ 31)
    (isIncrement : octets' ≠ W64 0 ∧ uint.nat octets' < 2 ^ 31) (pv : h2Conn)
    (number : pv.number' = c) (seen : H2.Reading H2.hpack.Table) (octets : Bytes)
    (heard : List (Nat × Except Refusal Wandler.Request)) (serial : H2.Serial H2.hpack.Table)
    (agrees : serial.Agrees seen.state)
    (opened : uint.nat id = 0 ∨ H2.byClient (uint.nat id) ∧ uint.nat id ≤ serial.last) :
    {{ httpInvAllAt config.words H2.hpack γ C ∗
        ownHttp2 config.words H2.hpack C γ (tcpConn GF c) seen octets heard ∗ p ↦ pv }}
      (App (App (Val (p @!! go.GoType.PointerType h2Conn.ty @!! go!"grant")) (Val #id))
        (Val #octets'))
    {{ (ok : Bool), RET #ok; p ↦ pv ∗
        if ok then ownHttp2 config.words H2.hpack C γ (tcpConn GF c) seen octets heard
        else True }} := by
  wp_start as ⟨#Hinv, Hc, Hp⟩
  wp_auto
  have isIncrement : uint.nat octets' ≠ 0 ∧ uint.nat octets' < 2 ^ 31 :=
    ⟨fun h => isIncrement.1 (by word), isIncrement.2⟩
  wp_apply h2.wp_Encode_plain (.windowUpdate (uint.nat id) (uint.nat octets')) trivial
    ⟨isStream, isIncrement.1, isIncrement.2⟩ rfl (by
      unfold H2.Frame.toGo
      dsimp only
      rw [word_nat, word_nat]
      rfl)
  wp_apply wp_h2Conn_write config C γ c p pv number seen octets heard _ seen.state.server []
    (agrees.sendWindow isStream isIncrement opened) $$ [$Hinv $Hc $Hp] as %ok ⟨Hp, Hc⟩
  · iapply BigSepL.bigSepL_nil.2; itrivial
  iapply HΦ
  iframe Hp
  rw [show seen.withServer seen.state.server = seen from rfl]
  iexact Hc

/-- `finish` ends a stream after the last frame of its response. -/
theorem wp_h2Conn_finish (p st : Loc) (v : h2Stream) (kept : H2.Kept) (keeps : KeepsStream v kept)
    (streams : GoSlice) (receiving : Option H2.Unfinished) (octets : Bytes)
    (heard : List (Nat × Except Refusal Wandler.Request)) (front back : List H2.Kept) :
    {{ httpInvAllAt config.words H2.hpack γ C ∗
        ownSerial config C γ c p streams receiving octets heard
          (front ++ { kept with progress := .discarding } :: back) ∗ st ↦ v }}
      (App (Val (p @!! go.GoType.PointerType h2Conn.ty @!! go!"finish")) (Val #st))
    {{ (ok : Bool), RET #ok;
        if ok then
          ownSerial config C γ c p streams receiving octets heard
            (front ++ { kept with progress := .discarding } :: back) ∗
          ownKept config C c heard st { kept with progress := .discarding }
        else True }} := by
  wp_start as ⟨#Hinv, Hserial, Hst⟩
  iunfold ownSerial at Hserial
  icases Hserial with ⟨%seen, %serial, Hc, Hp, %agrees, %isReceiving, %isAll⟩
  iunfold ownConn at Hp
  icases Hp with ⟨%pv, Hp, %same, Hdecoder, Hdates⟩
  wp_auto
  wp_apply wp_SetReadDeadline
  ihave Hserial : (ownSerial config C γ c p streams receiving octets heard
      (front ++ { kept with progress := .discarding } :: back) : IProp GF)
    $$ [Hc Hp Hdecoder Hdates]
  · iapply ownSerial_intro config C γ c same agrees isReceiving isAll
    iframe
  cases isEnded : v.ended' with
  | true =>
    wp_auto
    wp_apply wp_h2Conn_drop config C c p st v kept keeps heard $$ [$Hst] as Hst
    iapply HΦ $$ %true
    simp only [↓reduceIte]
    iframe
  | false =>
    wp_auto
    wp_apply wp_h2Conn_reset config C γ c p st v { kept with progress := .discarding } { keeps with }
      (W64 0) (by decide) streams receiving octets heard front back $$ [$Hinv $Hserial $Hst]
      as %ok Hafter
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

/-- The server gives what the handler has returned with the last octets of the response, and keeps it
before that. -/
theorem completes_lastPart (heard : List (Nat × Except Refusal Wandler.Request)) (stream : Nat)
    (response : Response) (rest : Bytes) :
    C.completes (tcpConn GF c) heard (stream, .ended response) ⊢
      ([∗list] _k ↦ part ∈ H2.lastPart stream response rest,
        C.completes (tcpConn GF c) heard part) ∗
      if rest = [] then iprop(True)
      else C.completes (tcpConn GF c) heard (stream, .ended response) := by
  unfold H2.lastPart
  iintro Hdone
  split
  · isplitl
    · iapply BigSepL.bigSepL_singleton.2
      iexact Hdone
    · itrivial
  · iframe Hdone
    iapply BigSepL.bigSepL_nil.2
    itrivial

/-- `send` sends as much of the response of a stream as the windows allow. -/
theorem wp_h2Conn_send (p st : Loc) (streams : GoSlice)
    (receiving : Option H2.Unfinished) (octets : Bytes)
    (heard : List (Nat × Except Refusal Wandler.Request)) (front back : List H2.Kept)
    (kept : H2.Kept) :
    {{ httpInvAllAt config.words H2.hpack γ C ∗
        ownSerial config C γ c p streams receiving octets heard (front ++ kept :: back) ∗
        ownKept config C c heard st kept }}
      (App (Val (p @!! go.GoType.PointerType h2Conn.ty @!! go!"send")) (Val #st))
    {{ (ok : Bool), RET #ok;
        if ok then ∃ kept,
          ownSerial config C γ c p streams receiving octets heard (front ++ kept :: back) ∗
          ownKept config C c heard st kept
        else True }} := by
  wp_start as ⟨#Hinv, Hserial, Hst⟩
  unfold sending
  wp_auto
  ihave HI : (∃ kept, "Hserial" ∷ ownSerial config C γ c p streams receiving octets heard
      (front ++ kept :: back) ∗ "Hst" ∷ ownKept config C c heard st kept : IProp GF)
    $$ [Hserial Hst]
  · iexists kept; iframe
  clear kept
  wp_for HI
  iunfold ownKept at Hst
  icases Hst with ⟨%v, Hst, %keeps, Hmessage⟩
  wp_auto
  by_cases isSending : v.progress' = W64 1
  case neg =>
    rw [decide_false_of isSending, loop_false]
    wp_auto
    iapply HΦ $$ %true
    simp only [↓reduceIte]
    iexists kept
    iframe Hserial
    iapply ownKept_intro config C c keeps
    iframe
  rw [decide_true_of isSending, loop_true]
  obtain ⟨stream, credit, sent, progress⟩ := kept
  cases progress with
  | receiving fields content =>
    unfold ownProgress
    icases Hmessage with ⟨%right, -⟩
    exact absurd (right.1.symm.trans isSending) (by decide)
  | arrived request => unfold ownProgress; iexfalso; iexact Hmessage
  | discarding =>
    unfold ownProgress
    icases Hmessage with %right
    rw [isSending] at right
    exact absurd right (by cases v.ended' <;> decide)
  | sending request response rest =>
  iunfold ownProgress at Hmessage
  icases Hmessage with ⟨⟨-, %isRest, %inMemory⟩, Hdone⟩
  iunfold ownSerial at Hserial
  icases Hserial with ⟨%seen, %serial, Hc, Hp, %agrees, %isReceiving, %isAll⟩
  iunfold ownConn at Hp
  icases Hp with ⟨%pv, Hp, %same, Hdecoder, Hdates⟩
  wp_auto
  wp_apply wp_h2Conn_sendable config c p st pv v streams serial _ same keeps
    ⟨agrees.bounds.2, agrees.sizes.2⟩ $$ [$Hp $Hst] as %size ⟨Hp, Hst, %may⟩
  obtain ⟨isPart, fits, window, streamWindow⟩ := may
  by_cases blocked : size = W64 0
  · rw [decide_true_of blocked]
    wp_auto
    wp_for_post
    iapply HΦ $$ %true
    simp only [↓reduceIte]
    iexists _
    isplitl [Hc Hp Hdecoder Hdates]
    · iapply ownSerial_intro config C γ c same agrees isReceiving isAll
      iframe
    · iapply ownKept_intro config C c keeps
      unfold ownProgress
      dsimp only
      iframe
      ipureintro; exact ⟨isSending, isRest, inMemory⟩
  rw [decide_false_of blocked]
  wp_auto
  dsimp only at inMemory streamWindow
  subst isRest
  wp_apply wp_string_len as %Hl
  rw [slice_to_word (b := uint.nat size) (by word) (by omega)]
  wp_auto
  wp_apply wp_string_len as -
  rw [slice_from_word (k := uint.nat size) Hl (by word) (by omega) rfl]
  wp_auto
  have isLast : decide (size = W64 (v.rest'.length : Int)) =
      decide (v.rest'.drop (uint.nat size) = []) := decide_eq_decide.2 (by
    rw [List.drop_eq_nil_iff]; constructor <;> intro _ <;> word)
  rw [isLast]
  have positive : uint.nat size ≠ 0 := fun h => blocked (by word)
  obtain ⟨server, maySend, next⟩ := agrees.sendData isAll rfl isPart fits window
    (streamWindow positive)
  have isStream := agrees.isStream (kept := ⟨stream, credit, sent, .sending request response v.rest'⟩) (by rw [isAll]; simp)
  dsimp only at maySend isStream
  have maxFrame := agrees.sizes.2
  wp_apply h2.wp_Encode_plain
    (.data stream (decide (v.rest'.drop (uint.nat size) = [])) (v.rest'.take (uint.nat size)) none) rfl
    ⟨isStream.1, isStream.2, trivial⟩ rfl (by
      unfold H2.Frame.toGo
      dsimp only
      rw [keeps.id]
      simp [H2.dataLength])
  icases completes_lastPart C c heard stream response (v.rest'.drop (uint.nat size)) $$ Hdone
    with ⟨Hended, Hdone⟩
  wp_apply wp_h2Conn_write config C γ c p _ (by exact same.number) seen octets heard _ server _
    maySend $$ [$Hinv $Hc $Hp Hended] as %ok ⟨Hp, Hc⟩
  · iapply BigSepL.bigSepL_append.2
    iframe Hended
    unfold H2.dataPart
    split
    · iapply BigSepL.bigSepL_nil.2; itrivial
    · iapply BigSepL.bigSepL_singleton.2
      unfold Contract.completes
      itrivial
  cases ok with
  | false =>
    wp_auto
    wp_for_post
    iapply HΦ $$ %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    itrivial
  | true =>
  simp only [↓reduceIte]
  have right : KeepsStream
      { v with sent' := v.sent' + size, rest' := v.rest'.drop (uint.nat size) }
      ⟨stream, credit, sent + uint.nat size,
        H2.leftover request response (v.rest'.drop (uint.nat size))⟩ := by
    have isSent := keeps.sent
    have sentSmall := keeps.sentSmall
    have creditSmall := keeps.creditSmall
    dsimp only at isSent sentSmall creditSmall
    exact ⟨keeps.id, keeps.stream, keeps.credit, by dsimp only; word, by dsimp only; omega,
      by dsimp only; omega⟩
  have after : Keeps config c { pv with window' := pv.window' - size } streams
      { serial with
        window := serial.window - uint.nat size
        streams := front ++ ⟨stream, credit, sent + uint.nat size,
          H2.leftover request response (v.rest'.drop (uint.nat size))⟩ :: back } := by
    have isWindow := same.window
    have windowSmall := same.windowSmall
    exact { same with window := by dsimp only; word, windowSmall := by dsimp only; omega }
  ihave Hserial : (ownSerial config C γ c p streams receiving octets heard
      (front ++ ⟨stream, credit, sent + uint.nat size,
        H2.leftover request response (v.rest'.drop (uint.nat size))⟩ :: back) : IProp GF)
    $$ [Hc Hp Hdecoder Hdates]
  · iapply ownSerial_intro config C γ c (seen := seen.withServer server) after next isReceiving rfl
    iframe
  by_cases isEnd : v.rest'.drop (uint.nat size) = []
  · rw [decide_true_of isEnd]
    wp_auto
    rw [show H2.leftover request response (v.rest'.drop (uint.nat size)) = .discarding from
      ite_eq_left isEnd] at right ⊢
    wp_apply wp_h2Conn_finish config C γ c p st _ _ right streams receiving octets heard front back
      $$ [$Hinv $Hserial $Hst] as %ok Hafter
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
      wp_auto
      wp_for_post
      iframe
      iexists _
      iframe
  rw [decide_false_of isEnd]
  wp_auto
  rw [show H2.leftover request response (v.rest'.drop (uint.nat size)) =
    .sending request response (v.rest'.drop (uint.nat size)) from ite_eq_right isEnd] at right ⊢
  rw [ite_eq_right isEnd]
  wp_for_post
  iframe
  iexists _
  iframe Hserial
  iapply ownKept_intro config C c right
  unfold ownProgress
  dsimp only
  iframe
  ipureintro
  exact ⟨isSending, rfl, by rw [List.length_drop]; omega⟩

end github_com.iasakura.wandler

end proof

end Perennial
