/-
The methods of `h2Conn` (`h2conn.go`) for the frames that carry no part of a request: SETTINGS,
WINDOW_UPDATE and RST_STREAM, and for the errors that the reader of the frames finds. Each reads one
frame, and then what the program keeps is right again (`ownServed`). If a method returns false, a
write has failed or the server has ended the connection, and the caller closes it.
-/
module

public import Wandler.Proof.H2Conn.Send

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

/-! ## What the program keeps between two frames -/

/-- The program at `p` has done what the frames before `octets` demand. -/
def ownServed (p : Loc) (octets : Bytes) : IProp GF :=
  iprop(∃ (streams : GoSlice) (heard : List (Nat × Except Refusal Wandler.Request))
      (all : List H2.Kept),
    ownSerial config C W c p streams none octets heard all ∗
    ownStreams config C W c heard streams all)

theorem ownServed_put (p st : Loc) (octets : Bytes) (streams : GoSlice)
    (heard : List (Nat × Except Refusal Wandler.Request)) (front back : List H2.Kept)
    (kept : H2.Kept) :
    ownSerial config C W c p streams none octets heard (front ++ kept :: back) ∗
        ownKept config C W c heard st kept ∗ ownOthers config C W c heard streams st front back ⊢
      ownServed config C W c p octets := by
  iintro ⟨Hserial, Hst, Hothers⟩
  unfold ownServed
  iexists streams, heard, front ++ kept :: back
  iframe Hserial
  iapply ownOthers_put config C W c heard streams st front back kept
  iframe

/-- What the client allows to send changes no message. -/
theorem ownProgress_credit (heard : List (Nat × Except Refusal Wandler.Request)) (v : h2Stream)
    (kept : H2.Kept) (credit' : w64) (credit : Nat) (progress : H2.Progress) :
    ownProgress config C W c heard v kept progress ⊢
      ownProgress config C W c heard { v with credit' } { kept with credit } progress := by
  cases progress <;> exact BIBase.Entails.rfl

/-- The program has nothing more to do with a stream whose `progress` is `discarding`. -/
theorem ownProgress_discarding (heard : List (Nat × Except Refusal Wandler.Request)) (v : h2Stream)
    (kept : H2.Kept) (progress : H2.Progress) (isDiscarding : v.progress' = W64 2) :
    ownProgress config C W c heard v kept progress ⊢ ⌜progress = .discarding⌝ := by
  unfold ownProgress
  cases progress with
  | receiving fields content =>
    iintro ⟨%right, -⟩
    rw [isDiscarding] at right
    exact absurd right.1 (by decide)
  | arrived request => iintro H; iexfalso; iexact H
  | answered => iintro H; iexfalso; iexact H
  | handling request =>
    iintro ⟨%right, -⟩
    rw [isDiscarding] at right
    exact absurd right.1 (by decide)
  | streaming request soFar rest =>
    iintro ⟨%right, -⟩
    rw [isDiscarding] at right
    exact absurd right.1 (by decide)
  | sending request response rest =>
    iintro ⟨%right, -⟩
    rw [isDiscarding] at right
    exact absurd right.1 (by decide)
  | discarding => iintro -; ipureintro; rfl

/-- The server reads the piece `piece`, and keeps `after` of the connection. What it may answer after that
is `Step.still`. -/
theorem ownSerial_still {p : Loc} {v : h2Conn} {streams : GoSlice}
    {seen : H2.Reading H2.hpack.Table} {octets rest : Bytes}
    {heard : List (Nat × Except Refusal Wandler.Request)} {maxBlock : Nat} {piece : H2.Piece}
    (next : H2.nextStep maxBlock seen.receiving octets = .piece piece rest)
    {client : H2.ClientSide H2.hpack.Table}
    {arrived : Option (Nat × Except Refusal Wandler.Request)}
    (receives : H2.receive config.words H2.hpack seen.state piece = .next client arrived)
    {after : H2.Serial H2.hpack.Table} (keeps : Keeps config c v streams after)
    (agrees : after.Agrees { seen.state with client })
    (clear : ∀ stream, (H2.Step.piece piece rest).fills = some stream → W.Clear seen heard stream) :
    W.own (tcpConn GF c) seen octets heard ∗ p ↦ v ∗
        hpack.ownDecoder v.decoder' after.decoder ∗ ownNotes v.dates' v.log' v.moved' ⊢
      ownSerial config C W c p streams none rest
          (arrived.toList ++ (H2.Step.piece piece rest).still heard) after.streams ∗
        [∗list] _k ↦ request ∈ arrived.toList,
          C.arrival (H2.arrivedEvent (tcpConn GF c) request) := by
  iintro ⟨Hc, Hp, Hdecoder, Hdates⟩
  icases http2_piece config.words H2.hpack C W (tcpConn GF c) heard next receives clear $$ Hc
    with ⟨Hc, Hgiven⟩
  iframe Hgiven
  iapply ownSerial_intro config C W c (seen := seen.withClient client) keeps agrees rfl rfl
  iframe

/-- `ownSerial_still` for a piece that cuts no stream. -/
theorem ownSerial_piece {p : Loc} {v : h2Conn} {streams : GoSlice}
    {seen : H2.Reading H2.hpack.Table} {octets rest : Bytes}
    {heard : List (Nat × Except Refusal Wandler.Request)} {maxBlock : Nat} {piece : H2.Piece}
    (next : H2.nextStep maxBlock seen.receiving octets = .piece piece rest)
    {client : H2.ClientSide H2.hpack.Table}
    {arrived : Option (Nat × Except Refusal Wandler.Request)}
    (receives : H2.receive config.words H2.hpack seen.state piece = .next client arrived)
    {after : H2.Serial H2.hpack.Table} (keeps : Keeps config c v streams after)
    (agrees : after.Agrees { seen.state with client })
    (clear : ∀ stream, (H2.Step.piece piece rest).fills = some stream → W.Clear seen heard stream := by
      intro _ is; cases is)
    (whole : (H2.Step.piece piece rest).cuts = none := by rfl) :
    W.own (tcpConn GF c) seen octets heard ∗ p ↦ v ∗
        hpack.ownDecoder v.decoder' after.decoder ∗ ownNotes v.dates' v.log' v.moved' ⊢
      ownSerial config C W c p streams none rest (arrived.toList ++ heard) after.streams ∗
        [∗list] _k ↦ request ∈ arrived.toList,
          C.arrival (H2.arrivedEvent (tcpConn GF c) request) := by
  have step := ownSerial_still config C W c (p := p) next receives keeps agrees clear
  rwa [H2.Step.still_of_none whole] at step

/-! ## SETTINGS -/

omit [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] go_gctx in
/-- 6.5.2: what a setting does to the two settings that the server needs. -/
theorem settings_set (settings : H2.Settings) (identifier value : Nat) :
    (identifier = 2 → 1 < value →
      settings.set identifier value = .error .protocolError) ∧
    (identifier = 4 → 2 ^ 31 - 1 < value →
      settings.set identifier value = .error .flowControlError) ∧
    (identifier = 4 → value ≤ 2 ^ 31 - 1 →
      settings.set identifier value = .ok { settings with initialWindowSize := value }) ∧
    (identifier = 5 → value < 16384 ∨ 16777215 < value →
      settings.set identifier value = .error .protocolError) ∧
    (identifier = 5 → 16384 ≤ value ∧ value ≤ 16777215 →
      settings.set identifier value = .ok { settings with maxFrameSize := value }) ∧
    ((identifier = 2 → value ≤ 1) → identifier ≠ 4 → identifier ≠ 5 →
      ∃ next, settings.set identifier value = .ok next ∧
        next.initialWindowSize = settings.initialWindowSize ∧
        next.maxFrameSize = settings.maxFrameSize) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl h; simp [H2.Settings.set]; omega
  · rintro rfl h; simp [H2.Settings.set]; omega
  · rintro rfl h; simp [H2.Settings.set]; omega
  · rintro rfl h; simp [H2.Settings.set]; omega
  · rintro rfl h; simp [H2.Settings.set]; omega
  · intro two four five
    unfold H2.Settings.set
    split
    · exact ⟨_, rfl, rfl, rfl⟩
    · rw [ite_eq_left (two rfl)]; exact ⟨_, rfl, rfl, rfl⟩
    · exact ⟨_, rfl, rfl, rfl⟩
    · exact absurd rfl four
    · exact absurd rfl five
    · exact ⟨_, rfl, rfl, rfl⟩
    · exact ⟨_, rfl, rfl, rfl⟩

omit [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] go_gctx in
theorem settings_setAll_ok {settings next : H2.Settings} {identifier value : Nat}
    {rest : List (Nat × Nat)} (isNext : settings.set identifier value = .ok next) :
    settings.setAll ((identifier, value) :: rest) = next.setAll rest := by
  rw [H2.Settings.setAll, isNext]

omit [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] go_gctx in
theorem settings_setAll_error {settings : H2.Settings} {identifier value : Nat}
    {rest : List (Nat × Nat)} {code : H2.ErrorCode}
    (isError : settings.set identifier value = .error code) :
    settings.setAll ((identifier, value) :: rest) = .error code := by
  rw [H2.Settings.setAll, isError]

set_option hygiene false in
/-- Ends the body of the loop of `applySettings`, after which the settings are `next`. -/
local macro "next_setting" next:term:max isNext:term:max : tactic =>
  `(tactic| (
    wp_for_post
    iframe
    iexists before ++ [(id, value)], after, $next, _
    rw [show W64 (before.length : Int) + W64 1 =
      W64 ((before ++ [(id, value)]).length : Int) by
        simp only [List.length_append, List.length_singleton]; word]
    iframe
    ipureintro
    exact ⟨by simp, H2.Settings.set_allowed allowed $isNext,
      by rw [same, settings_setAll_ok $isNext]⟩))

/-- `applySettings` computes `H2.Settings.setAll`. -/
theorem wp_applySettings (s : GoSlice) (list : List (Nat × Nat)) (dq : DFrac)
    (fits : ∀ setting ∈ list, setting.1 < 2 ^ 16 ∧ setting.2 < 2 ^ 32) (settings : H2.Settings)
    (allowed : settings.Allowed) :
    {{ (s ↦*{dq} list.map H2.settingToGo : IProp GF) }}
      (App (App (App (Val (@! applySettings)) (Val #s))
        (Val #(W64 (settings.initialWindowSize : Int))))
        (Val #(W64 (settings.maxFrameSize : Int))))
    {{ (initial maxFrame code : w64), RET (PairV (PairV #initial #maxFrame) #code);
        ⌜match settings.setAll list with
          | .ok next => code = W64 0 ∧ initial = W64 (next.initialWindowSize : Int) ∧
              maxFrame = W64 (next.maxFrameSize : Int)
          | .error _ => code ≠ W64 0 ∧ uint.nat code < 2 ^ 32⌝ }} := by
  wp_start as Hs
  wp_auto
  ihave %Hlen := ownSlice_len $$ Hs
  rw [List.length_map] at Hlen
  ihave HI : (∃ (before after : List (Nat × Nat)) (now : H2.Settings) (setting : h2.Setting),
      "i" ∷ i_ptr ↦ W64 (before.length : Int) ∗ "setting" ∷ setting_ptr ↦ setting ∗
      "initial" ∷ initial_ptr ↦ W64 (now.initialWindowSize : Int) ∗
      "maxFrame" ∷ maxFrame_ptr ↦ W64 (now.maxFrameSize : Int) ∗
      "%Hsplit" ∷ ⌜list = before ++ after ∧ now.Allowed ∧
        settings.setAll list = now.setAll after⌝ : IProp GF)
    $$ [i setting initial maxFrame]
  · iexists [], list, settings, _
    iframe
    ipureintro; exact ⟨rfl, allowed, rfl⟩
  clear allowed
  wp_for HI
  obtain ⟨rfl, allowed, same⟩ := Hsplit
  cases after with
  | nil =>
    simp only [List.append_nil] at Hlen same ⊢
    rw [decide_false_of (P := sint.Z (W64 (before.length : Int)) < sint.Z s.len) (by word),
      ite_eq_right (by simp), ite_eq_right (by simp)]
    wp_auto
    iapply HΦ
    ipureintro
    rw [same]
    exact ⟨rfl, rfl, rfl⟩
  | cons element after =>
  obtain ⟨id, value⟩ := element
  simp only [List.length_append, List.length_cons] at Hlen
  rw [decide_true_of (P := sint.Z (W64 (before.length : Int)) < sint.Z s.len) (by word),
    ite_eq_left rfl]
  wp_auto
  have Hi : sint.Z (W64 (before.length : Int)) = (before.length : Int) := by word
  rw [ite_eq_left (by word)]
  wp_apply wp_load_slice_index s _ _ _ (H2.settingToGo (id, value)) (by omega) $$ [Hs] as Hs
  · iframe Hs
    ipureintro
    rw [Hi]; simp
  have small := fits (id, value) (by simp)
  dsimp only at small
  obtain ⟨badPush, badWindow, window, badFrame, frame, other⟩ := settings_set now id value
  unfold H2.settingToGo maxWindow
  dsimp only
  by_cases two : id = 2
  · rw [decide_true_of (show W64 (id : Int) = W64 2 by rw [two]; rfl)]
    wp_auto
    by_cases large : 1 < value
    · rw [decide_true_of (by word)]
      wp_auto
      wp_for_post
      iapply HΦ
      ipureintro
      rw [same, settings_setAll_error (badPush two large)]
      decide
    · rw [decide_false_of (by word)]
      obtain ⟨next, isNext, sameWindow, sameFrame⟩ :=
        other (fun _ => by omega) (by omega) (by omega)
      wp_auto
      rw [decide_false_of (show ¬ W64 (id : Int) = W64 4 by word)]
      wp_auto
      rw [decide_false_of (show ¬ W64 (id : Int) = W64 5 by word)]
      wp_auto
      rw [← sameWindow, ← sameFrame]
      next_setting next isNext
  rw [decide_false_of (show ¬ W64 (id : Int) = W64 2 by word)]
  wp_auto
  by_cases four : id = 4
  · rw [decide_true_of (show W64 (id : Int) = W64 4 by rw [four]; rfl)]
    wp_auto
    by_cases large : 2 ^ 31 - 1 < value
    · rw [decide_true_of (by word)]
      wp_auto
      wp_for_post
      iapply HΦ
      ipureintro
      rw [same, settings_setAll_error (badWindow four large)]
      decide
    · rw [decide_false_of (by word)]
      wp_auto
      rw [decide_false_of (show ¬ W64 (id : Int) = W64 5 by word)]
      wp_auto
      next_setting { now with initialWindowSize := value } (window four (by omega))
  rw [decide_false_of (show ¬ W64 (id : Int) = W64 4 by word)]
  wp_auto
  by_cases five : id = 5
  · rw [decide_true_of (show W64 (id : Int) = W64 5 by rw [five]; rfl)]
    wp_auto
    by_cases below : value < 16384
    · rw [decide_true_of (by word)]
      wp_auto
      wp_for_post
      iapply HΦ
      ipureintro
      rw [same, settings_setAll_error (badFrame five (.inl below))]
      decide
    rw [decide_false_of (by word)]
    wp_auto
    by_cases above : 16777215 < value
    · rw [decide_true_of (by word)]
      wp_auto
      wp_for_post
      iapply HΦ
      ipureintro
      rw [same, settings_setAll_error (badFrame five (.inr above))]
      decide
    · rw [decide_false_of (by word)]
      wp_auto
      next_setting { now with maxFrameSize := value } (frame five ⟨by omega, by omega⟩)
  rw [decide_false_of (show ¬ W64 (id : Int) = W64 5 by word)]
  obtain ⟨next, isNext, sameWindow, sameFrame⟩ := other (fun h => absurd h two) four five
  wp_auto
  rw [← sameWindow, ← sameFrame]
  next_setting next isNext

/-- `receiveSettings` applies the settings of the client, and acknowledges them. -/
theorem wp_h2Conn_receiveSettings (p : Loc) (streams s : GoSlice) (list : List (Nat × Nat))
    (fits : ∀ setting ∈ list, setting.1 < 2 ^ 16 ∧ setting.2 < 2 ^ 32)
    {seen : H2.Reading H2.hpack.Table} {octets rest : Bytes}
    (heard : List (Nat × Except Refusal Wandler.Request)) {maxBlock : Nat}
    (next : H2.nextStep maxBlock seen.receiving octets = .piece (.frame (.settings list)) rest)
    {serial : H2.Serial H2.hpack.Table} (agrees : serial.Agrees seen.state) :
    {{ W.inv ∗
        W.own (tcpConn GF c) seen octets heard ∗
        ownConn config c p streams serial ∗ ownStreams config C W c heard streams serial.streams ∗
        s ↦* list.map H2.settingToGo }}
      (App (Val (p @!! go.GoType.PointerType h2Conn.ty @!! go!"receiveSettings")) (Val #s))
    {{ (ok : Bool), RET #ok; if ok then ownServed config C W c p rest else True }} := by
  wp_start as ⟨#Hinv, Hc, Hp, Hstreams, Hs⟩
  iunfold ownConn at Hp
  icases Hp with ⟨%pv, Hp, %same, Hdecoder, Hdates⟩
  have bounds := agrees.bounds
  have sizes := agrees.sizes
  have isLast := same.last
  wp_auto
  rw [same.initial, same.maxFrame, ← agrees.initial, ← agrees.maxFrame]
  wp_apply wp_applySettings s list _ fits (seen.state.client.settings.getLastD {})
    ⟨by rw [agrees.initial]; exact bounds.2, by rw [agrees.maxFrame]; exact sizes⟩ $$ Hs
    as %initial %maxFrame %code %result
  cases isNext : (seen.state.client.settings.getLastD {}).setAll list with
  | error wrong =>
    rw [isNext] at result
    dsimp only at result
    rw [decide_false_of result.1]
    wp_auto
    wp_apply wp_h2Conn_goaway config C W c p pv same.number code result.2 seen octets
      heard serial agrees same.last $$ [$Hinv $Hc $Hp]
    iapply HΦ $$ %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    itrivial
  | ok settings =>
    rw [isNext] at result
    dsimp only at result
    obtain ⟨rfl, rfl, rfl⟩ := result
    obtain ⟨client, receives, new, after⟩ := agrees.settings (limits := config.words) isNext
    obtain ⟨server, maySend, acknowledged⟩ := H2.Serial.Agrees.sendSettingsAck
      (state := { seen.state with client }) agrees.greeted new after
    icases http2_piece config.words H2.hpack C W (tcpConn GF c) heard next receives
      (fun _ is => by cases is) $$ Hc with ⟨Hc, -⟩
    rw [Option.toList_none, List.nil_append, H2.Step.still_of_none rfl, decide_true_of rfl]
    wp_auto
    wp_apply h2.wp_Encode_plain .settingsAck trivial trivial rfl
      (by unfold H2.Frame.toGo; rfl)
    wp_apply wp_h2Conn_write config C W c p _ (by exact same.number) (seen.withClient client) rest
      heard _ server maySend $$ [$Hinv $Hc $Hp] as %ok ⟨Hp, Hc⟩
    cases ok with
    | false =>
      wp_auto
      iapply HΦ $$ %false
      simp only [Bool.false_eq_true, ↓reduceIte]
      itrivial
    | true =>
    simp only [↓reduceIte]
    wp_auto
    have right : Keeps config c
        { pv with
          started' := true, initial' := W64 (settings.initialWindowSize : Int)
          maxFrame' := W64 (settings.maxFrameSize : Int) } streams
        { serial with
          started := true, initial := settings.initialWindowSize
          maxFrame := settings.maxFrameSize } :=
      { same with started := rfl, initial := rfl, maxFrame := rfl }
    wp_apply wp_h2Conn_sendAll config C W c p streams none rest heard serial.streams
      $$ [$Hinv Hc Hp Hdecoder Hdates $Hstreams] as %ok Hafter
    · iapply ownSerial_intro config C W c (seen := (seen.withClient client).withServer server)
        (receiving := none) (all := serial.streams) right acknowledged rfl rfl
      iframe
    iapply HΦ
    cases ok with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    | true =>
      simp only [↓reduceIte]
      icases Hafter with ⟨%all, Hserial, Hstreams⟩
      unfold ownServed
      iexists streams, heard, all
      iframe

/-! ## WINDOW_UPDATE -/

/-- `receiveWindowUpdate` lets the server send more content. -/
theorem wp_h2Conn_receiveWindowUpdate (p : Loc) (streams s : GoSlice) (stream increment : Nat)
    (fits : stream < 2 ^ 31 ∧ increment ≠ 0 ∧ increment < 2 ^ 31)
    {seen : H2.Reading H2.hpack.Table} {octets rest : Bytes}
    (heard : List (Nat × Except Refusal Wandler.Request)) {maxBlock : Nat}
    (next : H2.nextStep maxBlock seen.receiving octets =
      .piece (.frame (.windowUpdate stream increment)) rest)
    {serial : H2.Serial H2.hpack.Table} (agrees : serial.Agrees seen.state)
    (started : serial.started = true) :
    {{ W.inv ∗
        W.own (tcpConn GF c) seen octets heard ∗
        ownConn config c p streams serial ∗ ownStreams config C W c heard streams serial.streams }}
      (App (Val (p @!! go.GoType.PointerType h2Conn.ty @!! go!"receiveWindowUpdate"))
        (Val #((H2.Frame.windowUpdate stream increment).toGo s)))
    {{ (ok : Bool), RET #ok; if ok then ownServed config C W c p rest else True }} := by
  wp_start as ⟨#Hinv, Hc, Hp, Hstreams⟩
  iunfold ownConn at Hp
  icases Hp with ⟨%pv, Hp, %same, Hdecoder, Hdates⟩
  have bounds := agrees.bounds
  have sizes := agrees.sizes
  have isLast := same.last
  have isWindow := same.window
  have windowSmall := same.windowSmall
  have isInitial := same.initial
  unfold H2.Frame.toGo maxWindow
  dsimp only
  wp_auto
  by_cases connection : stream = 0
  · rw [decide_true_of (show W64 (stream : Int) = W64 0 by rw [connection]; rfl)]
    subst connection
    wp_auto
    by_cases large : 2 ^ 31 - 1 < serial.window + increment
    · rw [decide_true_of (by word)]
      wp_auto
      wp_apply wp_h2Conn_goaway config C W c p pv same.number _ (by decide) seen octets
        heard serial agrees same.last $$ [$Hinv $Hc $Hp]
      iapply HΦ $$ %false
      simp only [Bool.false_eq_true, ↓reduceIte]
      itrivial
    rw [decide_false_of (by word)]
    wp_auto
    obtain ⟨client, receives, after⟩ := agrees.connectionWindow (limits := config.words) started
      (increment := increment) (window := serial.window + increment) (Nat.le_refl _)
    have right : Keeps config c { pv with window' := pv.window' + W64 (increment : Int) } streams
        { serial with window := serial.window + increment } :=
      { same with window := by dsimp only; word, windowSmall := by dsimp only; omega }
    icases ownSerial_piece config C W c next receives right after $$ [$Hc $Hp $Hdecoder $Hdates]
      with ⟨Hserial, -⟩
    rw [Option.toList_none, List.nil_append]
    wp_apply wp_h2Conn_sendAll config C W c p streams none rest heard serial.streams
      $$ [$Hinv $Hserial $Hstreams] as %ok Hafter
    iapply HΦ
    cases ok with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    | true =>
      simp only [↓reduceIte]
      icases Hafter with ⟨%all, Hserial, Hstreams⟩
      unfold ownServed
      iexists streams, heard, all
      iframe
  rw [decide_false_of (show ¬ W64 (stream : Int) = W64 0 by word)]
  wp_auto
  wp_apply wp_h2Conn_isIdle p pv _ $$ Hp as Hp
  rw [show uint.nat (W64 (stream : Int)) = stream by word,
    show uint.nat pv.last' = serial.last by word]
  by_cases opened : H2.byClient stream ∧ stream ≤ serial.last
  case neg =>
    rw [decide_false_of opened]
    wp_auto
    wp_apply wp_h2Conn_goaway config C W c p pv same.number _ (by decide) seen octets
      heard serial agrees same.last $$ [$Hinv $Hc $Hp]
    iapply HΦ $$ %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    itrivial
  rw [decide_true_of opened]
  wp_auto
  rw [← same.streams]
  wp_apply wp_h2Conn_find config C W c p pv _ serial.streams heard $$ [$Hp $Hstreams]
    as %st ⟨Hp, Hfound⟩
  rw [show uint.nat (W64 (stream : Int)) = stream by word]
  icases Hfound with (⟨⟨%isNull, %absent⟩, Hstreams⟩ | ⟨%front, %kept, %back, %found, Hst, Hothers⟩)
  · subst isNull
    wp_auto
    obtain ⟨client, receives, after⟩ := agrees.windowElsewhere (limits := config.words) started
      (increment := increment) opened absent
    icases ownSerial_piece config C W c next receives same after $$ [$Hc $Hp $Hdecoder $Hdates]
      with ⟨Hserial, -⟩
    rw [Option.toList_none, List.nil_append, same.streams]
    iapply HΦ $$ %true
    simp only [↓reduceIte]
    unfold ownServed
    iexists streams, heard, serial.streams
    iframe
  obtain ⟨notNull, isAt, rfl⟩ := found
  iunfold ownKept at Hst
  icases Hst with ⟨%v, Hst, %keeps, Hmessage⟩
  have isCredit := keeps.credit
  have creditSmall := keeps.creditSmall
  have isSent := keeps.sent
  have sentSmall := keeps.sentSmall
  rw [decide_false_of notNull]
  unfold discarding
  wp_auto
  obtain ⟨client, receives, after⟩ := agrees.streamWindow (limits := config.words) started isAt
    (increment := increment) (credit := kept.credit) (by omega)
  by_cases isDiscarding : v.progress' = W64 2
  · rw [decide_true_of isDiscarding]
    wp_auto
    icases ownSerial_piece config C W c next receives (same.keep config c _) after
      $$ [$Hc $Hp $Hdecoder $Hdates] with ⟨Hserial, -⟩
    rw [Option.toList_none, List.nil_append, same.streams]
    iapply HΦ $$ %true
    simp only [↓reduceIte]
    iapply ownServed_put config C W c p st rest streams heard front back kept
    iframe Hserial Hothers
    iapply ownKept_intro config C W c keeps
    iframe
  rw [decide_false_of isDiscarding]
  wp_auto
  by_cases large : 2 ^ 31 - 1 + kept.sent < serial.initial + kept.credit + increment
  · rw [decide_true_of (by word)]
    wp_auto
    icases ownSerial_piece config C W c next receives (same.keep config c _) after
      $$ [$Hc $Hp $Hdecoder $Hdates] with ⟨Hserial, -⟩
    rw [Option.toList_none, List.nil_append, same.streams]
    wp_apply wp_h2Conn_reset config C W c p st v kept keeps _ (by decide)
      (fun refused => absurd refused (by decide)) (fun none => absurd none (by decide)) streams none
      rest heard front back $$ [$Hinv $Hserial $Hst] as %ok Hafter
    iapply HΦ
    cases ok with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    | true =>
      simp only [↓reduceIte]
      icases Hafter with ⟨Hserial, Hst⟩
      iapply ownServed_put config C W c p st rest streams heard front back _
      iframe
  rw [decide_false_of (by word)]
  wp_auto
  clear client receives after
  obtain ⟨client, receives, after⟩ := agrees.streamWindow (limits := config.words) started isAt
    (increment := increment) (credit := kept.credit + increment) (Nat.le_refl _)
  icases ownSerial_piece config C W c next receives (same.keep config c _) after
    $$ [$Hc $Hp $Hdecoder $Hdates] with ⟨Hserial, -⟩
  rw [Option.toList_none, List.nil_append, same.streams]
  have right : KeepsStream { v with credit' := v.credit' + W64 (increment : Int) }
      { kept with credit := kept.credit + increment } :=
    { keeps with credit := by dsimp only; word, creditSmall := by dsimp only; omega }
  ihave Hserial := (ownAhead_nothing config C W c p streams none rest heard _
    { kept with credit := kept.credit + increment }).1 $$ Hserial
  wp_apply wp_h2Conn_send config C W c p st streams none rest heard front back _ _ (fun no => absurd rfl no)
    $$ [$Hinv $Hserial Hst Hmessage] as %ok Hafter
  · iapply ownKept_intro config C W c right
    iframe Hst
    iapply ownProgress_credit config C W c heard v kept _ _ kept.progress $$ Hmessage
  iapply HΦ
  cases ok with
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
  | true =>
    simp only [↓reduceIte]
    icases Hafter with ⟨%kept, Hserial, Hst⟩
    iapply ownServed_put config C W c p st rest streams heard front back _
    iframe

/-! ## RST_STREAM -/

omit [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] go_gctx in
/-- The program keeps a stream once. -/
theorem others_of_nodup {front back : List H2.Kept} {kept : H2.Kept}
    (nodup : ((front ++ kept :: back).map (·.stream)).Nodup) :
    ∀ other ∈ front ++ back, other.stream ≠ kept.stream := by
  intro other mem same
  rw [List.map_append, List.map_cons, List.nodup_append] at nodup
  obtain ⟨-, later, apart⟩ := nodup
  rcases List.mem_append.1 mem with isFront | isBack
  · exact apart _ (List.mem_map_of_mem isFront) _ List.mem_cons_self same
  · exact (List.nodup_cons.1 later).1 (same ▸ List.mem_map_of_mem isBack)

/-- `receiveReset` ends a stream. -/
theorem wp_h2Conn_receiveReset (p : Loc) (streams s : GoSlice) (stream code : Nat)
    (fits : stream < 2 ^ 31)
    {seen : H2.Reading H2.hpack.Table} {octets rest : Bytes}
    (heard : List (Nat × Except Refusal Wandler.Request)) {maxBlock : Nat}
    (next : H2.nextStep maxBlock seen.receiving octets =
      .piece (.frame (.rstStream stream code)) rest)
    {serial : H2.Serial H2.hpack.Table} (agrees : serial.Agrees seen.state)
    (started : serial.started = true) :
    {{ W.inv ∗
        W.own (tcpConn GF c) seen octets heard ∗
        ownConn config c p streams serial ∗ ownStreams config C W c heard streams serial.streams }}
      (App (Val (p @!! go.GoType.PointerType h2Conn.ty @!! go!"receiveReset"))
        (Val #((H2.Frame.rstStream stream code).toGo s)))
    {{ (ok : Bool), RET #ok; if ok then ownServed config C W c p rest else True }} := by
  wp_start as ⟨#Hinv, Hc, Hp, Hstreams⟩
  iunfold ownConn at Hp
  icases Hp with ⟨%pv, Hp, %same, Hdecoder, Hdates⟩
  have bounds := agrees.bounds
  have isLast := same.last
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
    wp_apply wp_h2Conn_goaway config C W c p pv same.number _ (by decide) seen octets
      heard serial agrees same.last $$ [$Hinv $Hc $Hp]
    iapply HΦ $$ %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    itrivial
  rw [decide_true_of opened]
  wp_auto
  rw [← same.streams]
  wp_apply wp_h2Conn_find config C W c p pv _ serial.streams heard $$ [$Hp $Hstreams]
    as %st ⟨Hp, Hfound⟩
  rw [show uint.nat (W64 (stream : Int)) = stream by word]
  icases Hfound with (⟨⟨%isNull, %absent⟩, Hstreams⟩ | ⟨%front, %kept, %back, %found, Hst, Hothers⟩)
  · subst isNull
    wp_auto
    obtain ⟨client, receives, after⟩ := agrees.resetElsewhere (limits := config.words) started
      code opened absent
    icases ownSerial_still config C W c next receives same after (fun _ is => by cases is)
      $$ [$Hc $Hp $Hdecoder $Hdates] with ⟨Hserial, -⟩
    rw [Option.toList_none, List.nil_append, same.streams,
      show (H2.Step.piece (.frame (.rstStream stream code)) rest).still heard =
        heard.filter fun message => message.1 ≠ stream from rfl]
    iapply HΦ $$ %true
    simp only [↓reduceIte]
    unfold ownServed
    iexists streams, _, serial.streams
    iframe Hserial
    iapply ownStreams_forget config C W c stream streams serial.streams absent $$ Hstreams
  obtain ⟨notNull, isAt, rfl⟩ := found
  iunfold ownKept at Hst
  icases Hst with ⟨%v, Hst, %keeps, -⟩
  rw [decide_false_of notNull]
  wp_auto
  obtain ⟨client, receives, after⟩ := agrees.resetByClient (limits := config.words) started isAt
    code
  icases ownSerial_still config C W c next receives (same.keep config c _) after
    (fun _ is => by cases is) $$ [$Hc $Hp $Hdecoder $Hdates] with ⟨Hserial, -⟩
  rw [Option.toList_none, List.nil_append, same.streams,
    show (H2.Step.piece (.frame (.rstStream kept.stream code)) rest).still heard =
      heard.filter fun message => message.1 ≠ kept.stream from rfl]
  wp_apply wp_h2Conn_drop config C W c p st { v with ended' := true } kept
    { keeps with early := fun _ no => Bool.noConfusion no } streams
    none rest (heard.filter fun message => message.1 ≠ kept.stream) _ $$ [$Hserial $Hst]
    as ⟨Hserial, Hst⟩
  iapply HΦ $$ %true
  simp only [↓reduceIte]
  ihave Hothers := ownOthers_forget config C W c kept.stream streams st front back
    (others_of_nodup (by rw [← isAt]; exact agrees.nodup)) $$ Hothers
  iapply ownServed_put config C W c p st rest streams _ front back _
  iframe

/-! ## Errors in the frames -/

/-- `fail` ends the connection for an error of the connection. -/
theorem wp_h2Conn_fail_connection (p : Loc) (streams : GoSlice) (code : H2.ErrorCode)
    (seen : H2.Reading H2.hpack.Table) (octets : Bytes)
    (heard : List (Nat × Except Refusal Wandler.Request)) {serial : H2.Serial H2.hpack.Table}
    (agrees : serial.Agrees seen.state) :
    {{ W.inv ∗
        W.own (tcpConn GF c) seen octets heard ∗
        ownConn config c p streams serial }}
      (App (Val (p @!! go.GoType.PointerType h2Conn.ty @!! go!"fail"))
        (Val #(H2.Error.connection code).toGo))
    {{ RET #false; (True : IProp GF) }} := by
  wp_start as ⟨#Hinv, Hc, Hp⟩
  iunfold ownConn at Hp
  icases Hp with ⟨%pv, Hp, %same, -, -⟩
  have bounds := agrees.bounds
  have isLast := same.last
  unfold H2.Error.toGo H2.ErrorCode.toGo
  dsimp only
  wp_auto
  wp_apply wp_h2Conn_goaway config C W c p pv same.number _
    (by cases code <;> decide) seen octets heard serial agrees same.last $$ [$Hinv $Hc $Hp]
  iapply HΦ
  itrivial

/-- `fail` ends a stream for an error of the stream. The frame is read. -/
theorem wp_h2Conn_fail_stream (p : Loc) (streams : GoSlice) (stream : Nat)
    (fits : stream ≠ 0 ∧ stream < 2 ^ 31) (code : H2.ErrorCode)
    {seen : H2.Reading H2.hpack.Table} {octets rest : Bytes}
    (heard : List (Nat × Except Refusal Wandler.Request)) {maxBlock : Nat}
    (next : H2.nextStep maxBlock seen.receiving octets = .streamError stream code rest)
    {serial : H2.Serial H2.hpack.Table} (agrees : serial.Agrees seen.state) :
    {{ W.inv ∗
        W.own (tcpConn GF c) seen octets heard ∗
        ownConn config c p streams serial ∗ ownStreams config C W c heard streams serial.streams }}
      (App (Val (p @!! go.GoType.PointerType h2Conn.ty @!! go!"fail"))
        (Val #(H2.Error.stream stream code).toGo))
    {{ (ok : Bool), RET #ok; if ok then ownServed config C W c p rest else True }} := by
  wp_start as ⟨#Hinv, Hc, Hp, Hstreams⟩
  iunfold ownConn at Hp
  icases Hp with ⟨%pv, Hp, %same, Hdecoder, Hdates⟩
  have bounds := agrees.bounds
  have isLast := same.last
  have isCode : uint.nat (W64 (code.toNat : Int)) < 2 ^ 32 := by cases code <;> decide
  have notRefused {P : Prop} : uint.nat (W64 (code.toNat : Int)) = 7 → P := fun refused =>
    absurd (show code = .refusedStream by revert refused; cases code <;> decide)
      (H2.nextStep_notRefused next)
  have isError {P : Prop} : uint.nat (W64 (code.toNat : Int)) = 0 → P := fun none =>
    absurd (show code = .noError by revert none; cases code <;> decide)
      (H2.nextStep_notNoError next)
  unfold H2.Error.toGo H2.ErrorCode.toGo
  dsimp only
  wp_auto
  rw [decide_false_of (show ¬ W64 (stream : Int) = W64 0 by word)]
  wp_auto
  wp_apply wp_h2Conn_isIdle p pv _ $$ Hp as Hp
  rw [show uint.nat (W64 (stream : Int)) = stream by word,
    show uint.nat pv.last' = serial.last by word]
  by_cases opened : H2.byClient stream ∧ stream ≤ serial.last
  case neg =>
    rw [decide_false_of opened]
    wp_auto
    wp_apply wp_h2Conn_goaway config C W c p pv same.number _ isCode seen octets
      heard serial agrees same.last $$ [$Hinv $Hc $Hp]
    iapply HΦ $$ %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    itrivial
  rw [decide_true_of opened]
  wp_auto
  icases http2_streamError config.words H2.hpack C W (tcpConn GF c) heard next $$ Hc with Hc
  rw [← same.streams]
  wp_apply wp_h2Conn_find config C W c p pv _ serial.streams heard $$ [$Hp $Hstreams]
    as %st ⟨Hp, Hfound⟩
  rw [show uint.nat (W64 (stream : Int)) = stream by word, same.streams]
  icases Hfound with (⟨⟨%isNull, %absent⟩, Hstreams⟩ | ⟨%front, %kept, %back, %found, Hst, Hothers⟩)
  · subst isNull
    wp_auto
    iapply HΦ $$ %true
    simp only [↓reduceIte]
    unfold ownServed
    iexists streams, _, serial.streams
    ihave Hstreams := ownStreams_forget config C W c stream streams serial.streams absent $$ Hstreams
    iframe Hstreams
    iapply ownSerial_intro config C W c
      (seen := seen.withClient (seen.state.client.failStream stream)) same
      (agrees.failElsewhere absent) rfl rfl
    iframe
  obtain ⟨notNull, isAt, rfl⟩ := found
  ihave Hothers := ownOthers_forget config C W c kept.stream streams st front back
    (others_of_nodup (by rw [← isAt]; exact agrees.nodup)) $$ Hothers
  iunfold ownKept at Hst
  icases Hst with ⟨%v, Hst, %keeps, Hmessage⟩
  generalize isLess : (heard.filter fun message => message.1 ≠ kept.stream) = less
  ihave Hserial : (ownSerial config C W c p streams none rest less
      (front ++ { kept with progress := .discarding } :: back) : IProp GF)
    $$ [Hc Hp Hdecoder Hdates]
  · iapply ownSerial_intro config C W c
      (seen := seen.withClient (seen.state.client.failStream kept.stream))
      (same.keep config c _) (agrees.fail isAt) rfl rfl
    iframe
  rw [decide_false_of notNull]
  unfold discarding
  wp_auto
  by_cases isDiscarding : v.progress' = W64 2
  · rw [decide_true_of isDiscarding]
    wp_auto
    ihave %same := ownProgress_discarding config C W c heard v kept kept.progress isDiscarding
      $$ Hmessage
    iapply HΦ $$ %true
    simp only [↓reduceIte]
    iapply ownServed_put config C W c p st rest streams less front back
      { kept with progress := .discarding }
    iframe Hserial Hothers
    iapply ownKept_intro config C W c (v := v) (kept := { kept with progress := .discarding })
      { keeps with early := nofun }
    rw [same]
    iframe Hst
    unfold ownProgress
    iexact Hmessage
  rw [decide_false_of isDiscarding]
  wp_auto
  wp_apply wp_h2Conn_reset config C W c p st v { kept with progress := .discarding }
    { keeps with early := nofun } _ isCode notRefused isError streams none rest less front back
    $$ [$Hinv $Hserial $Hst] as %ok Hafter
  iapply HΦ
  cases ok with
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
  | true =>
    simp only [↓reduceIte]
    icases Hafter with ⟨Hserial, Hst⟩
    iapply ownServed_put config C W c p st rest streams less front back _
    iframe

end github_com.iasakura.wandler

end proof

end Perennial
