/-
`serveHTTP2` (`h2conn.go`) serves a connection of HTTP/2.

The server reads the frames of the client one after the other. Between two frames, what the program
keeps of the connection is right (`ownServed`): `H2.Serial` says what the program knows, and
`H2.Serial.Agrees` that the state of RFC 9113 allows all that the server does next. The methods that
read a frame are in `Wandler/Proof/H2Conn/Receive.lean` and `Message.lean`, those that send in
`Send.lean`, what the server does between two frames in `Advance.lean`, and what the program keeps
in `Keep.lean`.
-/
module

public import Wandler.Proof.H2Conn.Advance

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

/-! ## One frame -/

/-- The server reads a frame that changes nothing. -/
theorem ownServed_ignored {p : Loc} {v : h2Conn} {streams : GoSlice}
    {seen : H2.Reading H2.hpack.Table} {octets rest : Bytes}
    {heard : List (Nat × Except Refusal Wandler.Request)} {maxBlock : Nat} {frame : H2.Frame}
    (next : H2.nextStep maxBlock seen.receiving octets = .piece (.frame frame) rest)
    (ignored : frame.Ignored) {serial : H2.Serial H2.hpack.Table}
    (keeps : Keeps config c v streams serial) (agrees : serial.Agrees seen.state)
    (started : serial.started = true) :
    ownHttp2 config.words H2.hpack C γ (tcpConn GF c) seen octets heard ∗ p ↦ v ∗
        hpack.ownDecoder v.decoder' serial.decoder ∗ ownDateCache v.dates' ∗
        ownStreams config C c heard streams serial.streams ⊢
      ownServed config C γ c p rest := by
  iintro ⟨Hc, Hp, Hdecoder, Hdates, Hstreams⟩
  icases ownSerial_piece config C γ c next (agrees.ignored (limits := config.words) started ignored)
    keeps agrees $$ [$Hc $Hp $Hdecoder $Hdates] with ⟨Hserial, -⟩
  rw [Option.toList_none, List.nil_append]
  unfold ownServed
  iexists streams, heard, serial.streams
  iframe

/-- `receive` does what a frame of the client demands. If the frame completes a request, the handler
gets the share of the connection while it runs. -/
theorem wp_h2Conn_receive (R : Qp → IProp GF) (q : Qp) (h : GoInterfaceOk) (p : Loc)
    (streams : GoSlice) (f : h2.Frame) (piece : H2.Piece) {maxBlock : Nat}
    (fits : piece.Fits maxBlock)
    {seen : H2.Reading H2.hpack.Table} {octets rest : Bytes}
    (heard : List (Nat × Except Refusal Wandler.Request))
    (next : H2.nextStep maxBlock seen.receiving octets = .piece piece rest)
    {serial : H2.Serial H2.hpack.Table} (agrees : serial.Agrees seen.state) :
    {{ httpInvAllAt config.words H2.hpack γ C.onWire ∗ isHandlerUsing R C.pre C.post h ∗
        ownHttp2 config.words H2.hpack C.onWire γ (tcpConn GF c) seen octets heard ∗
        ownConn config c p streams serial ∗
        ownStreams config C.onWire c heard streams serial.streams ∗
        h2.ownFrame (DFrac.own 1) f (h2.pieceFrame piece) ∗ R q }}
      (App (App (Val (p @!! go.GoType.PointerType h2Conn.ty @!! go!"receive")) (Val #f))
        (Val #(interface.ok h)))
    {{ (ok : Bool), RET #ok; R q ∗
        if ok then ownServed config C.onWire γ c p rest else True }} := by
  wp_start as ⟨#Hinv, #Hhandler, Hc, Hp, Hstreams, Hf, HR⟩
  iunfold h2.ownFrame at Hf
  icases Hf with ⟨%s, %isFrame, Hs⟩
  subst isFrame
  have proper := H2.nextStep_proper next
  by_cases isSettings : ∃ list, piece = .frame (.settings list)
  · obtain ⟨list, rfl⟩ := isSettings
    rw [show h2.pieceFrame (.frame (.settings list)) = .settings list from rfl]
    unfold H2.Frame.toGo H2.Frame.parameters
    dsimp only
    wp_auto
    wp_apply wp_h2Conn_receiveSettings config C.onWire γ c p streams s list fits.2 heard next agrees
      $$ [$Hinv $Hc $Hp $Hstreams $Hs] as %ok Hafter
    iapply HΦ
    iframe HR Hafter
  have noSettings : ((h2.pieceFrame piece).toGo s).Type' = W64 4 →
      ((h2.pieceFrame piece).toGo s).Ack' = true := by
    intro isType
    cases piece with
    | block => exact absurd (show W64 1 = W64 4 from isType) (by decide)
    | frame frame =>
      cases frame with
      | settings list => exact absurd ⟨list, rfl⟩ isSettings
      | settingsAck => rfl
      | unknown type id payload =>
        obtain ⟨large, small, -⟩ := fits
        have isType : W64 (type : Int) = W64 4 := isType
        exact absurd isType (by word)
      | _ => exact absurd (show W64 _ = W64 4 from isType) (by decide)
  iunfold ownConn at Hp
  icases Hp with ⟨%pv, Hp, %same, Hdecoder, Hdates⟩
  have bounds := agrees.bounds
  have isLast := same.last
  have isStarted := same.started
  wp_auto
  wp_bind (If (Val _) _ (Val #false))
  iapply wp_wand (Φ := fun answer => iprop(⌜answer = #false⌝ ∗
    f_ptr ↦ (h2.pieceFrame piece).toGo s)) $$ [f]
  · by_cases isType : ((h2.pieceFrame piece).toGo s).Type' = W64 4
    · rw [decide_true_of isType]
      wp_auto
      rw [noSettings isType]
      iframe f
      ipureintro; rfl
    · rw [decide_false_of isType]
      wp_auto
      iframe f
      ipureintro; rfl
  iintro %answer ⟨%isAnswer, f⟩
  subst isAnswer
  wp_auto
  cases started : serial.started with
  | false =>
    rw [isStarted, started]
    wp_auto
    wp_apply wp_h2Conn_goaway config C.onWire γ c p pv same.number _ (by decide) seen
      octets heard serial agrees same.last $$ [$Hinv $Hc $Hp]
    iapply HΦ $$ %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    iframe HR
  | true =>
  rw [isStarted, started]
  wp_auto
  clear noSettings
  ihave Hp : (ownConn config c p streams serial : IProp GF) $$ [Hp Hdecoder Hdates]
  · unfold ownConn
    iexists pv
    iframe
    ipureintro; exact same
  cases piece with
  | block stream endStream block =>
    have isFrame : (h2.pieceFrame (.block stream endStream block)).toGo s =
      (⟨W64 1, W64 (stream : Int), endStream, true, false, block, W64 0, slice.nil, W64 0, W64 0,
        W64 0⟩ : h2.Frame) := rfl
    rw [isFrame]
    wp_auto
    rw [← isFrame]
    wp_apply wp_h2Conn_receiveHeaders config C γ c R q h p streams s stream endStream block fits.2.1
      heard next agrees started $$ [$Hinv $Hhandler $Hc $Hp $Hstreams $HR] as %ok Hafter
    iapply HΦ $$ Hafter
  | frame frame =>
  rw [show h2.pieceFrame (.frame frame) = frame from rfl]
  cases frame with
  | headers => exact proper.elim
  | continuation => exact proper.elim
  | settings list => exact absurd ⟨list, rfl⟩ isSettings
  | data stream endStream data padding =>
    have isFrame : (H2.Frame.data stream endStream data padding).toGo s =
      (⟨W64 0, W64 (stream : Int), endStream, false, false, data,
        W64 ((H2.dataLength data padding - data.length : Nat) : Int), slice.nil, W64 0, W64 0,
        W64 0⟩ : h2.Frame) := rfl
    rw [isFrame]
    wp_auto
    rw [← isFrame]
    wp_apply wp_h2Conn_receiveData config C γ c R q h p streams s stream endStream data padding
      ⟨fits.2.1, fits.2.2⟩ heard next agrees started
      $$ [$Hinv $Hhandler $Hc $Hp $Hstreams $HR] as %ok Hafter
    iapply HΦ $$ Hafter
  | windowUpdate stream increment =>
    have isFrame : (H2.Frame.windowUpdate stream increment).toGo s =
      (⟨W64 8, W64 (stream : Int), false, false, false, [], W64 0, slice.nil, W64 0, W64 0,
        W64 (increment : Int)⟩ : h2.Frame) := rfl
    rw [isFrame]
    wp_auto
    rw [← isFrame]
    wp_apply wp_h2Conn_receiveWindowUpdate config C.onWire γ c p streams s stream increment fits
      heard next agrees started $$ [$Hinv $Hc $Hp $Hstreams] as %ok Hafter
    iapply HΦ
    iframe HR Hafter
  | rstStream stream code =>
    have isFrame : (H2.Frame.rstStream stream code).toGo s =
      (⟨W64 3, W64 (stream : Int), false, false, false, [], W64 0, slice.nil, W64 (code : Int),
        W64 0, W64 0⟩ : h2.Frame) := rfl
    rw [isFrame]
    wp_auto
    rw [← isFrame]
    wp_apply wp_h2Conn_receiveReset config C.onWire γ c p streams s stream code fits.2.1 heard
      next agrees started $$ [$Hinv $Hc $Hp $Hstreams] as %ok Hafter
    iapply HΦ
    iframe HR Hafter
  | pushPromise stream endHeaders promised fragment padding =>
    have isFrame : (H2.Frame.pushPromise stream endHeaders promised fragment
        padding).toGo s =
      (⟨W64 5, W64 (stream : Int), false, endHeaders, false, fragment, W64 0, slice.nil, W64 0,
        W64 0, W64 0⟩ : h2.Frame) := rfl
    rw [isFrame]
    iunfold ownConn at Hp
    icases Hp with ⟨%pv, Hp, %same, -, -⟩
    have isLast := same.last
    wp_auto
    wp_apply wp_h2Conn_goaway config C.onWire γ c p pv same.number _ (by decide) seen
      octets heard serial agrees same.last $$ [$Hinv $Hc $Hp]
    iapply HΦ $$ %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    iframe HR
  | ping ack data =>
    iunfold ownConn at Hp
    icases Hp with ⟨%pv, Hp, %same, Hdecoder, Hdates⟩
    cases ack with
    | true =>
      have isFrame : (H2.Frame.ping true data).toGo s =
        (⟨W64 6, W64 0, false, false, true, data, W64 0, slice.nil, W64 0, W64 0,
          W64 0⟩ : h2.Frame) := rfl
      rw [isFrame]
      wp_auto
      iapply HΦ $$ %true
      simp only [↓reduceIte]
      iframe HR
      iapply ownServed_ignored config C.onWire γ c next trivial same agrees started
      iframe
    | false =>
      have isFrame : (H2.Frame.ping false data).toGo s =
        (⟨W64 6, W64 0, false, false, false, data, W64 0, slice.nil, W64 0, W64 0,
          W64 0⟩ : h2.Frame) := rfl
      rw [isFrame]
      wp_auto
      wp_apply h2.wp_Encode_plain (.ping true data) trivial fits rfl
        (by unfold H2.Frame.toGo; rfl)
      obtain ⟨client, receives, less, after⟩ := agrees.ping (limits := config.words) started data
      obtain ⟨server, maySend, sent⟩ := after.sendPong fits less
      ihave Hc := http2_piece config.words H2.hpack C.onWire γ (tcpConn GF c) heard next receives
        $$ Hc
      icases Hc with ⟨Hc, -⟩
      rw [Option.toList_none, List.nil_append]
      wp_apply wp_h2Conn_write config C.onWire γ c p pv same.number (seen.withClient client) rest
        heard _ server [] maySend $$ [$Hinv $Hc $Hp] as %ok ⟨Hp, Hc⟩
      · iapply BigSepL.bigSepL_nil.2; itrivial
      iapply HΦ
      iframe HR
      cases ok with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
      | true =>
        simp only [↓reduceIte]
        unfold ownServed
        iexists streams, heard, serial.streams
        iframe Hstreams
        iapply ownSerial_intro config C.onWire γ c
          (seen := (seen.withClient client).withServer server) (receiving := none) same sent rfl rfl
        iframe
  | settingsAck =>
    iunfold ownConn at Hp
    icases Hp with ⟨%pv, Hp, %same, Hdecoder, Hdates⟩
    have isFrame : H2.Frame.settingsAck.toGo s =
      (⟨W64 4, W64 0, false, false, true, [], W64 0, slice.nil, W64 0, W64 0, W64 0⟩ : h2.Frame) :=
        rfl
    rw [isFrame]
    wp_auto
    iapply HΦ $$ %true
    simp only [↓reduceIte]
    iframe HR
    iapply ownServed_ignored config C.onWire γ c next trivial same agrees started
    iframe
  | goaway last code debug =>
    iunfold ownConn at Hp
    icases Hp with ⟨%pv, Hp, %same, Hdecoder, Hdates⟩
    have isFrame : (H2.Frame.goaway last code debug).toGo s =
      (⟨W64 7, W64 0, false, false, false, debug, W64 0, slice.nil, W64 (code : Int),
        W64 (last : Int), W64 0⟩ : h2.Frame) := rfl
    rw [isFrame]
    wp_auto
    iapply HΦ $$ %true
    simp only [↓reduceIte]
    iframe HR
    iapply ownServed_ignored config C.onWire γ c next trivial same agrees started
    iframe
  | priority stream priority =>
    iunfold ownConn at Hp
    icases Hp with ⟨%pv, Hp, %same, Hdecoder, Hdates⟩
    have isFrame : (H2.Frame.priority stream priority).toGo s =
      (⟨W64 2, W64 (stream : Int), false, false, false, [], W64 0, slice.nil, W64 0, W64 0,
        W64 0⟩ : h2.Frame) := rfl
    rw [isFrame]
    wp_auto
    iapply HΦ $$ %true
    simp only [↓reduceIte]
    iframe HR
    iapply ownServed_ignored config C.onWire γ c next trivial same agrees started
    iframe
  | unknown type stream payload =>
    iunfold ownConn at Hp
    icases Hp with ⟨%pv, Hp, %same, Hdecoder, Hdates⟩
    obtain ⟨large, small, -⟩ := fits
    have isFrame : (H2.Frame.unknown type stream payload).toGo s =
      (⟨W64 (type : Int), W64 (stream : Int), false, false, false, payload, W64 0, slice.nil, W64 0,
        W64 0, W64 0⟩ : h2.Frame) := rfl
    rw [isFrame, decide_false_of (show ¬ W64 (type : Int) = W64 1 by word)]
    wp_auto
    rw [decide_false_of (show ¬ W64 (type : Int) = W64 0 by word)]
    wp_auto
    rw [decide_false_of (show ¬ W64 (type : Int) = W64 8 by word)]
    wp_auto
    rw [decide_false_of (show ¬ W64 (type : Int) = W64 3 by word)]
    wp_auto
    rw [decide_false_of (show ¬ W64 (type : Int) = W64 6 by word)]
    wp_auto
    rw [decide_false_of (show ¬ W64 (type : Int) = W64 5 by word)]
    wp_auto
    iapply HΦ $$ %true
    simp only [↓reduceIte]
    iframe HR
    iapply ownServed_ignored config C.onWire γ c next trivial same agrees started
    iframe

/-! ## The connection -/

/-- `serveHTTP2` serves a connection on which the preface of the client has arrived, and after it
`octets`, and on which nothing was sent. The handlers get the share `R q` one after the other. -/
theorem wp_serveHTTP2 (R : Qp → IProp GF) (γs : ServerNames) (s conn : Loc) (q : Qp)
    (h : GoInterfaceOk) (octets : Bytes) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler ∗
        httpInvAllAt config.words H2.hpack γ C.onWire ∗ isHandlerUsing R C.pre C.post h ∗
        isServer γs R s ∗ ownStarted γs conn c q ∗ R q ∗
        ownHttp2 config.words H2.hpack C.onWire γ (tcpConn GF c) (H2.Reading.start H2.hpack)
          octets [] }}
      (App (App (App (App (Val (s @!! go.GoType.PointerType server.ty @!! go!"serveHTTP2"))
        (Val #conn)) (Val #(interface.ok h))) (Val #config)) (Val #(octets : GoString)))
    {{ RET #(); ownStarted γs conn c q ∗ R q }} := by
  wp_start as ⟨#Hinv, #Hhandler, #Hserver, Hstarted, HR, Hc⟩
  ihave #Hnumber : isConn conn c $$ [Hstarted]
  · unfold ownStarted; icases Hstarted with ⟨#H, -⟩; iexact H
  unfold isConn maxStreams
  wp_auto
  wp_apply wp_RemoteAddr as %addr -
  wp_apply hpack.wp_NewDecoder as %decoder Hdecoder
  unfold noDeadline
  wp_apply wp_SetReadDeadline
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %settings ⟨Hsettings, -⟩
  wp_auto
  wp_apply h2.wp_Encode _ (.settings [(0x03, 100)]) (DFrac.own 1) trivial
    (by intro setting mem; rw [List.mem_singleton.1 mem]; decide) $$ [Hsettings] as -
  · unfold h2.ownFrame
    rw [show (H2.Frame.settings [(3, 100)]).parameters.map H2.settingToGo =
      [(⟨W64 3, W64 100⟩ : h2.Setting)] from rfl]
    iexists _
    isplitr
    rotate_left
    · iexact Hsettings
    · ipureintro; unfold H2.Frame.toGo; rfl
  obtain ⟨server, maySend, agrees⟩ :=
    H2.Serial.Agrees.start H2.hpack (streams := 100) (by decide)
  irename «$r0» => Hp
  ihave Hdates : (ownDateCache «$v6_ptr» : IProp GF) $$ [«$v6»]
  · unfold ownDateCache
    iexists _, _
    iframe
    ipureintro; exact .inl rfl
  have keeps : Keeps config c
      { number' := c, addr' := addr, maxHead' := config.MaxHead', maxBody' := config.MaxBody',
        requestSeconds' := config.RequestSeconds', decoder' := decoder, dates' := «$v6_ptr»,
        stopping' := false, oldest' := 0, started' := false, last' := 0, window' := W64 65535,
        consumed' := 0, initial' := W64 65535, maxFrame' := W64 16384, streams' := slice.nil }
      slice.nil (H2.Serial.new H2.hpack) :=
    { number := rfl, maxHead := rfl, maxBody := rfl, started := rfl, last := rfl, window := rfl
      windowSmall := by decide
      consumed := (by decide : (uint.nat (W64 0) : Int) ≤ 0)
      consumedSmall := (by decide : uint.nat (W64 0) < 32768)
      initial := rfl, maxFrame := rfl
      streams := rfl }
  wp_apply wp_h2Conn_write config C.onWire γ c _ _ keeps.number (H2.Reading.start H2.hpack) octets
    [] _ server [] maySend $$ [$Hinv $Hc $Hp] as %ok ⟨Hp, Hc⟩
  · iapply BigSepL.bigSepL_nil.2; itrivial
  cases ok with
  | false =>
    wp_auto
    iapply HΦ
    iframe
  | true =>
  simp only [↓reduceIte]
  wp_auto
  have headSmall : uint.nat config.MaxHead' < 2 ^ 64 := by word
  generalize isMax : uint.nat config.MaxHead' = maxBlock at headSmall
  have isHead : config.MaxHead' = W64 (maxBlock : Int) := by word
  rw [isHead]
  wp_apply h2.wp_NewReader maxBlock headSmall as %reader Hreader
  wp_apply h2.wp_Reader_Add $$ Hreader as Hreader
  rw [List.nil_append]
  ihave HI : (∃ (streams : GoSlice) (receiving : Option H2.Unfinished) (octets : Bytes)
      (heard : List (Nat × Except Refusal Wandler.Request)) (all : List H2.Kept),
      "Hserial" ∷ ownSerial config C.onWire γ c «$r0_ptr» streams receiving octets heard all ∗
      "Hstreams" ∷ ownStreams config C.onWire c heard streams all ∗
      "Hreader" ∷ h2.ownReader reader maxBlock receiving octets ∗
      "Hstarted" ∷ ownStarted γs conn c q ∗ "HR" ∷ R q : IProp GF)
      $$ [Hc Hp Hdecoder Hdates Hreader Hstarted HR]
  · iexists slice.nil, none, octets, [], []
    iframe Hreader Hstarted HR
    isplitl
    · iapply ownSerial_intro config C.onWire γ c
        (seen := (H2.Reading.start H2.hpack).withServer server) (receiving := none) (all := [])
        keeps agrees rfl rfl
      rw [← isHead]
      iframe
    · unfold ownStreams
      iexists []
      isplitl
      · iapply ownSlice_nil
      isplitl
      · iapply ownSliceCap_empty _ rfl (by decide)
      · iapply BigSepL2.bigSepL2_nil.2; itrivial
  wp_for HI
  wp_apply h2.wp_Reader_Next $$ Hreader as %verdict %frame %why Hstep
  cases next : H2.nextStep maxBlock receiving octets with
  | more =>
    iunfold h2.stepped at Hstep
    icases Hstep with ⟨%isVerdict, Hreader⟩
    subst isVerdict
    wp_auto
    iunfold ownSerial at Hserial
    icases Hserial with ⟨%seen, %serial, Hc, Hp, %agrees, %isReceiving, %isAll⟩
    iunfold ownConn at Hp
    icases Hp with ⟨%pv, Hp, %keeps, Hdecoder, Hdates⟩
    obtain rfl := keeps.streams
    wp_apply wp_h2Conn_active config C.onWire c _ pv all heard $$ [$Hp $Hstreams]
      as %count ⟨Hp, Hstreams⟩
    wp_apply wp_server_read γs R _ _ s conn c q _
      (wp_Read_http2 config.words H2.hpack C.onWire γ c _ seen octets heard)
      $$ [$Hinv $Hserver $Hstarted $Hc] as %d %ok ⟨Hstarted, Hread⟩
    cases ok with
    | false =>
      wp_auto
      ihave Hc : (∃ octets, ownHttp2 config.words H2.hpack C.onWire γ (tcpConn GF c) seen octets
          heard : IProp GF) $$ [Hread]
      · simp only [Bool.false_eq_true, ↓reduceIte]
        icases Hread with (⟨-, Hc⟩ | ⟨%d, %ok, Hc⟩)
        · iexists octets; iexact Hc
        · iexists _; iexact Hc
      icases Hc with ⟨%read, Hc⟩
      wp_apply wp_h2Conn_goaway config C.onWire γ c _ pv keeps.number _ (by decide) seen read
        heard serial agrees keeps.last $$ [$Hinv $Hc $Hp]
      wp_for_post
      iapply HΦ
      iframe
    | true =>
      simp only [↓reduceIte]
      wp_auto
      wp_apply h2.wp_Reader_Add $$ Hreader as Hreader
      wp_bind (If _ _ _)
      iapply wp_wand (Φ := fun answer => iprop(∃ stopping : Bool, ⌜answer = executeVal⌝ ∗
        p_ptr ↦ «$r0_ptr» ∗ s_ptr ↦ s ∗ «$r0_ptr» ↦ { pv with stopping' := stopping }))
        $$ [p s Hp]
      · cases already : pv.stopping' with
        | true =>
          wp_auto
          iexists pv.stopping'
          iframe
          itrivial
        | false =>
          wp_auto
          wp_apply wp_server_isStopping γs R s $$ [$Hserver] as %stopping -
          cases stopping with
          | true =>
            wp_auto
            wp_apply wp_h2Conn_limit $$ Hp as Hp
            iexists true
            iframe
            itrivial
          | false =>
            wp_auto
            iexists pv.stopping'
            iframe
            itrivial
      iintro %answer ⟨%stopping, %isAnswer, p, s, Hp⟩
      subst isAnswer
      wp_auto
      wp_for_post
      iframe
      iexists pv.streams', receiving, octets ++ d, heard, all
      iframe
      iapply ownSerial_intro config C.onWire γ c (v := { pv with stopping' := stopping })
        { keeps with } agrees isReceiving isAll
      iframe
  | part receiving' rest =>
    iunfold h2.stepped at Hstep
    icases Hstep with ⟨%isVerdict, Hreader⟩
    subst isVerdict
    wp_auto
    wp_for_post
    iframe
    iexists streams, receiving', rest, heard, all
    iframe
    iunfold ownSerial at Hserial
    icases Hserial with ⟨%seen, %serial, Hc, Hp, %agrees, %isReceiving, %isAll⟩
    subst isReceiving
    ihave Hc := http2_step config.words H2.hpack C.onWire γ (tcpConn GF c) seen
      { seen with receiving := receiving' } octets rest heard none maxBlock (by rw [next]; rfl)
      $$ Hc
    icases Hc with ⟨Hc, -⟩
    rw [Option.toList_none, List.nil_append]
    unfold ownSerial
    iexists _, serial
    iframe
    ipureintro
    exact ⟨agrees, rfl, isAll⟩
  | streamError stream code rest =>
    iunfold h2.stepped at Hstep
    icases Hstep with ⟨%isError, Hreader⟩
    obtain ⟨isVerdict, rfl, fits⟩ := isError
    subst isVerdict
    wp_auto
    iunfold ownSerial at Hserial
    icases Hserial with ⟨%seen, %serial, Hc, Hp, %agrees, %isReceiving, %isAll⟩
    subst isReceiving isAll
    wp_apply wp_h2Conn_fail_stream config C.onWire γ c _ streams stream fits code heard next agrees
      $$ [$Hinv $Hc $Hp $Hstreams] as %ok Hafter
    cases ok with
    | false =>
      wp_auto
      wp_for_post
      iapply HΦ
      iframe
    | true =>
      simp only [↓reduceIte]
      wp_auto
      wp_apply wp_h2Conn_advance config C.onWire γ c _ rest $$ [$Hinv $Hafter] as %ok Hafter
      cases ok with
      | false =>
        wp_auto
        wp_for_post
        iapply HΦ
        iframe
      | true =>
      simp only [↓reduceIte]
      wp_auto
      wp_for_post
      iunfold ownServed at Hafter
      icases Hafter with ⟨%streams, %heard, %all, Hserial, Hstreams⟩
      iframe
      iexists streams, none, rest, heard, all
      iframe
  | connectionError code =>
    iunfold h2.stepped at Hstep
    icases Hstep with %isError
    obtain ⟨isVerdict, rfl⟩ := isError
    subst isVerdict
    wp_auto
    iunfold ownSerial at Hserial
    icases Hserial with ⟨%seen, %serial, Hc, Hp, %agrees, %isReceiving, %isAll⟩
    wp_apply wp_h2Conn_fail_connection config C.onWire γ c _ streams code seen octets heard agrees
      $$ [$Hinv $Hc $Hp]
    wp_for_post
    iapply HΦ
    iframe
  | piece piece rest =>
    iunfold h2.stepped at Hstep
    icases Hstep with ⟨%isPiece, Hframe, Hreader⟩
    obtain ⟨isVerdict, fits⟩ := isPiece
    subst isVerdict
    wp_auto
    iunfold ownSerial at Hserial
    icases Hserial with ⟨%seen, %serial, Hc, Hp, %agrees, %isReceiving, %isAll⟩
    subst isReceiving isAll
    wp_apply wp_h2Conn_receive config C γ c R q h _ streams frame piece fits heard next agrees
      $$ [$Hinv $Hhandler $Hc $Hp $Hstreams $Hframe $HR] as %ok ⟨HR, Hafter⟩
    cases ok with
    | false =>
      wp_auto
      wp_for_post
      iapply HΦ
      iframe
    | true =>
      simp only [↓reduceIte]
      wp_auto
      wp_apply wp_h2Conn_advance config C.onWire γ c _ rest $$ [$Hinv $Hafter] as %ok Hafter
      cases ok with
      | false =>
        wp_auto
        wp_for_post
        iapply HΦ
        iframe
      | true =>
      simp only [↓reduceIte]
      wp_auto
      wp_for_post
      iunfold ownServed at Hafter
      icases Hafter with ⟨%streams, %heard, %all, Hserial, Hstreams⟩
      iframe
      iexists streams, none, rest, heard, all
      iframe

end github_com.iasakura.wandler

end proof

end Perennial
