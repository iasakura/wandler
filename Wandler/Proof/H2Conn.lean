/-
`serveHTTP2` (`h2conn.go`) serves a connection of HTTP/2.

The server reads the frames of the client one after the other. Between two frames, what the program
keeps of the connection is right (`ownServed`): `H2.Serial` says what the program knows, and
`H2.Serial.Agrees` that the state of RFC 9113 allows all that the server does next. The methods that
read a frame are in `Wandler/Proof/H2Conn/Receive.lean` and `Message.lean`, those that send in
`Send.lean`, what the server does between two frames in `Advance.lean`, and what the program keeps
in `Keep.lean`.

A request that has arrived is answered by a goroutine of its own, which calls the handler. These
goroutines and the one that reads share the connection under a lock (`Link.lean`), and each handler
has a part of what the handlers use while it runs (`Jobs.lean`). `serveHTTP2` returns when they have
all returned.
-/
module

public import Wandler.Proof.H2Conn.Link
public import Perennial.Proof.sync.MutexOwned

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

/-! ## One frame -/

/-- The server reads a frame that changes nothing. -/
theorem ownServed_ignored {p : Loc} {v : h2Conn} {streams : GoSlice}
    {seen : H2.Reading H2.hpack.Table} {octets rest : Bytes}
    {heard : List (Nat × Except Refusal Wandler.Request)} {maxBlock : Nat} {frame : H2.Frame}
    (next : H2.nextStep maxBlock seen.receiving octets = .piece (.frame frame) rest)
    (ignored : frame.Ignored) {serial : H2.Serial H2.hpack.Table}
    (keeps : Keeps config c v streams serial) (agrees : serial.Agrees seen.state)
    (started : serial.started = true) :
    W.own (tcpConn GF c) seen octets heard ∗ p ↦ v ∗
        hpack.ownDecoder v.decoder' serial.decoder ∗ ownNotes v.dates' v.log' v.moved' ∗
        ownStreams config C W c heard streams serial.streams ⊢
      ownServed config C W c p rest := by
  iintro ⟨Hc, Hp, Hdecoder, Hdates, Hstreams⟩
  icases ownSerial_piece config C W c next (agrees.ignored (limits := config.words) started ignored)
    keeps agrees (fun _ is => by cases frame <;> first | (cases is; done) | exact ignored.elim)
    (by cases frame <;> first | rfl | exact ignored.elim) $$ [$Hc $Hp $Hdecoder $Hdates]
    with ⟨Hserial, -⟩
  rw [Option.toList_none, List.nil_append]
  unfold ownServed
  iexists streams, heard, serial.streams
  iframe

/-- `receive` does what a frame of the client demands. If the frame completes a request, the goroutine
of a handler starts, with a part of the share of the connection. -/
theorem wp_h2Conn_receive (R : Qp → IProp GF) [Fractional R] (q : Qp) (h : GoInterfaceOk)
    (p l jobs : Loc) (streams : GoSlice) (f : h2.Frame) (piece : H2.Piece) {maxBlock : Nat}
    (fits : piece.Fits maxBlock)
    {seen : H2.Reading H2.hpack.Table} {octets rest : Bytes}
    (heard : List (Nat × Except Refusal Wandler.Request))
    (next : H2.nextStep maxBlock seen.receiving octets = .piece piece rest)
    (clear : ∀ stream, (H2.Step.piece piece rest).fills = some stream → W.Clear seen heard stream)
    {serial : H2.Serial H2.hpack.Table} (agrees : serial.Agrees seen.state) :
    {{ W.inv ∗ isHandle R C W.parts c h l ∗
        structFieldRef h2Link go!"jobs" l ↦□ jobs ∗
        W.own (tcpConn GF c) seen octets heard ∗
        ownConn config c p streams serial ∗
        ownStreams config C W c heard streams serial.streams ∗
        h2.ownFrame (DFrac.own 1) f (h2.pieceFrame piece) ∗ ownJobs W.body R q jobs }}
      (App (App (App (Val (p @!! go.GoType.PointerType h2Conn.ty @!! go!"receive")) (Val #f))
        (Val #l)) (Val #(interface.ok h)))
    {{ (ok : Bool), RET #ok; ownJobs W.body R q jobs ∗
        if ok then ownServed config C W c p rest else True }} := by
  wp_start as ⟨#Hinv, #Hhandler, #Hjobs, Hc, Hp, Hstreams, Hf, HR⟩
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
    wp_apply wp_h2Conn_receiveSettings config C W c p streams s list fits.2 heard next agrees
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
    wp_apply wp_h2Conn_goaway config C W c p pv same.number _ (by decide) seen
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
    wp_apply wp_h2Conn_receiveHeaders config C W c R q h p l jobs streams s stream endStream block
      fits.2.1 heard next (clear stream rfl) agrees started
      $$ [$Hinv $Hhandler $Hjobs $Hc $Hp $Hstreams $HR]
      as %ok Hafter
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
    wp_apply wp_h2Conn_receiveData config C W c R q h p l jobs streams s stream endStream data
      padding ⟨fits.2.1, fits.2.2⟩ heard next (clear stream rfl) agrees started
      $$ [$Hinv $Hhandler $Hjobs $Hc $Hp $Hstreams $HR] as %ok Hafter
    iapply HΦ $$ Hafter
  | windowUpdate stream increment =>
    have isFrame : (H2.Frame.windowUpdate stream increment).toGo s =
      (⟨W64 8, W64 (stream : Int), false, false, false, [], W64 0, slice.nil, W64 0, W64 0,
        W64 (increment : Int)⟩ : h2.Frame) := rfl
    rw [isFrame]
    wp_auto
    rw [← isFrame]
    wp_apply wp_h2Conn_receiveWindowUpdate config C W c p streams s stream increment fits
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
    wp_apply wp_h2Conn_receiveReset config C W c p streams s stream code fits.2.1 heard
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
    wp_apply wp_h2Conn_goaway config C W c p pv same.number _ (by decide) seen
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
      iapply ownServed_ignored config C W c next trivial same agrees started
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
      ihave Hc := http2_piece config.words H2.hpack C W (tcpConn GF c) heard next receives
        (fun _ is => by cases is) $$ Hc
      icases Hc with ⟨Hc, -⟩
      rw [Option.toList_none, List.nil_append, H2.Step.still_of_none rfl]
      wp_apply wp_h2Conn_write config C W c p pv same.number (seen.withClient client) rest
        heard _ server maySend $$ [$Hinv $Hc $Hp] as %ok ⟨Hp, Hc⟩
      iapply HΦ
      iframe HR
      cases ok with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
      | true =>
        simp only [↓reduceIte]
        unfold ownServed
        iexists streams, heard, serial.streams
        iframe Hstreams
        iapply ownSerial_intro config C W c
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
    iapply ownServed_ignored config C W c next trivial same agrees started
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
    iapply ownServed_ignored config C W c next trivial same agrees started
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
    iapply ownServed_ignored config C W c next trivial same agrees started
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
    iapply ownServed_ignored config C W c next trivial same agrees started
    iframe

/-! ## The goroutine that reads -/

/-- `receive` of the link `l` does what the frame `f` of the client demands. `serveHTTP2` needs no more of
it than this, so that it may do more with a request whose body arrives while a handler reads it
(`h2upload.go`). -/
def isReceive (R : Qp → IProp GF) (q : Qp) (h : GoInterfaceOk) (p l jobs : Loc) (maxBlock : Nat) :
    IProp GF :=
  iprop(□ ∀ (streams : GoSlice) (f : h2.Frame) (piece : H2.Piece)
      (seen : H2.Reading H2.hpack.Table) (octets rest : Bytes)
      (heard : List (Nat × Except Refusal Wandler.Request)) (serial : H2.Serial H2.hpack.Table),
    {{ ⌜piece.Fits maxBlock ∧ H2.nextStep maxBlock seen.receiving octets = .piece piece rest ∧
          serial.Agrees seen.state⌝ ∗
        W.own (tcpConn GF c) seen octets heard ∗
        ownConn config c p streams serial ∗
        ownStreams config C W c heard streams serial.streams ∗
        h2.ownFrame (DFrac.own 1) f (h2.pieceFrame piece) ∗ ownJobs W.body R q jobs ∗ W.held }}
      (App (App (Val (l @!! go.GoType.PointerType h2Link.ty @!! go!"receive")) (Val #f))
        (Val #(interface.ok h)))
    {{ (ok : Bool), RET #ok; ownJobs W.body R q jobs ∗ W.held ∗
        if ok then ownServed config C W c p rest else True }})

instance isReceive_persistent (R : Qp → IProp GF) (q : Qp) (h : GoInterfaceOk) (p l jobs : Loc)
    (maxBlock : Nat) : Persistent (isReceive config C W c R q h p l jobs maxBlock) := by
  unfold isReceive; infer_instance

/-- If the link has no `uploads`, `receive` of the connection does it all. -/
theorem isReceive_whole (clear : ∀ seen heard stream, W.Clear seen heard stream) (R : Qp → IProp GF)
    [Fractional R] (q : Qp) (h : GoInterfaceOk) (p l jobs : Loc) (maxBlock : Nat) :
    W.inv ∗ isHandle R C W.parts c h l ∗ structFieldRef h2Link go!"conn" l ↦□ p ∗
        structFieldRef h2Link go!"jobs" l ↦□ jobs ∗
        structFieldRef h2Link go!"uploads" l ↦□ interface.nil ⊢
      isReceive config C W c R q h p l jobs maxBlock := by
  unfold isReceive
  iintro ⟨#Hinv, #Hhandle, #Hconn, #Hjobs, #Huploads⟩ !> %streams %f %piece %seen %octets %rest
    %heard %serial %Φ !> ⟨%facts, Hc, Hp, Hstreams, Hf, HR, Hheld⟩ HΦ
  obtain ⟨fits, next, agrees⟩ := facts
  wp_method_call; wp_call; wp_auto
  wp_apply wp_h2Conn_receive config C W c R q h p l jobs streams f piece fits heard next
    (fun stream _ => clear seen heard stream) agrees
    $$ [$Hinv $Hhandle $Hjobs $Hc $Hp $Hstreams $Hf $HR] as %ok ⟨HR, Hafter⟩
  iapply HΦ
  iframe HR Hheld Hafter

/-- `frames` reads the frames of the client and does what they demand, until the server reads no more
of the connection. The caller holds `mu`, and has it again at the end. Meanwhile the goroutines of
handlers have had it, each time `read` waited. -/
theorem wp_h2Link_frames (R : Qp → IProp GF) [Fractional R] (total : Qp) (γs : ServerNames) (q : Qp)
    (h : GoInterfaceOk) (mu : internal.sync.LockNames) (l s conn p reader jobs ended : Loc)
    (maxBlock : Nat) (dead : Bool) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler ∗
        W.inv ∗ isReceive config C W c R total h p l jobs maxBlock ∗ isServer γs R s ∗
        isLink config C W c R total mu l s conn p reader jobs ended maxBlock ∗
        ownStarted γs conn c q ∗ ownReading ∗
        sync.ownMutex mu (structFieldRef h2Link go!"mu" l) ∗ ownWaits W.held l ∗
        ownJobs W.body R total jobs ∗
        structFieldRef h2Link go!"dead" l ↦ dead ∗
        if dead then True else ownFrames config C W c p reader maxBlock }}
      (App (App (Val (l @!! go.GoType.PointerType h2Link.ty @!! go!"frames")) (Val #reader))
        (Val #(interface.ok h)))
    {{ RET #(); ownStarted γs conn c q ∗ ownReading ∗
        sync.ownMutex mu (structFieldRef h2Link go!"mu" l) ∗ ownWaits W.held l ∗
        ownJobs W.body R total jobs ∗
        ∃ dead : Bool, structFieldRef h2Link go!"dead" l ↦ dead ∗
          if dead then True else ownAlive config C W c p reader maxBlock }} := by
  wp_start as ⟨#Hinv, #Hhandle, #Hserver, #Hlink, Hstarted, Hreading, Hlocked, Hwaits, Hjobs,
    Hdead, Halive⟩
  ihave #Hfields : (isLink config C W c R total mu l s conn p reader jobs ended maxBlock :
      IProp GF) $$ []
  · iexact Hlink
  iunfold isLink at Hfields
  iNamed Hfields
  wp_auto
  ihave HI : (∃ dead : Bool,
      "Hdead" ∷ structFieldRef h2Link go!"dead" l ↦ dead ∗
      "Halive" ∷ (if dead then True else ownFrames config C W c p reader maxBlock) ∗
      "Hstarted" ∷ ownStarted γs conn c q ∗ "Hreading" ∷ ownReading ∗
      "Hlocked" ∷ sync.ownMutex mu (structFieldRef h2Link go!"mu" l) ∗
      "Hwaits" ∷ ownWaits W.held l ∗ "Hjobs" ∷ ownJobs W.body R total jobs : IProp GF)
      $$ [Hdead Halive Hstarted Hreading Hlocked Hwaits Hjobs]
  · iexists dead
    iframe
  clear dead
  wp_for HI
  cases dead with
  | true =>
    rw [Bool.not_true, loop_false]
    wp_auto
    iapply HΦ
    iframe Hstarted Hreading Hlocked Hwaits Hjobs
    iexists true
    iframe Hdead
    simp only [↓reduceIte]
    itrivial
  | false =>
  rw [Bool.not_false, loop_true]
  simp only [Bool.false_eq_true, ↓reduceIte]
  iunfold ownFrames at Halive
  icases Halive with ⟨%receiving, %octets, Hkeeping, Hreader⟩
  iunfold ownKeeping at Hkeeping
  icases Hkeeping with ⟨%streams, %heard, %all, Hserial, Hstreams⟩
  -- What the loop keeps when the connection lives on.
  have alive : ∀ (octets : Bytes), ownServed config C W c p octets ∗
      h2.ownReader reader maxBlock none octets ⊢
      if false = true then (True : IProp GF) else ownFrames config C W c p reader maxBlock :=
    fun octets => by
      simp only [Bool.false_eq_true, ↓reduceIte]
      iintro ⟨Hserved, Hreader⟩
      unfold ownFrames
      iexists none, octets
      iframe Hreader
      iapply (ownServed_keeping config C W c p octets).1 $$ Hserved
  wp_auto
  wp_apply h2.wp_Reader_Next $$ Hreader as %verdict %frame %why Hstep
  cases next : H2.nextStep maxBlock receiving octets with
  | more =>
    iunfold h2.stepped at Hstep
    icases Hstep with ⟨%isVerdict, Hreader⟩
    subst isVerdict
    wp_auto
    wp_apply wp_h2Link_read config C W c R total γs q mu l s conn p reader jobs ended maxBlock
      receiving octets (H2.rawFrames_more next) $$ [$Hinv $Hserver $Hlink $Hstarted $Hreading $Hlocked $Hdead $Hwaits
        $Hjobs Hserial Hstreams $Hreader] as %ok ⟨Hstarted, Hreading, Hlocked, Hwaits, Hjobs, %after,
          Hdead, %lives, Halive⟩
    · unfold ownKeeping
      iexists streams, heard, all
      iframe
    cases ok with
    | false =>
      wp_auto
      wp_for_post
      iapply HΦ
      iframe Hstarted Hreading Hlocked Hwaits Hjobs
      iexists after
      iframe
    | true =>
      wp_auto
      wp_for_post
      iframe HΦ l h reader p
      iexists after
      iframe
  | part receiving' rest =>
    iunfold h2.stepped at Hstep
    icases Hstep with ⟨%isVerdict, Hreader⟩
    subst isVerdict
    wp_auto
    wp_for_post
    iframe HΦ l h reader p
    iexists false
    iframe Hdead Hstarted Hreading Hlocked Hwaits Hjobs
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold ownFrames ownKeeping
    iexists receiving', rest
    iframe Hreader
    iexists streams, heard, all
    iframe Hstreams
    iunfold ownSerial at Hserial
    icases Hserial with ⟨%seen, %serial, Hc, Hp, %agrees, %isReceiving, %isAll⟩
    subst isReceiving
    ihave Hc := W.step (tcpConn GF c) seen
      { seen with receiving := receiving' } octets rest heard none maxBlock (by rw [next]; rfl)
      (by rw [next]; intro _ is; cases is) $$ Hc
    icases Hc with ⟨Hc, -⟩
    rw [Option.toList_none, List.nil_append, H2.Step.still_of_none (by rw [next]; rfl)]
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
    wp_apply wp_h2Conn_fail_stream config C W c _ streams stream fits code heard next agrees
      $$ [$Hinv $Hc $Hp $Hstreams] as %ok Hafter
    cases ok with
    | false =>
      wp_auto
      wp_for_post
      iframe HΦ l h reader p
      iexists true
      iframe Hdead Hstarted Hreading Hlocked Hwaits Hjobs
      simp only [↓reduceIte]
      itrivial
    | true =>
      simp only [↓reduceIte]
      wp_auto
      wp_apply wp_h2Conn_advance config C W c _ none rest $$ [$Hinv Hafter] as %ok Hafter
      · iapply (ownServed_keeping config C W c _ rest).1 $$ Hafter
      cases ok with
      | false =>
        wp_auto
        wp_for_post
        iframe HΦ l h reader p
        iexists true
        iframe Hdead Hstarted Hreading Hlocked Hwaits Hjobs
        simp only [↓reduceIte]
        itrivial
      | true =>
        simp only [↓reduceIte]
        wp_auto
        wp_for_post
        iframe HΦ l h reader p
        iexists false
        iframe Hdead Hstarted Hreading Hlocked Hwaits Hjobs
        iapply alive rest
        iframe Hreader
        iapply (ownServed_keeping config C W c _ rest).2 $$ Hafter
  | connectionError code =>
    iunfold h2.stepped at Hstep
    icases Hstep with %isError
    obtain ⟨isVerdict, rfl⟩ := isError
    subst isVerdict
    wp_auto
    iunfold ownSerial at Hserial
    icases Hserial with ⟨%seen, %serial, Hc, Hp, %agrees, %isReceiving, %isAll⟩
    wp_apply wp_h2Conn_fail_connection config C W c _ streams code seen octets heard agrees
      $$ [$Hinv $Hc $Hp]
    wp_for_post
    iframe HΦ l h reader p
    iexists true
    iframe Hdead Hstarted Hreading Hlocked Hwaits Hjobs
    simp only [↓reduceIte]
    itrivial
  | piece piece rest =>
    iunfold h2.stepped at Hstep
    icases Hstep with ⟨%isPiece, Hframe, Hreader⟩
    obtain ⟨isVerdict, fits⟩ := isPiece
    subst isVerdict
    wp_auto
    iunfold ownSerial at Hserial
    icases Hserial with ⟨%seen, %serial, Hc, Hp, %agrees, %isReceiving, %isAll⟩
    subst isReceiving isAll
    iunfold isReceive at Hhandle
    iunfold ownWaits at Hwaits
    icases Hwaits with ⟨%deaf, %ticking, %waiting, %ticks, Hdeaf, Hwaiting, Hticking, Hticks, Hheld⟩
    wp_apply Hhandle $$ [$Hc $Hp $Hstreams $Hframe $Hjobs $Hheld] as %ok ⟨Hjobs, Hheld, Hafter⟩
    · ipureintro; exact ⟨fits, next, agrees⟩
    ihave Hwaits : (ownWaits W.held l : IProp GF) $$ [Hdeaf Hwaiting Hticking Hticks Hheld]
    · unfold ownWaits
      iexists deaf, ticking, waiting, ticks
      iframe
    cases ok with
    | false =>
      wp_auto
      wp_for_post
      iframe HΦ l h reader p
      iexists true
      iframe Hdead Hstarted Hreading Hlocked Hwaits Hjobs
      simp only [↓reduceIte]
      itrivial
    | true =>
      simp only [↓reduceIte]
      wp_auto
      wp_apply wp_h2Conn_advance config C W c _ none rest $$ [$Hinv Hafter] as %ok Hafter
      · iapply (ownServed_keeping config C W c _ rest).1 $$ Hafter
      cases ok with
      | false =>
        wp_auto
        wp_for_post
        iframe HΦ l h reader p
        iexists true
        iframe Hdead Hstarted Hreading Hlocked Hwaits Hjobs
        simp only [↓reduceIte]
        itrivial
      | true =>
        simp only [↓reduceIte]
        wp_auto
        wp_for_post
        iframe HΦ l h reader p
        iexists false
        iframe Hdead Hstarted Hreading Hlocked Hwaits Hjobs
        iapply alive rest
        iframe Hreader
        iapply (ownServed_keeping config C W c _ rest).2 $$ Hafter

/-! ## The connection -/

omit names [HasExt tcpExt] in
/-- `windowWithin` returns the size of a window that a stream may have. -/
theorem wp_windowWithin (size : w64) :
    {{ (True : IProp GF) }} (App (Val (@! windowWithin)) (Val #size))
    {{ (window : w64), RET #window; ⌜65535 ≤ uint.nat window ∧ uint.nat window < 2 ^ 31⌝ }} := by
  wp_start
  unfold firstWindow maxWindow
  wp_auto
  by_cases less : uint.nat size < 65535
  · rw [decide_true_of (by word)]
    wp_auto
    iapply HΦ
    ipureintro
    decide
  rw [decide_false_of (by word)]
  wp_auto
  by_cases more : 2147483647 < uint.nat size
  · rw [decide_true_of (by word)]
    wp_auto
    iapply HΦ
    ipureintro
    decide
  rw [decide_false_of (by word)]
  wp_auto
  iapply HΦ
  ipureintro
  omega

omit names in
/-- `serveHTTP2` serves a connection on which the preface of the client has arrived, and after it
`octets`, and on which nothing was sent. Each handler gets a part of the share `R q` while it runs,
and when `serveHTTP2` returns, all of them have returned: it has all of `R q` again. What the frames
demand, `receive` of the link does (`isReceive`). -/
theorem wp_serveHTTP2_with (R : Qp → IProp GF) [Fractional R] (γs : ServerNames) (s conn : Loc)
    (q : Qp) (h : GoInterfaceOk) (uploads : UploadHandler) (octets : Bytes) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler ∗
        W.inv ∗
        □ (∀ (names : LinkNames) (mu : internal.sync.LockNames) (l p reader jobs ended : Loc)
            (maxBlock : Nat), ⌜l ≠ null⌝ -∗
          isLink config C W c R q mu l s conn p reader jobs ended maxBlock -∗
          structFieldRef h2Link go!"uploads" l ↦□ uploads -∗
          isReceive config C W c R q h p l jobs maxBlock) ∗
        isLog config.Log' ∗ isServer γs R s ∗ ownStarted γs conn c q ∗ R q ∗
        W.own (tcpConn GF c) (H2.Reading.start H2.hpack)
          octets [] ∗ W.held }}
      (App (App (App (App (App (Val (s @!! go.GoType.PointerType server.ty @!! go!"serveHTTP2"))
        (Val #conn)) (Val #(interface.ok h))) (Val #uploads)) (Val #config))
          (Val #(octets : GoString)))
    {{ RET #(); ownStarted γs conn c q ∗ R q }} := by
  wp_start as ⟨#Hinv, #Hreceive, #Hlog, #Hserver, Hstarted, HR, Hc, Hheld⟩
  ihave #Hnumber : isConn conn c $$ [Hstarted]
  · unfold ownStarted; icases Hstarted with ⟨#H, -⟩; iexact H
  unfold isConn maxStreams
  wp_auto
  wp_apply wp_newH2Log $$ [$Hlog] as %log #Hrecord
  wp_apply wp_RemoteAddr as %addr -
  wp_apply wp_windowWithin as %largeWindow %isLargeWindow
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
  generalize «$r0_ptr» = p at *
  ihave Hdates : (ownDateCache «$v8_ptr» : IProp GF) $$ [«$v8»]
  · unfold ownDateCache
    iexists _, _
    iframe
    ipureintro; exact .inl rfl
  have keeps (moved : Loc) (rest : Int) (wider : 0 ≤ rest + (2 ^ 30 - 65535)) : Keeps config c
      { number' := c, addr' := addr, maxHead' := config.MaxHead', maxBody' := config.MaxBody',
        maxLarge' := config.MaxLarge', largeWindow' := largeWindow,
        requestSeconds' := config.RequestSeconds', decoder' := decoder, dates' := «$v8_ptr»,
        log' := log,
        stopping' := false, patient' := false, oldest' := 0, started' := false, last' := 0,
        window' := W64 65535, consumed' := 0, initial' := W64 65535, maxFrame' := W64 16384,
        streams' := slice.nil, moved' := moved }
      slice.nil { H2.Serial.new H2.hpack with consumed := rest } :=
    { number := rfl, maxHead := rfl, maxBody := rfl, started := rfl, last := rfl, window := rfl
      windowSmall := (by decide : 65535 < 2 ^ 31)
      consumed := wider
      consumedSmall := (by decide : uint.nat (W64 0) < 2 ^ 20)
      largeWindow := isLargeWindow
      initial := rfl, maxFrame := rfl
      streams := rfl }
  wp_apply wp_h2Conn_write config C W c _ _ (keeps null 0 (by decide)).number (H2.Reading.start H2.hpack) octets
    [] _ server maySend $$ [$Hinv $Hc $Hp] as %ok ⟨Hp, Hc⟩
  cases ok with
  | false =>
    wp_auto
    iapply HΦ
    iframe
  | true =>
  simp only [↓reduceIte]
  wp_auto
  -- The window of the connection.
  have isMore : uint.nat (W64 1073676289) = 1073676289 := by decide
  obtain ⟨server', maySend', agrees'⟩ := agrees.sendWindow (increment := uint.nat (W64 1073676289))
    (rest := -1073676289) (by rw [isMore]; decide) (by rw [isMore]; decide) (by decide)
  rw [show W64 1073741824 - W64 65535 = W64 1073676289 by decide]
  wp_apply wp_h2Conn_grant config C W c p (W64 0) (W64 1073676289) (by decide) (by rw [isMore]; decide) _
    (keeps null 0 (by decide)).number ((H2.Reading.start H2.hpack).withServer server) octets [] server'
    maySend' $$ [$Hinv $Hc $Hp] as %ok ⟨Hp, Hc⟩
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
  -- The link, and what its lock protects.
  iapply wp_fupd
  wp_apply (wp_map_make1 (K := Loc) (V := Bool)) with %jobs Hrunning
  irename «$r0» => Hl
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %notNull⟩
  generalize «$r0_ptr» = l at *
  icases typedPointsto_split _ _ _ $$ Hl with Hl
  simp only [TypedPointsto.typedPointstoDef]
  icases Hl with ⟨server, c, number, conn, recorder, uploads, mu, dead, deaf, waiting, ticking, ticks, jobs,
    ended, moved, -⟩
  wp_apply sync.wp_NewCond as %ended #Hended
  wp_apply sync.wp_NewCond as %moved #Hmoved
  ipersist server
  ipersist c
  ipersist number
  ipersist conn
  ipersist recorder
  ipersist uploads
  ipersist jobs
  ipersist ended
  ipersist moved
  ihave Hdates : (ownNotes «$v8_ptr» log moved : IProp GF) $$ [Hdates]
  · unfold ownNotes
    iframe Hdates Hrecord
    iexists _
    iexact Hmoved
  imod ghost_map_alloc_empty (GF := GF) (K := Loc) (V := Qp × Wandler.Request × GName)
    with ⟨%γjobs, Hhanded⟩
  imod ghostVar_alloc (GF := GF) () with ⟨%γreading, Hreading⟩
  obtain ⟨names, isJobs, isReading⟩ :
      ∃ names : LinkNames, names.jobs = γjobs ∧ names.reading = γreading :=
    ⟨⟨γjobs, γreading⟩, rfl, rfl⟩
  subst isJobs isReading
  -- No other goroutine has the lock yet, so the connection need not be as the lock protects it.
  wp_apply sync.wp_Mutex_Lock_owned $$ mu as mu
  imod sync.init_Mutex_locked (linkInv config C W c R q l p reader jobs maxBlock) ⊤ _ $$ mu
    with ⟨%mu, #Hmu, Hlocked⟩
  ihave Hwaits : (ownWaits W.held l : IProp GF) $$ [deaf waiting ticking ticks Hheld]
  · unfold ownWaits
    iexists _, _, _, _
    iframe
  ihave Hjobs : (ownJobs W.body R q jobs : IProp GF) $$ [Hrunning Hhanded HR]
  · iapply ownJobs_start W.body R q jobs
    iframe
  ihave Halive : (ownFrames config C W c p reader maxBlock : IProp GF)
    $$ [Hc Hp Hdecoder Hdates Hreader]
  · unfold ownFrames ownKeeping
    iexists none, octets
    iframe Hreader
    iexists slice.nil, [], []
    isplitl
    · iapply ownSerial_intro config C W c
        (seen := ((H2.Reading.start H2.hpack).withServer server).withServer server')
        (receiving := none) (all := []) (keeps moved _ (by decide)) agrees' rfl rfl
      rw [← isHead]
      iframe
    · unfold ownStreams
      iexists []
      isplitl
      · iapply ownSlice_nil
      isplitl
      · iapply ownSliceCap_empty _ rfl (by decide)
      · iapply BigSepL2.bigSepL2_nil.2; itrivial
  ihave #Hlink : (isLink config C W c R q mu l s conn p reader jobs ended maxBlock :
      IProp GF) $$ []
  · unfold isLink
    iframe #
    isplitl
    · iexists log
      iframe #
    · iexists moved
      iframe #
  ihave #Hhandle := Hreceive $$ %names %mu %l %p %reader %jobs %ended %maxBlock %notNull Hlink uploads
  ihave Hreading : (ownReading : IProp GF) $$ [Hreading]
  · unfold ownReading; iexact Hreading
  wp_apply wp_h2Link_frames config C W c R q γs q h mu l s conn p reader jobs ended maxBlock false
    $$ [$Hinv $Hhandle $Hserver $Hlink $Hstarted $Hreading $Hlocked $Hwaits $Hjobs $dead Halive]
    as ⟨Hstarted, Hreading, Hlocked, Hwaits, Hjobs, %after, Hdead, Halive⟩
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iexact Halive
  iunfold ownWaits at Hwaits
  icases Hwaits with ⟨%deaf, %ticking, %waiting, %ticks, Hdeaf, Hwaiting, Hticking, Hticks, Hheld⟩
  wp_auto
  wp_apply sync.Cond.wp_Broadcast $$ Hmoved
  ihave Hwaits : (ownWaits W.held l : IProp GF) $$ [Hdeaf Hwaiting Hticking Hticks Hheld]
  · unfold ownWaits
    iexists true, ticking, waiting, ticks
    iframe
  clear deaf ticking waiting ticks
  -- The handlers that have not returned.
  ihave HI : (∃ dead : Bool,
      "Hdead" ∷ structFieldRef h2Link go!"dead" l ↦ dead ∗
      "Halive" ∷ (if dead then True else ownAlive config C W c p reader maxBlock) ∗
      "Hwaits" ∷ ownWaits W.held l ∗ "Hjobs" ∷ ownJobs W.body R q jobs ∗ "Hreading" ∷ ownReading ∗
      "Hlocked" ∷ sync.ownMutex mu (structFieldRef h2Link go!"mu" l) : IProp GF)
      $$ [Hdead Halive Hwaits Hjobs Hreading Hlocked]
  · iexists after
    iframe
  clear after
  wp_for HI
  icases ownJobs_wait W.body R q jobs $$ Hjobs with ⟨%running, Hrunning, Hclose⟩
  wp_apply wp_map_len_lt $$ Hrunning as ⟨Hrunning, %Hsize⟩
  by_cases Hnone : running.size = 0
  rotate_left
  · rw [show decide (sint.Z (W64 0) < sint.Z (W64 (running.size : Int))) = true from
      decide_eq_true (by word), loop_true]
    icases Hclose with ⟨Hclose, -⟩
    ihave Hjobs := Hclose $$ Hrunning
    wp_auto
    ihave #Hlocker := sync.Mutex_is_Locker mu _
      (linkInv config C W c R q l p reader jobs maxBlock) $$ [] Hmu
    · iPkgInit
    wp_apply sync.Cond.wp_Wait ended _
      iprop(sync.ownMutex mu _ ∗ linkInv config C W c R q l p reader jobs maxBlock)
      $$ [$Hended $Hlocker $Hlocked Hdead Hwaits Halive Hjobs] as ⟨Hlocked, Hinside⟩
    · unfold linkInv
      iexists dead
      iframe Hdead Hwaits
      ileft
      iframe
    iunfold linkInv at Hinside
    icases Hinside with ⟨%dead', Hdead, Hwaits, (⟨Hjobs, Halive⟩ | ⟨-, -, Hended⟩)⟩
    rotate_left
    · iexfalso
      iapply ownReading_exclusive $$ Hreading Hended
    wp_for_post
    iframe HΦ p l log Hstarted
    iexists dead'
    iframe
  · rw [Hnone, show decide (sint.Z (W64 0) < sint.Z (W64 ((0 : Nat) : Int))) = false from rfl,
      loop_false]
    obtain rfl : running = ∅ := (GMap.map_size_empty_iff _).1 Hnone
    icases Hclose with ⟨-, Hall⟩
    ihave HR := Hall $$ %rfl
    wp_auto
    cases dead with
    | true =>
      wp_auto
      wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlocked Hdead Hwaits Hrunning Hreading]
      · inext
        unfold linkInv
        iexists true
        iframe Hdead Hwaits
        iright
        iframe
        ipureintro; rfl
      wp_apply wp_h2Log_endAll $$ Hrecord
      imodintro
      iapply HΦ
      iframe
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      iunfold ownAlive at Halive
      icases Halive with ⟨%receiving, %left, Hkeeping, Hreader, -⟩
      iunfold ownKeeping at Hkeeping
      icases Hkeeping with ⟨%streams, %heard, %all, Hserial, Hstreams⟩
      iunfold ownSerial at Hserial
      icases Hserial with ⟨%seen, %serial, Hc, Hp, %agrees', %isReceiving, %isAll⟩
      iunfold ownConn at Hp
      icases Hp with ⟨%pv, Hp, %same, Hdecoder, Hdates⟩
      wp_auto
      wp_apply wp_h2Conn_goaway config C W c p pv same.number _ (by decide) seen left heard
        serial agrees' same.last $$ [$Hinv $Hc $Hp]
      wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlocked Hdead Hwaits Hrunning Hreading]
      · inext
        unfold linkInv
        iexists true
        iframe Hdead Hwaits
        iright
        iframe
        ipureintro; rfl
      wp_apply wp_h2Log_endAll $$ Hrecord
      imodintro
      iapply HΦ
      iframe

omit names in
/-- `serveHTTP2` for a handler that is called when the whole request has arrived. -/
theorem wp_serveHTTP2 (clear : ∀ seen heard stream, W.Clear seen heard stream)
    (R : Qp → IProp GF) [Fractional R] (γs : ServerNames) (s conn : Loc) (q : Qp) (h : GoInterfaceOk)
    (octets : Bytes) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler ∗
        W.inv ∗ isStreamHandler R C.pre C.toStream.mayGive h ∗
        isLog config.Log' ∗ isServer γs R s ∗ ownStarted γs conn c q ∗ R q ∗
        W.own (tcpConn GF c) (H2.Reading.start H2.hpack)
          octets [] ∗ W.held }}
      (App (App (App (App (App (Val (s @!! go.GoType.PointerType server.ty @!! go!"serveHTTP2"))
        (Val #conn)) (Val #(interface.ok h))) (Val #interface.nil)) (Val #config))
          (Val #(octets : GoString)))
    {{ RET #(); ownStarted γs conn c q ∗ R q }} := by
  iintro %Φ ⟨#Hpkg, #Hinv, #Hhandler, #Hlog, #Hserver, Hstarted, HR, Hc, Hheld⟩ HΦ
  iapply wp_serveHTTP2_with config C W c R γs s conn q h interface.nil octets
    $$ [$Hpkg $Hinv $Hlog $Hserver $Hstarted $HR $Hc $Hheld] HΦ
  iintro !> %names %mu %l %p %reader %jobs %ended %maxBlock %notNull #Hlink #Huploads
  ihave #Hfields : (isLink config C W c R q mu l s conn p reader jobs ended maxBlock :
      IProp GF) $$ []
  · iexact Hlink
  iunfold isLink at Hfields
  iNamed Hfields
  iapply isReceive_whole config C W c clear R q h p l jobs maxBlock
  iframe Hinv conn jobs Huploads
  unfold isHandle
  iintro !> %job %rp %stream %request %share %Ψ !> ⟨#HisJob, #Hbody, #Hhanded, #Hparts, Hturn, Hr, Hpre,
    Hlent⟩ HΨ
  wp_apply wp_h2Link_handle config C W c R q C.pre C.toStream.mayGive request γs h mu l s
    conn p reader jobs ended maxBlock job rp stream request share notNull rfl
    $$ [$Hpkg $Hinv $Hhandler $Hserver $Hlink $HisJob $Hbody $Hhanded $Hparts $Hturn $Hr $Hpre
      $Hlent]
  iapply HΨ
  itrivial

end github_com.iasakura.wandler

end proof

end Perennial
