/-
What the Go program keeps of a connection of HTTP/2 (`h2conn.go`), as `Serial` of
`Wandler/Http/H2/Serial.lean`, and the methods that only look at it or change it.

* `ownConn`: the fields of an `h2Conn`, but for the streams.
* `ownKept`: an `h2Stream`.
* `ownSerial`: the connection, as `ownHttp2` of `Wandler/Framework/StepsH2.lean` has it, together
  with `ownConn`. What the program keeps is right (`Serial.Agrees`).
-/
module

public import Wandler.Http.H2.Hpack
public import Wandler.Http.H2.SerialHead
public import Wandler.Proof.Date
public import Wandler.Proof.Log
public import Wandler.Proof.H2
public import Wandler.Proof.Hpack
public import Wandler.Proof.TcpH2
public import Wandler.Proof.Config
public import Wandler.Proof.H2Conn.Turn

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

/-! ## The state of the program -/

omit [GooseSemantics] [GooseInterp] in
/-- `v` has what the program keeps of the connection, but for the table of the decoder and the
streams. The streams are in the slice `streams`. -/
structure Keeps (v : h2Conn) (streams : GoSlice) (serial : H2.Serial H2.hpack.Table) : Prop where
  number : v.number' = c
  maxHead : v.maxHead' = config.MaxHead'
  maxBody : v.maxBody' = config.MaxBody'
  started : v.started' = serial.started
  last : v.last' = W64 (serial.last : Int)
  window : v.window' = W64 (serial.window : Int)
  windowSmall : serial.window < 2 ^ 31
  /-- The server has made the window of the connection as much larger (`connWindow`). -/
  consumed : (uint.nat v.consumed' : Int) ≤ serial.consumed + (2 ^ 30 - 65535)
  consumedSmall : uint.nat v.consumed' < 2 ^ 20
  largeWindow : 65535 ≤ uint.nat v.largeWindow' ∧ uint.nat v.largeWindow' < 2 ^ 31
  initial : v.initial' = W64 (serial.initial : Int)
  maxFrame : v.maxFrame' = W64 (serial.maxFrame : Int)
  streams : v.streams' = streams

omit [GooseSemantics] [GooseInterp] in
/-- `Keeps` does not look at the streams. -/
theorem Keeps.keep {v : h2Conn} {streams : GoSlice} {serial : H2.Serial H2.hpack.Table}
    (keeps : Keeps config c v streams serial) (all : List H2.Kept) :
    Keeps config c v streams (serial.keep all) := { keeps with }

/-- What the connection has beside the protocol: the value of the field `Date`, the record for
`Config.Log`, of which nothing is said, and the condition variable `moved`, for which the handlers in
`Flush` wait. -/
def ownNotes (dates log moved : Loc) : IProp GF :=
  iprop(ownDateCache dates ∗ isH2Log log ∗ ∃ lock, sync.isCond moved lock)

omit [HasExt tcpExt] names in
theorem ownNotes_log (dates log moved : Loc) :
    ownNotes dates log moved ⊢ (isH2Log log : IProp GF) := by
  unfold ownNotes
  iintro ⟨-, #Hlog, -⟩
  iexact Hlog

omit [HasExt tcpExt] names in
theorem ownNotes_moved (dates log moved : Loc) :
    ownNotes dates log moved ⊢ (∃ lock, sync.isCond moved lock : IProp GF) := by
  unfold ownNotes
  iintro ⟨-, -, #Hmoved⟩
  iexact Hmoved

/-- The `h2Conn` at `p`, but for the streams, which are in the slice `streams`. -/
def ownConn (p : Loc) (streams : GoSlice) (serial : H2.Serial H2.hpack.Table) : IProp GF :=
  iprop(∃ v : h2Conn, p ↦ v ∗ ⌜Keeps config c v streams serial⌝ ∗
    hpack.ownDecoder v.decoder' serial.decoder ∗ ownNotes v.dates' v.log' v.moved')

/-- The server answers a message that it refuses: the response is leaving or has left. -/
def refusing : H2.Progress → Prop
  | .sending (.error _) .. | .answered (.error _) => True
  | .receiving .. | .arrived .. | .handling .. | .streaming .. | .sending (.ok _) .. | .answered (.ok _) |
    .discarding => False

/-- By how many octets the window of a stream may be larger than at first, if the request is large or not. -/
def widened (large : Bool) : Nat := if large then 2 ^ 31 - 1 - 65535 else 0

omit [GooseSemantics] [GooseInterp] names [HasExt tcpExt] in
theorem widened_true : widened true = 2147418112 := by decide

omit [GooseSemantics] [GooseInterp] names [HasExt tcpExt] in
theorem widened_le (large : Bool) : widened large ≤ 2 ^ 31 - 1 - 65535 := by
  cases large <;> decide

omit names [HasExt tcpExt] in
/-- `windowOf` returns the window of the stream, which its requests keeps to. -/
theorem wp_h2Conn_windowOf (p st : Loc) (pv : h2Conn) (v : h2Stream) :
    {{ (p ↦ pv ∗ st ↦ v : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType h2Conn.ty @!! go!"windowOf")) (Val #st))
    {{ (window : w64), RET #window;
        ⌜65535 ≤ uint.nat pv.largeWindow' ∧ uint.nat pv.largeWindow' < 2 ^ 31 →
          uint.nat window ≤ 65535 + widened v.large'⌝ ∗ p ↦ pv ∗ st ↦ v }} := by
  wp_start as ⟨Hp, Hst⟩
  unfold firstWindow
  wp_auto
  cases isLarge : v.large' with
  | false =>
    wp_auto
    iapply HΦ
    iframe
    ipureintro
    exact fun _ => by decide
  | true =>
    wp_auto
    iapply HΦ
    iframe
    ipureintro
    intro right
    rw [widened_true]
    omega

omit names [HasExt tcpExt] in
/-- `enlarge` makes a request large. Then the window of its stream may be as much larger as `enlarge` says. -/
theorem wp_h2Conn_enlarge (p st : Loc) (pv : h2Conn) (v : h2Stream) :
    {{ (p ↦ pv ∗ st ↦ v : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType h2Conn.ty @!! go!"enlarge")) (Val #st))
    {{ (octets : w64), RET #octets;
        ⌜65535 ≤ uint.nat pv.largeWindow' ∧ uint.nat pv.largeWindow' < 2 ^ 31 →
          uint.nat octets + widened v.large' ≤ 2 ^ 31 - 1 - 65535⌝ ∗
        p ↦ pv ∗ st ↦ { v with large' := true } }} := by
  wp_start as ⟨Hp, Hst⟩
  unfold firstWindow
  wp_auto
  cases isLarge : v.large' with
  | true =>
    wp_auto
    iapply HΦ
    rw [show ({ v with large' := true } : h2Stream) = v by rw [← isLarge]]
    iframe
    ipureintro
    exact fun _ => by decide
  | false =>
    wp_auto
    iapply HΦ
    iframe
    ipureintro
    intro right
    unfold widened
    rw [ite_eq_right (by decide)]
    word

omit [GooseSemantics] [GooseInterp] in
/-- `v` has what the program keeps of a stream, but for the progress. The windows have at most 31
bits (6.9.1), and the server sends no content that does not fit in the memory. -/
structure KeepsStream (v : h2Stream) (kept : H2.Kept) : Prop where
  id : v.id' = W64 (kept.stream : Int)
  stream : kept.stream < 2 ^ 31
  credit : v.credit' = W64 (kept.credit : Int)
  sent : v.sent' = W64 (kept.sent : Int)
  consumed : (uint.nat v.consumed' : Int) ≤ kept.consumed + widened v.large'
  /-- While a handler has the request, the client has not sent more than its window allows. -/
  consumedSmall : v.progress' = W64 4 → uint.nat v.consumed' ≤ 65535 + widened v.large'
  creditSmall : kept.credit ≤ 2 ^ 31 + kept.sent
  sentSmall : kept.sent < 2 ^ 63
  /-- 8.1: if the server refuses a message that the client has not ended, the message is malformed, or it
  is too long (`H2.Kept.early`). So `finish` resets the stream with NO_ERROR only in the last case,
  or if the server has answered a request. -/
  early : refusing kept.progress → v.ended' = false → v.malformed' = false → kept.early = true

/-- The server can give the response `response` on the stream `stream`: it has heard of a message on
it, and has what it owes the application for the whole response. -/
def owesAnswer (heard : List (Nat × Except Refusal Wandler.Request)) (stream : Nat)
    (response : Response) : IProp GF :=
  iprop(∃ message, ⌜(stream, message) ∈ heard⌝ ∗
    C.toStream.owed ⟨tcpConn GF c, stream⟩ response true message)

/-- What the program has for the progress of a stream. While a handler has the request, it knows
which request that is, by the `h2Job` of the handler, and how far the handler is with its response
(`Turn`). While the handler waits in `Flush`, it has what permits it to send the response. Once the
handler has returned, it has that for the whole response. -/
def ownProgress (heard : List (Nat × Except Refusal Wandler.Request)) (v : h2Stream)
    (kept : H2.Kept) : H2.Progress → IProp GF
  | .receiving fields content =>
    iprop(⌜v.progress' = W64 0 ∧ v.ended' = false ∧ uint.nat v.consumed' ≤ 65535 + widened v.large' ∧
        kept.sent = 0 ∧ Hpack.listSize fields ≤ config.words.head ∧
        content.length ≤ config.words.body⌝ ∗
      v.fields' ↦* fields.map Wandler.Field.toHpack ∗
      v.content' ↦* content ∗ ownSliceCap w8 v.content' (DFrac.own 1))
  | .arrived _ => iprop(False)
  | .handling request =>
    iprop(⌜v.progress' = W64 4 ∧ kept.sent = 0 ∧ (kept.stream, .ok request) ∈ heard ∧
        v.rest' = []⌝ ∗
      (∃ share : Qp, isHanded v.job' share request) ∗ ownTurn v.job' .whole)
  | .streaming request soFar rest =>
    iprop(⌜v.progress' = W64 4 ∧ kept.sent + rest.length < 2 ^ 63 ∧
        (kept.stream, .ok request) ∈ heard ∧ v.rest' = rest⌝ ∗
      (∃ share : Qp, isHanded v.job' share request) ∗
      W.parts ⟨tcpConn GF c, kept.stream⟩ request ∗
      ((⌜rest = []⌝ ∗ ownTurn v.job' (.runs soFar)) ∨
        ∃ ended, ownTurn v.job' (.waits soFar ended) ∗
          C.progress ⟨tcpConn GF c, kept.stream⟩ request soFar ended))
  | .sending _ response rest =>
    iprop(⌜v.progress' = W64 1 ∧ v.rest' = rest ∧ kept.sent + rest.length < 2 ^ 63⌝ ∗
      owesAnswer C c heard kept.stream response)
  | .answered _ => iprop(False)
  | .discarding => iprop(⌜v.progress' = if v.ended' then W64 3 else W64 2⌝)

/-- The `h2Stream` at `st`, between two frames of the client. -/
def ownKept (heard : List (Nat × Except Refusal Wandler.Request)) (st : Loc) (kept : H2.Kept) :
    IProp GF :=
  iprop(∃ v : h2Stream, st ↦ v ∗ ⌜KeepsStream v kept⌝ ∗
    ownProgress config C W c heard v kept kept.progress)

/-- The streams that the program keeps, in the slice `streams`. -/
def ownStreams (heard : List (Nat × Except Refusal Wandler.Request)) (streams : GoSlice)
    (all : List H2.Kept) : IProp GF :=
  iprop(∃ pointers : List Loc, streams ↦* pointers ∗ ownSliceCap Loc streams (DFrac.own 1) ∗
    [∗list] st;kept ∈ pointers;all, ownKept config C W c heard st kept)

/-- The connection, and what the program keeps of it: the streams `all`, which are in the slice
`streams`. The program has read a part `receiving` of a field block, and `octets` have arrived after
that. -/
def ownSerial (p : Loc) (streams : GoSlice) (receiving : Option H2.Unfinished) (octets : Bytes)
    (heard : List (Nat × Except Refusal Wandler.Request)) (all : List H2.Kept) : IProp GF :=
  iprop(∃ (seen : H2.Reading H2.hpack.Table) (serial : H2.Serial H2.hpack.Table),
    W.own (tcpConn GF c) seen octets heard ∗
    ownConn config c p streams serial ∗
    ⌜serial.Agrees seen.state ∧ seen.receiving = receiving ∧ serial.streams = all⌝)

/-- What the program keeps is right again, after a step. -/
theorem ownSerial_intro {p : Loc} {streams : GoSlice} {receiving : Option H2.Unfinished}
    {octets : Bytes} {heard : List (Nat × Except Refusal Wandler.Request)} {all : List H2.Kept}
    {v : h2Conn} {seen : H2.Reading H2.hpack.Table} {serial : H2.Serial H2.hpack.Table}
    (keeps : Keeps config c v streams serial) (agrees : serial.Agrees seen.state)
    (isReceiving : seen.receiving = receiving) (isAll : serial.streams = all) :
    W.own (tcpConn GF c) seen octets heard ∗ p ↦ v ∗
        hpack.ownDecoder v.decoder' serial.decoder ∗ ownNotes v.dates' v.log' v.moved' ⊢
      ownSerial config C W c p streams receiving octets heard all := by
  unfold ownSerial ownConn
  iintro ⟨Hc, Hp, Hdecoder, Hdates⟩
  iexists seen, serial
  iframe Hc
  isplitl
  · iexists v
    iframe
    ipureintro; exact keeps
  · ipureintro; exact ⟨agrees, isReceiving, isAll⟩

/-- A stream is as the program keeps it, after a step. -/
theorem ownKept_intro {heard : List (Nat × Except Refusal Wandler.Request)} {st : Loc}
    {v : h2Stream} {kept : H2.Kept} (keeps : KeepsStream v kept) :
    st ↦ v ∗ ownProgress config C W c heard v kept kept.progress ⊢
      ownKept config C W c heard st kept := by
  unfold ownKept
  iintro ⟨Hst, Hmessage⟩
  iexists v
  iframe
  ipureintro; exact keeps

/-! ## Writing -/

omit go_gctx [HasExt tcpExt] [GooseSemantics] [GooseInterp] names in
theorem word_nat (x : w64) : W64 ((uint.nat x : Nat) : Int) = x := by word

omit names in
/-- `write` sends octets that the server may send by what it has read. They show the next parts of
`answer`. The server keeps what it needs for the answer until the response is complete. -/
theorem wp_h2Conn_write_parts (p : Loc) (v : h2Conn) (number : v.number' = c)
    (seen : H2.Reading H2.hpack.Table) (octets : Bytes)
    (heard : List (Nat × Except Refusal Wandler.Request)) (out : Bytes)
    (server : H2.ServerSide H2.hpack.Table) (parts : List (Nat × H2.Part))
    (maySend : H2.MaySendAll H2.hpack seen.state out server parts) (answer : Option H2.Answer)
    (answers : H2.Answers (tcpConn GF c) heard seen.state.server.responses parts answer)
    (late : H2.Late octets heard seen.state.server.responses answer) :
    {{ W.inv ∗
        W.own (tcpConn GF c) seen octets heard ∗ p ↦ v ∗
        C.owes (tcpConn GF c) answer }}
      (App (Val (p @!! go.GoType.PointerType h2Conn.ty @!! go!"write")) (Val #(out : GoString)))
    {{ (ok : Bool), RET #ok; p ↦ v ∗
        if ok then
          W.own (tcpConn GF c) (seen.withServer server) octets heard ∗
            C.owesAfter (tcpConn GF c) parts answer
        else True }} := by
  wp_start as ⟨#Hinv, Hc, Hp, Howed⟩
  wp_auto
  rw [number]
  wp_apply wp_Write_http2 config.words H2.hpack C W c seen octets heard out server
    parts maySend answer answers late $$ [$Hinv $Hc $Howed] as %ok Hc
  iapply HΦ
  iframe

omit names in
/-- `writeData` is `write` of the two strings as one. -/
theorem wp_h2Conn_writeData (p : Loc) (v : h2Conn) (number : v.number' = c)
    (seen : H2.Reading H2.hpack.Table) (octets : Bytes)
    (heard : List (Nat × Except Refusal Wandler.Request)) (out data : GoString)
    (server : H2.ServerSide H2.hpack.Table) (parts : List (Nat × H2.Part))
    (maySend : H2.MaySendAll H2.hpack seen.state (out ++ data) server parts)
    (answer : Option H2.Answer)
    (answers : H2.Answers (tcpConn GF c) heard seen.state.server.responses parts answer)
    (late : H2.Late octets heard seen.state.server.responses answer) :
    {{ W.inv ∗
        W.own (tcpConn GF c) seen octets heard ∗ p ↦ v ∗
        C.owes (tcpConn GF c) answer }}
      (App (App (Val (p @!! go.GoType.PointerType h2Conn.ty @!! go!"writeData")) (Val #out))
        (Val #data))
    {{ (ok : Bool), RET #ok; p ↦ v ∗
        if ok then
          W.own (tcpConn GF c) (seen.withServer server) octets heard ∗
            C.owesAfter (tcpConn GF c) parts answer
        else True }} := by
  wp_start as ⟨#Hinv, Hc, Hp, Howed⟩
  wp_auto
  rw [number]
  wp_apply wp_WriteParts_http2 config.words H2.hpack C W c seen octets heard out data
    go!"" server parts (by rw [show (go!"" : GoString) = [] from rfl, List.append_nil]; exact maySend)
    answer answers late $$ [$Hinv $Hc $Howed] as %ok Hc
  iapply HΦ
  iframe

omit names in
/-- `write` sends octets that show nothing of a response. -/
theorem wp_h2Conn_write (p : Loc) (v : h2Conn) (number : v.number' = c)
    (seen : H2.Reading H2.hpack.Table) (octets : Bytes)
    (heard : List (Nat × Except Refusal Wandler.Request)) (out : Bytes)
    (server : H2.ServerSide H2.hpack.Table)
    (maySend : H2.MaySendAll H2.hpack seen.state out server []) :
    {{ W.inv ∗
        W.own (tcpConn GF c) seen octets heard ∗ p ↦ v }}
      (App (Val (p @!! go.GoType.PointerType h2Conn.ty @!! go!"write")) (Val #(out : GoString)))
    {{ (ok : Bool), RET #ok; p ↦ v ∗
        if ok then
          W.own (tcpConn GF c) (seen.withServer server) octets heard
        else True }} := by
  iintro %Φ ⟨#Hinv, Hc, Hp⟩ HΦ
  wp_apply wp_h2Conn_write_parts config C W c p v number seen octets heard out server [] maySend none
    rfl nofun $$ [$Hinv $Hc $Hp] as %ok ⟨Hp, Hc⟩
  · unfold PartsContract.owes; itrivial
  iapply HΦ
  iframe Hp
  cases ok with
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
  | true =>
    simp only [↓reduceIte]
    icases Hc with ⟨Hc, -⟩
    iexact Hc

omit names in
/-- `goaway` ends the connection. `serial` is what the program has kept of the state `seen`; after
the decoder has read a field block, its table is another one. -/
theorem wp_h2Conn_goaway (p : Loc) (v : h2Conn) (number : v.number' = c)
    (code : w64) (isCode : uint.nat code < 2 ^ 32)
    (seen : H2.Reading H2.hpack.Table) (octets : Bytes)
    (heard : List (Nat × Except Refusal Wandler.Request)) (serial : H2.Serial H2.hpack.Table)
    (agrees : serial.Agrees seen.state) (last : v.last' = W64 (serial.last : Int)) :
    {{ W.inv ∗
        W.own (tcpConn GF c) seen octets heard ∗ p ↦ v }}
      (App (Val (p @!! go.GoType.PointerType h2Conn.ty @!! go!"goaway")) (Val #code))
    {{ RET #false; (True : IProp GF) }} := by
  wp_start as ⟨#Hinv, Hc, Hp⟩
  obtain ⟨server, maySend⟩ := agrees.sendGoaway isCode
  have small := agrees.bounds.1
  wp_auto
  wp_apply h2.wp_Encode_plain (.goaway serial.last (uint.nat code) []) trivial
    ⟨small, isCode⟩ rfl (by
      unfold H2.Frame.toGo
      dsimp only
      rw [word_nat, last]
      rfl)
  wp_apply wp_h2Conn_write config C W c p v number seen octets heard _ server maySend
    $$ [$Hinv $Hc $Hp] as %ok -
  iapply HΦ
  itrivial

/-! ## The streams -/

/-- The streams that the program keeps but for the one at `st`, which is between `front` and
`back`. -/
def ownOthers (heard : List (Nat × Except Refusal Wandler.Request)) (streams : GoSlice) (st : Loc)
    (front back : List H2.Kept) : IProp GF :=
  iprop(∃ before after : List Loc, streams ↦* (before ++ st :: after) ∗
    ownSliceCap Loc streams (DFrac.own 1) ∗
    ([∗list] st;kept ∈ before;front, ownKept config C W c heard st kept) ∗
    [∗list] st;kept ∈ after;back, ownKept config C W c heard st kept)

/-- A stream is at its place again. -/
theorem ownOthers_put (heard : List (Nat × Except Refusal Wandler.Request)) (streams : GoSlice)
    (st : Loc) (front back : List H2.Kept) (kept : H2.Kept) :
    ownOthers config C W c heard streams st front back ∗ ownKept config C W c heard st kept ⊢
      ownStreams config C W c heard streams (front ++ kept :: back) := by
  unfold ownOthers ownStreams
  iintro ⟨⟨%before, %after, Hs, Hcap, Hfront, Hback⟩, Hst⟩
  iexists before ++ st :: after
  iframe Hs Hcap
  iapply BigSepL2.bigSepL2_app_wand $$ Hfront
  iapply BigSepL2.bigSepL2_cons.2
  iframe

/-- What the server has of a stream is only about the messages on it. -/
theorem ownKept_same {heard more : List (Nat × Except Refusal Wandler.Request)} (st : Loc)
    (kept : H2.Kept) (sub : ∀ request ∈ heard, request.1 = kept.stream → request ∈ more) :
    ownKept config C W c heard st kept ⊢ ownKept config C W c more st kept := by
  unfold ownKept
  iintro ⟨%v, Hst, %keeps, Hmessage⟩
  iexists v
  iframe Hst
  isplitr
  · ipureintro; exact keeps
  generalize kept.progress = progress
  cases progress with
  | receiving | arrived | answered | discarding => unfold ownProgress; iexact Hmessage
  | handling request =>
    unfold ownProgress
    icases Hmessage with ⟨%right, Hjob⟩
    isplitr
    · ipureintro; exact ⟨right.1, right.2.1, sub _ right.2.2.1 rfl, right.2.2.2⟩
    · iexact Hjob
  | streaming request soFar rest =>
    unfold ownProgress
    icases Hmessage with ⟨%right, Hjob⟩
    isplitr
    · ipureintro; exact ⟨right.1, right.2.1, sub _ right.2.2.1 rfl, right.2.2.2⟩
    · iexact Hjob
  | sending request response rest =>
    unfold ownProgress owesAnswer
    icases Hmessage with ⟨%right, %m, %mem, Howed⟩
    isplitr
    · ipureintro; exact right
    iexists m
    iframe Howed
    ipureintro; exact sub _ mem rfl

/-- The server may have heard of more requests. -/
theorem ownKept_mono {heard more : List (Nat × Except Refusal Wandler.Request)}
    (sub : ∀ request ∈ heard, request ∈ more) (st : Loc) (kept : H2.Kept) :
    ownKept config C W c heard st kept ⊢ ownKept config C W c more st kept :=
  ownKept_same config C W c st kept fun request mem _ => sub request mem

/-- The server has nothing more to answer on the stream `stream`. The streams are others. -/
theorem ownStreams_forget {heard : List (Nat × Except Refusal Wandler.Request)} (stream : Nat)
    (streams : GoSlice) (all : List H2.Kept) (others : ∀ kept ∈ all, kept.stream ≠ stream) :
    ownStreams config C W c heard streams all ⊢
      ownStreams config C W c (heard.filter fun message => message.1 ≠ stream) streams all := by
  unfold ownStreams
  iintro ⟨%pointers, Hs, Hcap, Hall⟩
  iexists pointers
  iframe Hs Hcap
  iapply BigSepL2.bigSepL2_mono (fun _ isAt => ownKept_same config C W c _ _ fun request mem same =>
    List.mem_filter.2 ⟨mem, by
      simpa [same] using others _ (List.mem_of_getElem? isAt)⟩) $$ Hall

theorem ownOthers_forget {heard : List (Nat × Except Refusal Wandler.Request)} (stream : Nat)
    (streams : GoSlice) (st : Loc) (front back : List H2.Kept)
    (others : ∀ kept ∈ front ++ back, kept.stream ≠ stream) :
    ownOthers config C W c heard streams st front back ⊢
      ownOthers config C W c (heard.filter fun message => message.1 ≠ stream) streams st front
        back := by
  unfold ownOthers
  iintro ⟨%before, %after, Hs, Hcap, Hfront, Hback⟩
  iexists before, after
  iframe Hs Hcap
  isplitl [Hfront]
  · iapply BigSepL2.bigSepL2_mono (fun _ isAt => ownKept_same config C W c _ _
      fun request mem same => List.mem_filter.2 ⟨mem, by
        simpa [same] using others _ (List.mem_append_left _ (List.mem_of_getElem? isAt))⟩) $$ Hfront
  · iapply BigSepL2.bigSepL2_mono (fun _ isAt => ownKept_same config C W c _ _
      fun request mem same => List.mem_filter.2 ⟨mem, by
        simpa [same] using others _ (List.mem_append_right _ (List.mem_of_getElem? isAt))⟩) $$ Hback

theorem ownStreams_mono {heard more : List (Nat × Except Refusal Wandler.Request)}
    (sub : ∀ request ∈ heard, request ∈ more) (streams : GoSlice) (all : List H2.Kept) :
    ownStreams config C W c heard streams all ⊢ ownStreams config C W c more streams all := by
  unfold ownStreams
  iintro ⟨%pointers, Hs, Hcap, Hall⟩
  iexists pointers
  iframe Hs Hcap
  iapply BigSepL2.bigSepL2_mono (fun _ _ => ownKept_mono config C W c sub _ _) $$ Hall

theorem ownOthers_mono {heard more : List (Nat × Except Refusal Wandler.Request)}
    (sub : ∀ request ∈ heard, request ∈ more) (streams : GoSlice) (st : Loc)
    (front back : List H2.Kept) :
    ownOthers config C W c heard streams st front back ⊢
      ownOthers config C W c more streams st front back := by
  unfold ownOthers
  iintro ⟨%before, %after, Hs, Hcap, Hfront, Hback⟩
  iexists before, after
  iframe Hs Hcap
  isplitl [Hfront]
  · iapply BigSepL2.bigSepL2_mono (fun _ _ => ownKept_mono config C W c sub _ _) $$ Hfront
  · iapply BigSepL2.bigSepL2_mono (fun _ _ => ownKept_mono config C W c sub _ _) $$ Hback

/-- The number of a stream, which is in its `h2Stream`. -/
theorem ownKept_not_null (heard : List (Nat × Except Refusal Wandler.Request)) (st : Loc)
    (kept : H2.Kept) : ownKept config C W c heard st kept ⊢ ⌜st ≠ null⌝ := by
  unfold ownKept
  iintro ⟨%v, Hst, -⟩
  iapply typedPointsto_not_null $$ Hst

omit names in
/-- `isIdle` says whether a stream is not one that the client has opened. -/
theorem wp_h2Conn_isIdle (p : Loc) (v : h2Conn) (id : w64) :
    {{ (p ↦ v : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType h2Conn.ty @!! go!"isIdle")) (Val #id))
    {{ RET #(decide (¬ (H2.byClient (uint.nat id) ∧ uint.nat id ≤ uint.nat v.last')));
        p ↦ v }} := by
  wp_start as Hp
  wp_auto
  unfold H2.byClient
  by_cases even : id % W64 2 = W64 0
  · rw [decide_true_of even, decide_true_of (by word)]
    wp_auto
    iapply HΦ $$ Hp
  · rw [decide_false_of even]
    wp_auto
    rw [show decide (uint.Z v.last' < uint.Z id) =
      decide (¬ (uint.nat id % 2 = 1 ∧ uint.nat id ≤ uint.nat v.last')) from
        decide_eq_decide.2 (by word)]
    iapply HΦ $$ Hp

/-- `find` returns the stream with the number `id`, if the program keeps it. -/
theorem wp_h2Conn_find (p : Loc) (v : h2Conn) (id : w64) (all : List H2.Kept)
    (heard : List (Nat × Except Refusal Wandler.Request)) :
    {{ p ↦ v ∗ ownStreams config C W c heard v.streams' all }}
      (App (Val (p @!! go.GoType.PointerType h2Conn.ty @!! go!"find")) (Val #id))
    {{ (st : Loc), RET #st; p ↦ v ∗
        ((⌜st = null ∧ ∀ kept ∈ all, kept.stream ≠ uint.nat id⌝ ∗
            ownStreams config C W c heard v.streams' all) ∨
          ∃ front kept back,
            ⌜st ≠ null ∧ all = front ++ kept :: back ∧ kept.stream = uint.nat id⌝ ∗
            ownKept config C W c heard st kept ∗
            ownOthers config C W c heard v.streams' st front back) }} := by
  wp_start as ⟨Hp, Hstreams⟩
  unfold ownStreams
  icases Hstreams with ⟨%pointers, Hs, Hcap, Hall⟩
  wp_auto
  ihave %Hlen := ownSlice_len $$ Hs
  ihave %Hsame := BigSepL2.bigSepL2_length $$ Hall
  ihave HI : (∃ (before after : List Loc) (front back : List H2.Kept) (st : Loc),
      "i" ∷ i_ptr ↦ W64 (before.length : Int) ∗ "st" ∷ st_ptr ↦ st ∗
      "%Hsplit" ∷ ⌜pointers = before ++ after ∧ all = front ++ back ∧
        before.length = front.length ∧ ∀ kept ∈ front, kept.stream ≠ uint.nat id⌝ : IProp GF)
    $$ [i st]
  · iexists [], pointers, [], all, _
    iframe
    ipureintro; exact ⟨rfl, rfl, rfl, fun _ h => by cases h⟩
  wp_for HI
  obtain ⟨rfl, rfl, same, absent⟩ := Hsplit
  cases after with
  | nil =>
    obtain rfl : back = [] := List.eq_nil_of_length_eq_zero (by
      simp only [List.length_append, List.length_nil] at Hsame; omega)
    simp only [List.append_nil] at Hlen Hsame ⊢
    rw [loop_off (by word)]
    wp_auto
    iapply HΦ
    iframe Hp
    ileft
    isplitr
    · ipureintro; exact ⟨rfl, absent⟩
    iexists before
    iframe
  | cons l after =>
    cases back with
    | nil => simp only [List.length_append, List.length_nil, List.length_cons] at Hsame; omega
    | cons kept back =>
    simp only [List.length_append, List.length_cons] at Hlen Hsame
    rw [loop_on (by word)]
    wp_auto
    have Hi : sint.Z (W64 (before.length : Int)) = (before.length : Int) := by word
    rw [ite_eq_left (by word)]
    wp_apply wp_load_slice_index v.streams' _ _ _ l (by omega) $$ [Hs] as Hs
    · iframe Hs
      ipureintro
      rw [Hi]; simp
    icases (BigSepL2.bigSepL2_append (.inl same)).1 $$ Hall with ⟨Hfront, Hrest⟩
    icases BigSepL2.bigSepL2_cons.1 $$ Hrest with ⟨Hst, Hback⟩
    iunfold ownKept at Hst
    icases Hst with ⟨%sv, Hst, %keeps, Hmessage⟩
    wp_auto
    have isId : sv.id' = id ↔ kept.stream = uint.nat id := by
      rw [keeps.id]; have := keeps.stream; constructor <;> intro _ <;> word
    by_cases here : kept.stream = uint.nat id
    · rw [decide_true_of (isId.2 here)]
      wp_auto
      wp_for_post
      icases typedPointsto_not_null_dup _ _ _ $$ Hst with ⟨Hst, %Hnull⟩
      iapply HΦ
      iframe Hp
      iright
      iexists front, kept, back
      isplitr
      · ipureintro; exact ⟨Hnull, rfl, here⟩
      isplitl [Hst Hmessage]
      · unfold ownKept
        iexists sv
        iframe Hst Hmessage
        ipureintro; exact keeps
      · unfold ownOthers
        iexists before, after
        iframe
    · rw [decide_false_of (mt isId.1 here)]
      wp_auto
      wp_for_post
      iframe Hp Hcap Hs HΦ
      isplitl [Hfront Hback Hst Hmessage]
      · iapply BigSepL2.bigSepL2_app_wand $$ Hfront
        iapply BigSepL2.bigSepL2_cons.2
        iframe Hback
        unfold ownKept
        iexists sv
        iframe Hst Hmessage
        ipureintro; exact keeps
      iframe
      iexists before ++ [l], after, front ++ [kept], back, l
      rw [show W64 (before.length : Int) + W64 1 = W64 ((before ++ [l]).length : Int) by
        simp only [List.length_append, List.length_singleton]; word]
      iframe
      ipureintro
      refine ⟨by simp, by simp, by simp [same], fun other mem => ?_⟩
      rcases List.mem_append.1 mem with mem | mem
      · exact absent other mem
      · exact List.mem_singleton.1 mem ▸ here

/-- `active` counts streams. The proof does not need how many there are. -/
theorem wp_h2Conn_active (p : Loc) (v : h2Conn) (all : List H2.Kept)
    (heard : List (Nat × Except Refusal Wandler.Request)) :
    {{ p ↦ v ∗ ownStreams config C W c heard v.streams' all }}
      (App (Val (p @!! go.GoType.PointerType h2Conn.ty @!! go!"active")) (Val #()))
    {{ (n : w64), RET #n; p ↦ v ∗ ownStreams config C W c heard v.streams' all }} := by
  wp_start as ⟨Hp, Hstreams⟩
  unfold receiving sending
  iunfold ownStreams at Hstreams
  icases Hstreams with ⟨%pointers, Hs, Hcap, Hall⟩
  wp_auto
  ihave %Hlen := ownSlice_len $$ Hs
  ihave %Hsame := BigSepL2.bigSepL2_length $$ Hall
  ihave HI : (∃ (i : Nat) (st : Loc) (n : w64),
      "i" ∷ i_ptr ↦ W64 (i : Int) ∗ "st" ∷ st_ptr ↦ st ∗ "n" ∷ n_ptr ↦ n ∗
      "%Hi" ∷ ⌜i ≤ pointers.length⌝ : IProp GF) $$ [i st n]
  · iexists 0, _, _
    iframe
    ipureintro; exact Nat.zero_le _
  wp_for HI
  by_cases last : i = pointers.length
  · rw [loop_off (by word)]
    wp_auto
    iapply HΦ
    iframe Hp
    unfold ownStreams
    iexists pointers
    iframe
  have below : i < pointers.length := by omega
  rw [loop_on (by word)]
  wp_auto
  have isI : sint.Z (W64 (i : Int)) = (i : Int) := by word
  rw [ite_eq_left (by word)]
  wp_apply wp_load_slice_index v.streams' _ _ _ pointers[i] (by omega) $$ [Hs] as Hs
  · iframe Hs
    ipureintro
    rw [isI]; simp
  icases BigSepL2.bigSepL2_lookup_acc (i := i) (List.getElem?_eq_getElem below)
    (List.getElem?_eq_getElem (Hsame ▸ below)) $$ Hall with ⟨Hst, Hall⟩
  iunfold ownKept at Hst
  icases Hst with ⟨%sv, Hst, %keeps, Hmessage⟩
  wp_auto
  wp_bind (If _ _ _)
  iapply wp_wand (Φ := fun answer => iprop(⌜answer = executeVal⌝ ∗ ∃ n : w64,
    st_ptr ↦ pointers[i] ∗ n_ptr ↦ n ∗ pointers[i] ↦ sv)) $$ [st n Hst]
  · by_cases first : sv.progress' = W64 0
    · rw [decide_true_of first]
      wp_auto
      iframe
      itrivial
    rw [decide_false_of first]
    wp_auto
    by_cases second : sv.progress' = W64 1
    · rw [decide_true_of second]
      wp_auto
      iframe
      itrivial
    · rw [decide_false_of second]
      wp_auto
      iframe
      itrivial
  iintro %answer ⟨%isAnswer, %next, st, n, Hst⟩
  subst isAnswer
  wp_for_post
  iframe Hp Hcap Hs HΦ
  isplitl [Hall Hst Hmessage]
  · iapply Hall
    unfold ownKept
    iexists sv
    iframe Hst Hmessage
    ipureintro; exact keeps
  iframe
  iexists i + 1, _, next
  rw [show W64 (i : Int) + W64 1 = W64 ((i + 1 : Nat) : Int) by word]
  iframe
  ipureintro; omega

/-- `forget` removes some of the streams. -/
theorem wp_h2Conn_forget (p : Loc) (streams : GoSlice) (receiving : Option H2.Unfinished)
    (octets : Bytes) (heard : List (Nat × Except Refusal Wandler.Request)) (all : List H2.Kept) :
    {{ ownSerial config C W c p streams receiving octets heard all ∗
        ownStreams config C W c heard streams all }}
      (App (Val (p @!! go.GoType.PointerType h2Conn.ty @!! go!"forget")) (Val #()))
    {{ (streams : GoSlice) (all : List H2.Kept), RET #();
        ownSerial config C W c p streams receiving octets heard all ∗
        ownStreams config C W c heard streams all }} := by
  wp_start as ⟨Hserial, Hstreams⟩
  unfold maxDiscarding closed discarding
  iunfold ownSerial at Hserial
  icases Hserial with ⟨%seen, %serial, Hc, Hp, %agrees, %isReceiving, %isAll⟩
  iunfold ownConn at Hp
  icases Hp with ⟨%v, Hp, %keeps, Hdecoder, Hdates⟩
  obtain rfl := keeps.streams
  wp_auto
  wp_apply wp_h2Conn_active config C W c p v all heard $$ [$Hp $Hstreams] as %count ⟨Hp, Hstreams⟩
  iunfold ownStreams at Hstreams
  icases Hstreams with ⟨%pointers, Hs, Hcap, Hall⟩
  ihave %Hlen := ownSlice_len $$ Hs
  ihave %Hsame := BigSepL2.bigSepL2_length $$ Hall
  ihave HI : (∃ (i : Nat) (st : Loc) (found : Bool),
      "i" ∷ i_ptr ↦ W64 (i : Int) ∗ "st" ∷ st_ptr ↦ st ∗ "found" ∷ found_ptr ↦ found ∗
      "%Hi" ∷ ⌜i ≤ pointers.length⌝ : IProp GF) $$ [i st found]
  · iexists 0, _, _
    iframe
    ipureintro; exact Nat.zero_le _
  wp_for HI
  by_cases last : i = pointers.length
  · rw [loop_off (by word)]
    wp_auto
    cases found with
    | false =>
      wp_auto
      iapply HΦ $$ %v.streams' %all
      isplitl [Hc Hp Hdecoder Hdates]
      · unfold ownSerial ownConn
        iexists seen, serial
        iframe Hc
        isplitl
        · iexists v; iframe; ipureintro; exact keeps
        · ipureintro; exact ⟨agrees, isReceiving, isAll⟩
      · unfold ownStreams
        iexists pointers
        iframe
    | true =>
    wp_auto
    ihave HI : (∃ (i : Nat) (st : Loc) (n : w64) (sl : GoSlice) (left : List Loc)
        (streams : List H2.Kept),
        "i" ∷ i_ptr ↦ W64 (i : Int) ∗ "st" ∷ st_ptr ↦ st ∗ "n" ∷ n_ptr ↦ n ∗
        "streams" ∷ streams_ptr ↦ sl ∗ "Hleft" ∷ sl ↦* left ∗
        "Hleftcap" ∷ ownSliceCap Loc sl (DFrac.own 1) ∗
        "Hstreams" ∷ ([∗list] st;kept ∈ left;streams, ownKept config C W c heard st kept) ∗
        "Hall" ∷ ([∗list] st;kept ∈ pointers.drop i;all.drop i, ownKept config C W c heard st kept) ∗
        "%Hi" ∷ ⌜i ≤ pointers.length ∧ (streams ++ all.drop i).Sublist all⌝ : IProp GF)
      $$ [i st n streams Hall]
    · iexists 0, _, _, _, [], []
      iframe
      isplitl []
      · iapply ownSlice_nil
      isplitl []
      · iapply ownSliceCap_nil
      isplitl []
      · iapply BigSepL2.bigSepL2_nil.2; itrivial
      ipureintro; exact ⟨Nat.zero_le _, List.Sublist.refl _⟩
    clear Hi last i
    wp_for HI
    obtain ⟨Hi, less⟩ := Hi
    by_cases last : i = pointers.length
    · rw [decide_false_of (P := sint.Z (W64 (i : Int)) < sint.Z v.streams'.len) (by word),
        ite_eq_right (by simp), ite_eq_right (by simp)]
      wp_auto
      iapply HΦ $$ %sl %streams
      isplitl [Hc Hp Hdecoder Hdates]
      · unfold ownSerial ownConn
        iexists seen, { serial with streams }
        iframe Hc
        isplitl
        · iexists _
          iframe Hp Hdecoder Hdates
          ipureintro
          exact { keeps with streams := rfl }
        · ipureintro
          refine ⟨agrees.forget ?_, isReceiving, rfl⟩
          rw [isAll]
          rw [List.drop_eq_nil_of_le (by omega), List.append_nil] at less
          exact less
      · unfold ownStreams
        iexists left
        iframe
    have below : i < pointers.length := by omega
    have isI : sint.Z (W64 (i : Int)) = (i : Int) := by word
    rw [decide_true_of (P := sint.Z (W64 (i : Int)) < sint.Z v.streams'.len) (by word),
      ite_eq_left rfl]
    wp_auto
    rw [ite_eq_left (by word)]
    wp_apply wp_load_slice_index v.streams' _ _ _ pointers[i] (by omega) $$ [Hs] as Hs
    · iframe Hs
      ipureintro
      rw [isI]; simp
    rw [List.drop_eq_getElem_cons below, List.drop_eq_getElem_cons (l := all) (i := i)
      (by omega)]
    icases BigSepL2.bigSepL2_cons.1 $$ Hall with ⟨Hst, Hall⟩
    iunfold ownKept at Hst
    icases Hst with ⟨%sv, Hst, %right, Hmessage⟩
    wp_auto
    rw [List.drop_eq_getElem_cons (l := all) (i := i) (by omega)] at less
    wp_bind (If _ (Val #true) _)
    iapply wp_wand (Φ := fun answer => iprop(∃ gone : Bool, ⌜answer = #gone⌝ ∗
      st_ptr ↦ pointers[i] ∗ n_ptr ↦ n ∗ left_ptr ↦ count + W64 100 ∗ pointers[i] ↦ sv))
      $$ [st n left Hst]
    · by_cases over : sv.progress' = W64 3
      · rw [decide_true_of over]
        wp_auto
        iexists true
        iframe
        itrivial
      rw [decide_false_of over]
      wp_auto
      by_cases dropped : sv.progress' = W64 2
      · rw [decide_true_of dropped]
        wp_auto
        iexists _
        iframe
        itrivial
      · rw [decide_false_of dropped]
        wp_auto
        iexists false
        iframe
        itrivial
    iintro %answer ⟨%gone, %isAnswer, st, n, left, Hst⟩
    subst isAnswer
    cases gone with
    | true =>
      wp_auto
      wp_for_post
      iframe
      iexists i + 1, _, _, sl, left, streams
      rw [show W64 (i : Int) + W64 1 = W64 ((i + 1 : Nat) : Int) by word]
      iframe
      ipureintro
      exact ⟨by omega, (List.Sublist.append_left (List.sublist_cons_self _ _) _).trans less⟩
    | false =>
      wp_auto
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %one ⟨Hone, -⟩
      wp_auto
      wp_apply wp_slice_append $$ [$Hleft $Hleftcap $Hone] as %sl' ⟨Hleft, Hleftcap, -⟩
      wp_for_post
      iframe
      iexists i + 1, _, n, sl', left ++ [pointers[i]], streams ++ [all[i]]
      rw [show W64 (i : Int) + W64 1 = W64 ((i + 1 : Nat) : Int) by word]
      iframe i st n streams Hleft Hleftcap Hall
      isplitl [Hstreams Hst Hmessage]
      · iapply BigSepL2.bigSepL2_app_wand $$ Hstreams
        iapply BigSepL2.bigSepL2_singleton.2
        unfold ownKept
        iexists sv
        iframe Hst Hmessage
        ipureintro; exact right
      ipureintro
      exact ⟨by omega, by rw [List.append_assoc]; exact less⟩
  have below : i < pointers.length := by omega
  rw [loop_on (by word)]
  wp_auto
  have isI : sint.Z (W64 (i : Int)) = (i : Int) := by word
  rw [ite_eq_left (by word)]
  wp_apply wp_load_slice_index v.streams' _ _ _ pointers[i] (by omega) $$ [Hs] as Hs
  · iframe Hs
    ipureintro
    rw [isI]; simp
  icases BigSepL2.bigSepL2_lookup_acc (i := i) (List.getElem?_eq_getElem below)
    (List.getElem?_eq_getElem (Hsame ▸ below)) $$ Hall with ⟨Hst, Hall⟩
  iunfold ownKept at Hst
  icases Hst with ⟨%sv, Hst, %right, Hmessage⟩
  wp_auto
  wp_bind (If _ _ _)
  iapply wp_wand (Φ := fun answer => iprop(⌜answer = executeVal⌝ ∗ ∃ found : Bool,
    st_ptr ↦ pointers[i] ∗ found_ptr ↦ found ∗ pointers[i] ↦ sv)) $$ [st found Hst]
  · by_cases over : sv.progress' = W64 3
    · rw [decide_true_of over]
      wp_auto
      iframe
      itrivial
    · rw [decide_false_of over]
      wp_auto
      iframe
      itrivial
  iintro %answer ⟨%isAnswer, %next, st, found, Hst⟩
  subst isAnswer
  wp_for_post
  iframe
  isplitl [Hall Hst Hmessage]
  · iapply Hall
    unfold ownKept
    iexists sv
    iframe Hst Hmessage
    ipureintro; exact right
  iexists i + 1, _, next
  rw [show W64 (i : Int) + W64 1 = W64 ((i + 1 : Nat) : Int) by word]
  iframe
  ipureintro; omega

/-- `drop` leaves nothing of a stream but that the client may still send on it. -/
theorem wp_h2Conn_drop (p st : Loc) (v : h2Stream) (kept : H2.Kept) (keeps : KeepsStream v kept)
    (streams : GoSlice) (receiving : Option H2.Unfinished) (octets : Bytes)
    (heard : List (Nat × Except Refusal Wandler.Request)) (all : List H2.Kept) :
    {{ ownSerial config C W c p streams receiving octets heard all ∗ st ↦ v }}
      (App (Val (p @!! go.GoType.PointerType h2Conn.ty @!! go!"drop")) (Val #st))
    {{ RET #(); ownSerial config C W c p streams receiving octets heard all ∗
        ownKept config C W c heard st { kept with progress := .discarding } }} := by
  wp_start as ⟨Hserial, Hst⟩
  unfold closed discarding
  iunfold ownSerial at Hserial
  icases Hserial with ⟨%seen, %serial, Hc, Hp, %agrees, %isReceiving, %isAll⟩
  iunfold ownConn at Hp
  icases Hp with ⟨%pv, Hp, %same, Hdecoder, Hdates⟩
  ihave #Hlog := ownNotes_log $$ Hdates
  ihave #Hmoved := ownNotes_moved $$ Hdates
  icases Hmoved with ⟨%lock, #Hmoved⟩
  unfold handling
  wp_auto
  wp_apply wp_h2Log_end $$ Hlog
  wp_join iprop("st" ∷ st_ptr ↦ st ∗ "p" ∷ p_ptr ↦ p ∗ "Hst" ∷ st ↦ v ∗ "Hp" ∷ p ↦ pv)
    with [st p Hst Hp] as Hnext
  · wp_apply sync.Cond.wp_Broadcast $$ Hmoved
    iframe
    ipureintro; rfl
  iNamed Hnext
  wp_auto
  ihave Hserial : (ownSerial config C W c p streams receiving octets heard all : IProp GF)
    $$ [Hc Hp Hdecoder Hdates]
  · iapply ownSerial_intro config C W c same agrees isReceiving isAll
    iframe
  cases isEnded : v.ended' with
  | true =>
    wp_auto
    iapply HΦ
    iframe Hserial
    unfold ownKept ownProgress
    iexists _
    iframe Hst
    ipureintro
    exact ⟨⟨keeps.id, keeps.stream, keeps.credit, keeps.sent, keeps.consumed,
      fun is => absurd (show W64 3 = W64 4 from is) (by decide), keeps.creditSmall, keeps.sentSmall, nofun⟩, rfl⟩
  | false =>
    wp_auto
    iapply HΦ
    iframe Hserial
    unfold ownKept ownProgress
    iexists _
    iframe Hst
    ipureintro
    exact ⟨⟨keeps.id, keeps.stream, keeps.credit, keeps.sent, keeps.consumed,
      fun is => absurd (show W64 2 = W64 4 from is) (by decide), keeps.creditSmall, keeps.sentSmall, nofun⟩, rfl⟩

end github_com.iasakura.wandler

end proof

end Perennial
