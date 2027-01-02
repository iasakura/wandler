/-
The functions of package tcp for a connection of HTTP/2: what they do with the resource of its owner
(`Http2Conn.own`), which is `ownHttp2` of `Wandler/Framework/StepsH2.lean` for `ServeAll`.

`http2_piece` and `http2_streamError` are the two steps that the server makes between them, when it
has read a frame, in the terms of what it keeps of the connection (`Wandler/Http/H2/Serial.lean`).
-/
module

public import Wandler.Framework.StepsH2
public import Wandler.Http.H2.SerialSend
public import Wandler.Proof.TcpAll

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
variable (limits : Limits) (hpack : H2.Compression) (C : PartsContract GF)

namespace github_com.iasakura.wandler

/-- A server whose invariant is `inv` serves connections of HTTP/2 for the contract `C`, with the limits
`limits`. `own c seen octets heard` says what the server has read of the connection `c`, which octets
have arrived after that, and of which requests it has heard. Only its owner can change that. Each field
is a theorem of `Wandler/Framework/StepsH2.lean`, with `inv` for `httpInvAllAt` and `own` for
`ownHttp2`. -/
structure Http2Conn (limits : Limits) (hpack : H2.Compression) (C : PartsContract GF) where
  inv : IProp GF
  own : Conn → H2.Reading hpack.Table → Bytes → List (Nat × Except Refusal Wandler.Request) → IProp GF
  persistent : Persistent inv
  /-- By what the server has read and heard, the next step may be about the request on this stream as in a
  server whose handlers are called when the request is complete. -/
  Clear : H2.Reading hpack.Table → List (Nat × Except Refusal Wandler.Request) → Nat → Prop
  /-- A write that shows nothing of a response does not change that. -/
  clearServer : ∀ {seen : H2.Reading hpack.Table} {out : Bytes} {server : H2.ServerSide hpack.Table}
    {heard : List (Nat × Except Refusal Wandler.Request)} {stream : Nat},
    H2.MaySendAll hpack seen.state out server [] → Clear seen heard stream →
      Clear (seen.withServer server) heard stream
  /-- What the lock of the connection protects beside the connection, also when the connection is dead. -/
  held : IProp GF
  /-- What is known of the field `body` of an `h2Job`, by the request that its handler answers. -/
  body : Wandler.Request → Loc → IProp GF
  bodyPersistent : ∀ request at', Persistent (body request at')
  /-- The handler of this request may send parts of its response. -/
  parts : ReqId → Wandler.Request → IProp GF
  partsPersistent : ∀ i request, Persistent (parts i request)
  /-- A request that has arrived is whole. Its handler does not wait for its body, and may send parts. -/
  whole : ∀ i request, C.pre i request ⊢ C.pre i request ∗ body request null ∗ parts i request
  /-- `wp_http2Read` -/
  read : ∀ (c max : w64) (seen : H2.Reading hpack.Table) (octets : Bytes)
      (heard : List (Nat × Except Refusal Wandler.Request)) (Φ : val → IProp GF),
    ⊢ inv -∗ own (tcpConn GF c) seen octets heard -∗
      ((own (tcpConn GF c) seen octets heard -∗ Φ (PairV #(go!"") #false)) ∧
       (∀ d : GoString, own (tcpConn GF c) seen (octets ++ d) heard -∗ Φ (PairV #d #true))) -∗
      WP (ExternalOp tcpExt.name "Read" (Val (PairV #c #max))) {{ Φ }}
  /-- `wp_http2Write` -/
  write : ∀ (c : w64) (seen : H2.Reading hpack.Table) (octets : Bytes)
      (heard : List (Nat × Except Refusal Wandler.Request)) (out : Bytes)
      (server : H2.ServerSide hpack.Table) (parts : List (Nat × H2.Part)),
    H2.MaySendAll hpack seen.state out server parts → ∀ answer : Option H2.Answer,
    H2.Answers (tcpConn GF c) heard seen.state.server.responses parts answer →
    H2.Late octets heard seen.state.server.responses answer → ∀ Φ : val → IProp GF,
    ⊢ inv -∗ own (tcpConn GF c) seen octets heard -∗ C.owes (tcpConn GF c) answer -∗ £ 2 -∗
      ((own (tcpConn GF c) (seen.withServer server) octets heard -∗
          C.owesAfter (tcpConn GF c) parts answer -∗ Φ #true) ∧ Φ #false) -∗
      WP (ExternalOp tcpExt.name "Write" (Val (PairV #c #(out : GoString)))) {{ Φ }}
  /-- `http2_step`. On a stream that the client has reset, or on which it has made an error, the server
  has nothing to answer any more. -/
  step : ∀ (c : Conn) (seen next : H2.Reading hpack.Table) (octets rest : Bytes)
      (heard : List (Nat × Except Refusal Wandler.Request))
      (arrived : Option (Nat × Except Refusal Wandler.Request)) (maxBlock : Nat),
    seen.afterStep limits hpack octets (H2.nextStep maxBlock seen.receiving octets) =
      some (next, rest, arrived) →
    (∀ stream, (H2.nextStep maxBlock seen.receiving octets).fills = some stream →
      Clear seen heard stream) →
    own c seen octets heard ⊢
      own c next rest (arrived.toList ++ (H2.nextStep maxBlock seen.receiving octets).still heard) ∗
      [∗list] _k ↦ request ∈ arrived.toList, C.arrival (H2.arrivedEvent c request)

attribute [instance] Http2Conn.persistent Http2Conn.bodyPersistent Http2Conn.partsPersistent

/-- For `Serve` and `ServeAll`. -/
def Http2Conn.ofAll (unique : hpack.Unique) (γ : GName) : Http2Conn limits hpack C where
  inv := httpInvAllAt limits hpack γ C
  own := ownHttp2 limits hpack C γ
  persistent := inferInstance
  Clear _ _ _ := True
  clearServer _ _ := trivial
  held := iprop(True)
  body _ at' := iprop(⌜at' = null⌝)
  bodyPersistent _ _ := inferInstance
  parts _ _ := iprop(True)
  partsPersistent _ _ := inferInstance
  whole _ _ := by
    iintro Hpre
    iframe Hpre
    ipureintro; exact ⟨rfl, trivial⟩
  read := wp_http2Read limits hpack C γ
  write c seen octets heard out server parts maySend answer answers _ Φ := by
    iintro #Hinv Hc Howed - HΦ
    iapply wp_http2Write limits hpack C γ unique c seen octets heard out server parts maySend answer
      answers Φ $$ Hinv Hc Howed HΦ
  step c seen next octets rest heard arrived maxBlock step _ := by
    iintro Hc
    icases http2_step limits hpack C γ c seen next octets rest heard arrived maxBlock step $$ Hc
      with ⟨Hc, Hgiven⟩
    iframe Hgiven
    iapply ownHttp2_forget limits hpack C γ c next rest (arrived.toList ++ heard) _ (fun m mem => by
      rcases List.mem_append.1 mem with now | old
      · exact List.mem_append_left _ now
      · exact List.mem_append_right _ (H2.Step.still_sub _ _ m old)) $$ Hc

theorem Http2Conn.ofAll_inv (unique : hpack.Unique) (γ : GName) :
    (Http2Conn.ofAll limits hpack C unique γ).inv = httpInvAllAt limits hpack γ C := rfl

theorem Http2Conn.ofAll_own (unique : hpack.Unique) (γ : GName) :
    (Http2Conn.ofAll limits hpack C unique γ).own = ownHttp2 limits hpack C γ := rfl

theorem Http2Conn.ofAll_held (unique : hpack.Unique) (γ : GName) :
    (Http2Conn.ofAll limits hpack C unique γ).held = iprop(True) := rfl

variable (W : Http2Conn limits hpack C)

/-- Octets arrive after those that the server has not read. -/
theorem wp_Read_http2 (c max : w64) (seen : H2.Reading hpack.Table) (octets : Bytes)
    (heard : List (Nat × Except Refusal Wandler.Request)) :
    {{ W.inv ∗
        W.own (tcpConn GF c) seen octets heard }}
      (App (App (Val (@! tcp.Read)) (Val #c)) (Val #max))
    {{ (d : GoString) (ok : Bool), RET (PairV #d #ok);
        W.own (tcpConn GF c) seen (if ok then octets ++ d else octets)
          heard }} := by
  wp_start as ⟨#Hinv, Hc⟩
  iapply W.read c max seen octets heard Φ $$ Hinv Hc
  isplit
  · iintro Hc
    iapply HΦ $$ %(go!"") %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    iexact Hc
  · iintro %d Hc
    iapply HΦ $$ %d %true
    simp only [↓reduceIte]
    iexact Hc

/-- The server sends octets that it may send by what it has read. They show the next parts of
`answer`. The server keeps what it needs for the answer until the response is complete. -/
theorem wp_Write_http2 (c : w64) (seen : H2.Reading hpack.Table)
    (octets : Bytes) (heard : List (Nat × Except Refusal Wandler.Request)) (out : Bytes)
    (server : H2.ServerSide hpack.Table) (parts : List (Nat × H2.Part))
    (maySend : H2.MaySendAll hpack seen.state out server parts) (answer : Option H2.Answer)
    (answers : H2.Answers (tcpConn GF c) heard seen.state.server.responses parts answer)
    (late : H2.Late octets heard seen.state.server.responses answer) :
    {{ W.inv ∗
        W.own (tcpConn GF c) seen octets heard ∗
        C.owes (tcpConn GF c) answer }}
      (App (App (Val (@! tcp.Write)) (Val #c)) (Val #(out : GoString)))
    {{ (ok : Bool), RET #ok;
        if ok then
          W.own (tcpConn GF c) (seen.withServer server) octets heard ∗
            C.owesAfter (tcpConn GF c) parts answer
        else True }} := by
  wp_start_folded as ⟨#Hinv, Hc, Howed⟩
  wp_func_call
  wp_call_core
  wp_pure_lc Hlc1
  wp_pure_lc Hlc2
  wp_pures
  ihave Hlc : (£ 2 : IProp GF) $$ [Hlc1 Hlc2]
  · iapply lc_succ.2; iframe
  iapply W.write c seen octets heard out server parts maySend answer
    answers late Φ $$ Hinv Hc Howed Hlc
  isplit
  · iintro Hc Howed
    iapply HΦ $$ %true
    simp only [↓reduceIte]
    iframe Hc Howed
  · iapply HΦ $$ %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    itrivial

/-- `wp_Write_http2` for octets in three strings. -/
theorem wp_WriteParts_http2 (c : w64) (seen : H2.Reading hpack.Table)
    (octets : Bytes) (heard : List (Nat × Except Refusal Wandler.Request))
    (head body tail : GoString)
    (server : H2.ServerSide hpack.Table) (parts : List (Nat × H2.Part))
    (maySend : H2.MaySendAll hpack seen.state (head ++ body ++ tail) server parts)
    (answer : Option H2.Answer)
    (answers : H2.Answers (tcpConn GF c) heard seen.state.server.responses parts answer)
    (late : H2.Late octets heard seen.state.server.responses answer) :
    {{ W.inv ∗
        W.own (tcpConn GF c) seen octets heard ∗
        C.owes (tcpConn GF c) answer }}
      (App (App (App (App (Val (@! tcp.WriteParts)) (Val #c)) (Val #head)) (Val #body)) (Val #tail))
    {{ (ok : Bool), RET #ok;
        if ok then
          W.own (tcpConn GF c) (seen.withServer server) octets heard ∗
            C.owesAfter (tcpConn GF c) parts answer
        else True }} := by
  wp_start_folded as ⟨#Hinv, Hc, Howed⟩
  wp_func_call
  wp_call_core
  wp_pure_lc Hlc1
  wp_pure_lc Hlc2
  wp_pures
  ihave Hlc : (£ 2 : IProp GF) $$ [Hlc1 Hlc2]
  · iapply lc_succ.2; iframe
  iapply W.write c seen octets heard (head ++ body ++ tail) server parts
    maySend answer answers late Φ $$ Hinv Hc Howed Hlc
  isplit
  · iintro Hc Howed
    iapply HΦ $$ %true
    simp only [↓reduceIte]
    iframe Hc Howed
  · iapply HΦ $$ %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    itrivial

/-! ## What the server has read -/

/-- What the server has read, if the client's side is `client` then, and no field block is open. -/
abbrev _root_.Wandler.H2.Reading.withClient {Table : Type} (seen : H2.Reading Table)
    (client : H2.ClientSide Table) : H2.Reading Table :=
  { seen with receiving := none, state := { seen.state with client } }

omit sem package_sem in
/-- The server has read the piece `piece`, which is no error of the connection. -/
theorem http2_piece (c : Conn) {seen : H2.Reading hpack.Table} {octets rest : Bytes}
    (heard : List (Nat × Except Refusal Wandler.Request)) {maxBlock : Nat} {piece : H2.Piece}
    (next : H2.nextStep maxBlock seen.receiving octets = .piece piece rest)
    {client : H2.ClientSide hpack.Table}
    {arrived : Option (Nat × Except Refusal Wandler.Request)}
    (receives : H2.receive limits hpack seen.state piece = .next client arrived)
    (clear : ∀ stream, (H2.Step.piece piece rest).fills = some stream → W.Clear seen heard stream) :
    W.own c seen octets heard ⊢
      W.own c (seen.withClient client) rest
          (arrived.toList ++ (H2.Step.piece piece rest).still heard) ∗
        [∗list] _k ↦ request ∈ arrived.toList, C.arrival (H2.arrivedEvent c request) := by
  have step := W.step c seen (seen.withClient client) octets rest heard arrived maxBlock (by
    rw [next]
    unfold H2.Reading.afterStep
    dsimp only
    rw [receives]) (by rw [next]; exact clear)
  rwa [next] at step

omit sem package_sem in
/-- The server has read a frame that is an error of the stream `stream`. It has nothing to answer on it
any more. -/
theorem http2_streamError (c : Conn) {seen : H2.Reading hpack.Table} {octets rest : Bytes}
    (heard : List (Nat × Except Refusal Wandler.Request)) {maxBlock stream : Nat}
    {code : H2.ErrorCode}
    (next : H2.nextStep maxBlock seen.receiving octets = .streamError stream code rest) :
    W.own c seen octets heard ⊢
      W.own c
        (seen.withClient (seen.state.client.failStream stream)) rest
        (heard.filter fun message => message.1 ≠ stream) := by
  have none := H2.nextStep_streamError next
  have same : seen.withClient (seen.state.client.failStream stream) = seen.streamError stream := by
    unfold H2.Reading.streamError H2.Reading.withClient
    rw [none, ite_eq_right (by decide), ← none]
  rw [same]
  have step := W.step c seen (seen.streamError stream) octets rest heard .none maxBlock
    (by rw [next]; rfl) (by rw [next]; intro _ is; cases is)
  rw [next, Option.toList_none, List.nil_append,
    show (H2.Step.streamError stream code rest).still heard =
      heard.filter fun message => message.1 ≠ stream from rfl] at step
  iintro Hc
  icases step $$ Hc with ⟨Hc, -⟩
  iexact Hc

end github_com.iasakura.wandler

end proof

end Perennial
