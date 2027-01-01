/-
The framework's ghost steps for a connection of HTTP/2: what `httpInvAll` gives and takes when the
server reads and writes octets on it.

The goroutine that serves the connection owns it as `ownHttp2`. This says three things: how far the
server has read (`seen`), which octets have arrived after that (`octets`), and which requests the
server has heard of (`heard`). The server may be behind its client: `tcp.Read` has returned frames
that the Go program has not looked at yet. The requests in them have arrived, by the history. So
`ownHttp2` has what their handlers are given.

* `http2_start`: the preface of the client is complete.
* `wp_http2Read`: octets arrive. They come after those that the server has not read yet.
* `http2_step`: the server reads the next frame. If the frame completes a request, the server gets
  what the handler is given. No network event happens.
* `wp_http2Write`: the server sends octets that it may send by what it has read (`MaySendAll`). They
  show parts of one response to the client, or none (`H2.Answers`). The server has what it needs to
  send the response, and keeps it until the response is complete.

`http2_send` is the ghost step of a part of a write, as a write may end after any octet.
-/
module

public import Wandler.Framework.StepsAll
public import Wandler.Http.H2.Answer

@[expose] public section

noncomputable section

namespace Wandler

open Perennial Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

section steps
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable (limits : Limits) (hpack : H2.Compression) (C : PartsContract GF)

variable (γ : GName)

/-! ## Answers -/

/-- What the server needs to send the answer `answer`, if there is one. -/
def PartsContract.owes (c : Conn) : (answer : Option H2.Answer) → IProp GF
  | none => iprop(True)
  | some answer =>
    C.toStream.owed ⟨c, answer.stream⟩ answer.response answer.ended answer.message

/-- What the server has after it has sent the parts `parts` of the answer `answer`: what it needed,
unless the response is complete. -/
def PartsContract.owesAfter (c : Conn) (parts : List (Nat × H2.Part)) :
    (answer : Option H2.Answer) → IProp GF
  | none => iprop(True)
  | some answer =>
    iprop(⌜(answer.stream, .ended answer.response) ∈ parts⌝ ∨ C.owes c (some answer))

/-! ## A part of a write -/

/-- What the server has in the middle of a write that shows the parts `parts` of `answer`. Its octets
have added the events of `own`, and the octets that are left will add `left`. Either the response is
complete, or there is no answer, and then nothing is left. Or `left` may leave next, and the server
has what it needs. -/
def leaves (c : Conn) (parts : List (Nat × H2.Part)) (answer : Option H2.Answer)
    (own : List NetEvent) (left : List StreamEvent) : IProp GF :=
  iprop(⌜left = [] ∧ ∀ one, answer = some one → (one.stream, .ended one.response) ∈ parts⌝ ∨
    ∃ one, ⌜answer = some one ∧
        MayLeave (streamAllOf limits hpack own) ⟨c, one.stream⟩ one.response left ∧
        inEvent c one.stream one.message ∈ historyOf limits hpack own ∧
        Allowed (historyOf limits hpack own) (.resp ⟨c, one.stream⟩ one.response) ∧
        (.whole (.resp ⟨c, one.stream⟩ one.response) ∈ left →
          one.ended = true ∧ (one.stream, .ended one.response) ∈ parts)⌝ ∗
      C.owes c answer)

/-- Sending the octets `d` of such a write, which add `new`. They may be a part of a frame. -/
theorem http2_send (c : Conn) (parts : List (Nat × H2.Part)) (answer : Option H2.Answer)
    (own : List NetEvent) (d : Bytes) (new left : List StreamEvent)
    (single : ∀ e ∈ own, e.carries c = true)
    (adds : versionStreamAt limits hpack own (.send c d) = new) :
    ⊢ httpInvAllAt limits hpack γ C -∗ ownOctets γ c own -∗
      leaves limits hpack C c parts answer own (new ++ left) -∗ £ 1 ={⊤,∅}=∗
      ∃ h, tcpHist h ∗ (tcpHist (h ++ [.send c d]) ={∅,⊤}=∗
        ownOctets γ c (own ++ [.send c d]) ∗
          leaves limits hpack C c parts answer (own ++ [.send c d]) left) := by
  iintro #Hinv Hc Hleaves Hlc
  unfold leaves
  icases Hleaves with (%nothing | ⟨%one, %known, Howed⟩)
  · obtain ⟨none, complete⟩ := nothing
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 none
    imod all_send_silent limits hpack C γ c own d adds $$ Hinv Hc Hlc with ⟨%h, Hh, Hdone⟩
    imodintro
    iexists h
    iframe Hh
    iintro Hh
    imod Hdone $$ Hh with Hc
    imodintro
    iframe Hc
    ileft; ipureintro; exact ⟨rfl, complete⟩
  · obtain ⟨rfl, leave, arrived, allowed, last⟩ := known
    obtain ⟨first, rest, complete⟩ := mayLeave_append.1 leave
    have added := streamAllOf_send (limits := limits) (hpack := hpack) (octetsOn_self single) d
    rw [adds] at added
    unfold PartsContract.owes
    dsimp only
    imod all_send_parts limits hpack C γ c own d one.stream one.message one.response one.ended new
      adds first arrived allowed (fun mem => (last (List.mem_append_left _ mem)).1)
      $$ Hinv Hc Howed Hlc with ⟨%h, Hh, Hdone⟩
    imodintro
    iexists h
    iframe Hh
    iintro Hh
    imod Hdone $$ Hh with ⟨Hc, Howed⟩
    imodintro
    iframe Hc
    by_cases mem : .whole (.resp ⟨c, one.stream⟩ one.response) ∈ new
    · ileft
      ipureintro
      refine ⟨complete mem, fun _ same => ?_⟩
      cases same
      exact (last (List.mem_append_left _ mem)).2
    · icases Howed with (%mem' | Howed)
      · exact absurd mem' mem
      iright
      iexists one
      iframe Howed
      ipureintro
      have same : historyOf limits hpack (own ++ [.send c d]) = historyOf limits hpack own := by
        rw [← wholeOf_streamAllOf, added, wholeOf_append, first.wholeOf, ite_eq_right mem,
          List.append_nil, wholeOf_streamAllOf]
      rw [same, added]
      exact ⟨rfl, rest, arrived, allowed, fun mem => last (List.mem_append_right _ mem)⟩

/-! ## The state of a connection -/

/-- The goroutine that serves the connection `c` of HTTP/2 owns it. The server has read what the
client has sent up to `seen`, and `octets` have arrived after that. For the requests in them, this
has what their handlers are given. The requests `heard` have arrived, and the server has heard of
them. -/
def ownHttp2 (c : Conn) (seen : H2.Reading hpack.Table) (octets : Bytes)
    (heard : List (Nat × Except Refusal Request)) : IProp GF :=
  iprop(∃ own, ownOctets γ c own ∗
    ⌜versionOf (received c own) = .http2 ∧
      H2.Behind limits hpack (H2.readingsAfter limits hpack own c) seen octets ∧
      ∀ request ∈ heard ++ seen.waiting limits hpack octets,
        H2.arrivedEvent c request ∈ H2.h2Of limits hpack own⌝ ∗
    [∗list] _k ↦ request ∈ seen.waiting limits hpack octets,
      C.arrival (H2.arrivedEvent c request))

omit [HasExt tcpExt] in
/-- The octets `data` complete the preface of the client, on a connection on which the server has
sent nothing. -/
theorem http2_start (c : Conn) (own : List NetEvent) (data : Bytes)
    (single : ∀ e ∈ own, e.carries c = true) (silent : ∀ sent, .send c sent ∉ own)
    (before : versionOf (received c own) = .undecided)
    (after : versionOf (received c own ++ data) = .http2) :
    ownOctets γ c (own ++ [.recv c data]) ∗
      ([∗list] _k ↦ e ∈ versionEventsAt limits hpack own (.recv c data), C.arrival e) ⊢
      ownHttp2 limits hpack C γ c (H2.Reading.start hpack)
        ((received c own ++ data).drop H2.clientPreface.length) [] := by
  obtain ⟨behind, all, events⟩ := behind_start (limits := limits) (hpack := hpack) single silent
    before after
  unfold ownHttp2
  rw [events, BigSepL.bigSepL_map]
  iintro ⟨Hc, Hgiven⟩
  iexists _
  iframe Hc Hgiven
  ipureintro
  refine ⟨?_, behind, fun request mem => ?_⟩
  · rw [received_append]; simpa [received] using after
  · rw [all]; exact List.mem_map_of_mem (by simpa using mem)

omit [HasExt tcpExt] in
/-- The server reads the next frame (`H2.nextStep`), and then it has read up to `next` and not the
octets `rest`. If the frame completes a request, the server has heard of it, and it gets what the
handler is given. -/
theorem http2_step (c : Conn) (seen next : H2.Reading hpack.Table) (octets rest : Bytes)
    (heard : List (Nat × Except Refusal Request))
    (arrived : Option (Nat × Except Refusal Request)) (maxBlock : Nat)
    (step : seen.afterStep limits hpack octets (H2.nextStep maxBlock seen.receiving octets) =
      some (next, rest, arrived)) :
    ownHttp2 limits hpack C γ c seen octets heard ⊢
      ownHttp2 limits hpack C γ c next rest (arrived.toList ++ heard) ∗
        [∗list] _k ↦ request ∈ arrived.toList, C.arrival (H2.arrivedEvent c request) := by
  unfold ownHttp2
  iintro ⟨%own, Hc, %known, Hgiven⟩
  obtain ⟨version, behind, mem⟩ := known
  obtain ⟨behind, waiting⟩ := behind.step maxBlock step
  rw [waiting] at mem ⊢
  icases BigSepL.bigSepL_append.1 $$ Hgiven with ⟨Harrived, Hgiven⟩
  iframe Harrived
  iexists own
  iframe Hc Hgiven
  ipureintro
  refine ⟨version, behind, fun request isMem => mem request ?_⟩
  simp only [List.mem_append] at isMem ⊢
  rcases isMem with (now | before) | later
  · exact .inr (.inl now)
  · exact .inl before
  · exact .inr (.inr later)

omit [HasExt tcpExt] in
/-- The server may forget of what it has heard. -/
theorem ownHttp2_forget (c : Conn) (seen : H2.Reading hpack.Table) (octets : Bytes)
    (heard less : List (Nat × Except Refusal Request)) (sub : ∀ request ∈ less, request ∈ heard) :
    ownHttp2 limits hpack C γ c seen octets heard ⊢
      ownHttp2 limits hpack C γ c seen octets less := by
  unfold ownHttp2
  iintro ⟨%own, Hc, %known, Hgiven⟩
  iexists own
  iframe Hc Hgiven
  ipureintro
  refine ⟨known.1, known.2.1, fun request mem => known.2.2 request ?_⟩
  simp only [List.mem_append] at mem ⊢
  exact mem.imp (sub request) id

end steps

/-! ## At the operations of the network -/

section ops
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
variable [go_gctx : GoGlobalContext] [go.IntoValInj GoString] [go.IntoValInj w64]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable (limits : Limits) (hpack : H2.Compression) (C : PartsContract GF) (γ : GName)

/-- Reading from a connection of HTTP/2. -/
theorem wp_http2Read (c max : w64) (seen : H2.Reading hpack.Table) (octets : Bytes)
    (heard : List (Nat × Except Refusal Request)) (Φ : val → IProp GF) :
    ⊢ httpInvAllAt limits hpack γ C -∗
      ownHttp2 limits hpack C γ (tcpConn GF c) seen octets heard -∗
      ((ownHttp2 limits hpack C γ (tcpConn GF c) seen octets heard -∗
          Φ (PairV #(go!"") #false)) ∧
       (∀ d : GoString, ownHttp2 limits hpack C γ (tcpConn GF c) seen (octets ++ d) heard -∗
         Φ (PairV #d #true))) -∗
      WP (ExternalOp tcpExt.name "Read" (Val (PairV #c #max))) {{ Φ }} := by
  unfold ownHttp2
  iintro #Hinv ⟨%own, Hc, %known, Hgiven⟩ HΦ
  obtain ⟨version, behind, mem⟩ := known
  iapply wp_allRead limits hpack C γ c max own Φ $$ Hinv Hc
  isplit
  · iintro Hc
    icases HΦ with ⟨HΦ, -⟩
    iapply HΦ
    iexists own
    iframe Hc Hgiven
    ipureintro; exact ⟨version, behind, mem⟩
  · iintro %d Hc Hnew
    icases HΦ with ⟨-, HΦ⟩
    iapply HΦ
    obtain ⟨behind', waiting⟩ := behind.receive d
    rw [versionEventsAt_http2 (e := .recv (tcpConn GF c) d) version, H2.h2From_recv,
      BigSepL.bigSepL_map]
    iexists _
    iframe Hc
    rw [waiting]
    isplitr
    · ipureintro
      refine ⟨?_, by rw [H2.readingsAfter_recv]; exact behind', fun request isMem => ?_⟩
      · rw [received_append]; exact versionOf_http2 _ version
      · rw [H2.h2Of_recv]
        rw [← List.append_assoc] at isMem
        rcases List.mem_append.1 isMem with before | now
        · exact List.mem_append_left _ (mem request before)
        · exact List.mem_append_right _ (List.mem_map_of_mem now)
    · iapply BigSepL.bigSepL_append.2
      iframe Hgiven Hnew

/-- Writing on a connection of HTTP/2: octets that the server may send by what it has read. They show
`parts` to the client, which are the next parts of `answer` (`H2.Answers`). If the write fails, the
connection is lost, and the server sends nothing more on it. -/
theorem wp_http2Write (unique : hpack.Unique) (c : w64) (seen : H2.Reading hpack.Table)
    (octets : Bytes) (heard : List (Nat × Except Refusal Request)) (out : Bytes)
    (server : H2.ServerSide hpack.Table) (parts : List (Nat × H2.Part))
    (maySend : H2.MaySendAll hpack seen.state out server parts) (answer : Option H2.Answer)
    (answers : H2.Answers (tcpConn GF c) heard seen.state.server.responses parts answer)
    (Φ : val → IProp GF) :
    ⊢ httpInvAllAt limits hpack γ C -∗
      ownHttp2 limits hpack C γ (tcpConn GF c) seen octets heard -∗
      C.owes (tcpConn GF c) answer -∗
      ((ownHttp2 limits hpack C γ (tcpConn GF c) (seen.withServer server) octets heard -∗
          C.owesAfter (tcpConn GF c) parts answer -∗ Φ #true) ∧ Φ #false) -∗
      WP (ExternalOp tcpExt.name "Write" (Val (PairV #c #(out : GoString)))) {{ Φ }} := by
  unfold ownHttp2
  iintro #Hinv ⟨%own, Hc, %known, Hgiven⟩ Howed HΦ
  obtain ⟨version, behind, mem⟩ := known
  imod ownOctets_known limits hpack C γ (tcpConn GF c) own $$ Hinv Hc with ⟨Hc, %known⟩
  obtain ⟨single, wf⟩ := known
  have begins := H2.leaves_start single wf version behind mem unique maySend answers
  obtain ⟨sent, behind', waiting⟩ := behind.send unique (connection := tcpConn GF c) maySend
  have nowWhole := behind.now_whole
  have nowClean := behind.now_clean
  generalize isNow : H2.readingsAfter limits hpack own (tcpConn GF c) = now
    at behind sent behind' nowWhole nowClean begins
  have total : (now.send hpack (tcpConn GF c) out).1.junk = false := by rw [sent]; exact nowClean
  iapply wp_tcpWrite c out (fun rest => iprop(∃ (a : Bytes) (own' : List NetEvent),
      ⌜out = a ++ rest ∧ versionOf (received (tcpConn GF c) own') = .http2 ∧
        (∀ e ∈ own', e.carries (tcpConn GF c) = true) ∧
        H2.readingsAfter limits hpack own' (tcpConn GF c) =
          (now.send hpack (tcpConn GF c) a).1 ∧
        ∀ e ∈ H2.h2Of limits hpack own, e ∈ H2.h2Of limits hpack own'⌝ ∗
      ownOctets γ (tcpConn GF c) own' ∗
      leaves limits hpack C (tcpConn GF c) parts answer own'
        ((now.send hpack (tcpConn GF c) a).1.sendParts hpack (tcpConn GF c) rest))) Φ
    $$ [] [Hc Howed] [HΦ Hgiven]
  · iintro !> %d₁ %d₂ - ⟨%a, %own', %now', Hc, Hleaves⟩ Hlc
    obtain ⟨isOut, version', single', reading', sub⟩ := now'
    have cleanBoth : (now.send hpack (tcpConn GF c) (a ++ d₁)).1.junk = false :=
      H2.Reading.send_first _ d₂ (by rw [List.append_assoc, ← isOut]; exact total)
    have cleanFirst := H2.Reading.send_first _ _ cleanBoth
    have two := H2.Reading.send_two a d₁ cleanFirst
    have split := H2.Reading.sendParts_two (connection := tcpConn GF c)
      (reading := (now.send hpack (tcpConn GF c) a).1) d₁ d₂
      (by rw [← congrArg Prod.fst two]; exact cleanBoth)
    rw [split, ← congrArg Prod.fst two]
    imod http2_send limits hpack C γ (tcpConn GF c) parts answer own' d₁ _ _ single'
      (by rw [versionStreamAt_http2 d₁ version', reading']) $$ Hinv Hc Hleaves Hlc
      with ⟨%h, Hh, Hdone⟩
    imodintro
    iexists h
    iframe Hh
    iintro - Hh
    imod Hdone $$ Hh with ⟨Hc, Hleaves⟩
    imodintro
    iexists a ++ d₁, own' ++ [.send (tcpConn GF c) d₁]
    iframe Hc Hleaves
    ipureintro
    refine ⟨by rw [isOut, List.append_assoc], by rw [received_send]; exact version', ?_, ?_,
      fun e isMem => ?_⟩
    · intro e isMem
      rcases List.mem_append.1 isMem with before | now
      · exact single' e before
      · rw [List.mem_singleton.1 now]; simp [NetEvent.carries]
    · rw [H2.readingsAfter_send, reading', congrArg Prod.fst two]
    · rw [H2.h2Of_snoc]; exact List.mem_append_left _ (sub e isMem)
  · have nothing : now.send hpack (tcpConn GF c) [] = (now, []) :=
      H2.Reading.send_nothing nowWhole nowClean
    iexists [], own
    rw [nothing]
    iframe Hc
    isplitr
    · ipureintro
      exact ⟨rfl, version, single, isNow, fun _ isMem => isMem⟩
    unfold leaves
    cases answer with
    | none =>
      ileft
      ipureintro
      exact ⟨begins, fun _ same => by cases same⟩
    | some one =>
      iright
      iexists one
      iframe Howed
      ipureintro
      exact ⟨rfl, begins⟩
  · isplit
    · iintro ⟨%a, %own', %now', Hc, Hleaves⟩
      obtain ⟨isOut, version', single', reading', sub⟩ := now'
      icases HΦ with ⟨HΦ, -⟩
      iapply HΦ $$ [Hc Hgiven]
      · iexists own'
        iframe Hc
        rw [List.append_nil] at isOut
        rw [← isOut, sent] at reading'
        isplitr
        · ipureintro
          refine ⟨version', by rw [reading']; exact behind', fun request isMem => sub _ (mem _ ?_)⟩
          rcases List.mem_append.1 isMem with before | later
          · exact List.mem_append_left _ before
          · exact List.mem_append_right _ (waiting.subset later)
        · obtain ⟨others, all⟩ := waiting.exists_perm_append
          iapply BigSepL.bigSepL_submseteq all.symm $$ Hgiven
      unfold leaves
      icases Hleaves with (%nothing | ⟨%one, %known, Howed⟩)
      · unfold PartsContract.owesAfter
        cases answer with
        | none => itrivial
        | some one => ileft; ipureintro; exact nothing.2 one rfl
      · obtain ⟨rfl, -⟩ := known
        unfold PartsContract.owesAfter
        iright; iexact Howed
    · iintro %rest -
      icases HΦ with ⟨-, HΦ⟩
      iexact HΦ

end ops

end Wandler
