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
* `wp_http2Write`: the server sends octets that it may send by what it has read (`MaySendAll`). For
  each response that they complete, it gives what the handler has returned.

`http2_send` is the ghost step of a part of a write, as a write may end after any octet.
-/
module

public import Wandler.Framework.StepsAll
public import Wandler.Http.VersionsStepsH2

@[expose] public section

noncomputable section

namespace Wandler

open Perennial Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

section steps
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable (limits : Limits) (hpack : H2.Compression) (C : Contract GF)

/-! ## Responses -/

/-- What the server gives the application for an event that it adds to the history `H`: for a
response, what the handler has returned for the request, or nothing if the message was refused. -/
def Contract.answer (H : List Event) : Event → IProp GF
  | .resp i v =>
    iprop(∃ m, ⌜inEvent i.conn i.seq m ∈ H⌝ ∗ C.toOrdered.owed i v m)
  | _ => iprop(True)

/-- The responses that the server sends go into the application's invariant one by one. -/
theorem inv_answers (known H new : List Event) (sub : ∀ e ∈ known, e ∈ H)
    (responses : ∀ e ∈ new, ∃ i v, e = .resp i v) (wf : Wf (H ++ new)) :
    ⊢ C.inv H -∗ ([∗list] _k ↦ e ∈ new, C.answer known e) ={⊤ ∖ ↑httpN}=∗ C.inv (H ++ new) := by
  induction new generalizing H with
  | nil =>
    iintro HC -
    imodintro
    rw [List.append_nil]
    iexact HC
  | cons e new ih =>
    rw [List.append_cons] at wf ⊢
    have wf1 : Wf (H ++ [e]) := ((wf_append _ _).1 wf).1
    have ih := ih (H ++ [e]) (fun x mem => List.mem_append_left _ (sub x mem))
      (fun x mem => responses x (List.mem_cons_of_mem _ mem)) wf
    obtain ⟨i, v, rfl⟩ := responses e (List.mem_cons_self ..)
    iintro HC Hall
    icases BigSepL.bigSepL_cons.1 $$ Hall with ⟨He, Hnew⟩
    icases (show C.answer known (.resp i v) ⊢
      iprop(∃ m, ⌜inEvent i.conn i.seq m ∈ known⌝ ∗ C.toOrdered.owed i v m) from .rfl) $$ He
      with ⟨%m, %mem, Howed⟩
    imod inv_response_any C m wf1 (sub _ mem) $$ HC Howed with HC
    iapply ih $$ HC Hnew

/-! ## A part of a write -/

variable (γ : GName)

/-- Sending the octets `d` on a connection of HTTP/2, if the server may send them (`clean`). They
may be a part of a frame. For each response that they complete, the server gives what the handler
has returned. -/
theorem http2_send (c : Conn) (own known : List NetEvent) (d : Bytes)
    (version : versionOf (received c own) = .http2)
    (clean : ((H2.readingsAfter limits hpack own c).send hpack c d).1.junk = false)
    (sub : ∀ e ∈ H2.h2Of limits hpack known, e ∈ H2.h2Of limits hpack own) :
    ⊢ httpInvAllAt limits hpack γ C -∗ ownOctets γ c own -∗
      ([∗list] _k ↦ e ∈ ((H2.readingsAfter limits hpack own c).send hpack c d).2,
        C.answer (H2.h2Of limits hpack known) e) -∗ £ 1 ={⊤,∅}=∗
      ∃ h, tcpHist h ∗ (tcpHist (h ++ [.send c d]) ={∅,⊤}=∗
        ownOctets γ c (own ++ [.send c d])) := by
  unfold httpInvAllAt httpStateAll ownOctets
  iintro #Hinv Hc Hanswers Hlc
  imod inv_acc (E := ⊤) (N := httpN) (fun _ _ => CoPset.mem_full) $$ Hinv
    with ⟨⟨%h, %M, >Hh, >HM, >%Ht, >%Hwf, HC⟩, Hclose⟩
  icases Perennial.ghost_map_lookup $$ HM Hc with %HM
  have hown : octetsOn c h = own := Ht.owned HM
  have Ht' : TracksAll (M.insert c (own ++ [.send c d])) (h ++ [.send c d]) := by
    have tracks := Ht.octets (e := .send c d) (by simp [NetEvent.carries, NetEvent.conn])
    rwa [show (NetEvent.send c d).conn = c from rfl, hown] at tracks
  obtain ⟨heq, Hwf'⟩ := wf_historyOf_send_http2 hown version Hwf clean
  have responses : ∀ e ∈ ((H2.readingsAfter limits hpack own c).send hpack c d).2,
      ∃ i v, e = .resp i v := fun e mem => by
    rcases H2.send_events _ _ e mem with ⟨stream, v, same⟩ | junk
    · exact ⟨_, v, same⟩
    · exact absurd (junk ▸ mem) (H2.not_junk_of_clean clean _)
  have mem : ∀ e ∈ H2.h2Of limits hpack known, e ∈ historyOf limits hpack h := fun e isKnown =>
    mem_historyOf_of_http2 (c := c) Hwf (by rw [hown]; exact version)
      (by rw [hown]; exact sub e isKnown)
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  iexists h
  iframe Hh
  iintro Hh
  imod Hmask
  imod Perennial.ghost_map_update (own ++ [.send c d] : List NetEvent) $$ HM Hc with ⟨HM, Hc⟩
  imod lc_fupd_elim_later $$ Hlc HC with HC
  rw [heq] at Hwf'
  imod inv_answers C _ _ _ mem responses Hwf' $$ HC Hanswers with HC
  imod Hclose $$ [Hh HM HC] with -
  · inext
    iexists h ++ [.send c d], M.insert c (own ++ [.send c d])
    iframe Hh HM
    rw [heq]
    iframe HC
    ipureintro; exact ⟨Ht', Hwf'⟩
  imodintro
  iexact Hc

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
variable (limits : Limits) (hpack : H2.Compression) (C : Contract GF) (γ : GName)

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

/-- What the server gives for a part that it shows to the client. For the end of a response, it is
what the handler has returned for the request on the stream, or nothing if the message was
refused. -/
def Contract.completes (c : Conn) (heard : List (Nat × Except Refusal Request)) :
    Nat × H2.Part → IProp GF
  | (stream, .ended v) =>
    iprop(∃ m, ⌜(stream, m) ∈ heard⌝ ∗ C.toOrdered.owed ⟨c, stream⟩ v m)
  | _ => iprop(True)

omit [HasExt tcpExt] [go.IntoValInj GoString] [go.IntoValInj w64] in
/-- The parts that the server shows, as events. -/
theorem completes_answers (c : Conn) (heard : List (Nat × Except Refusal Request))
    (known : List Event) (sub : ∀ request ∈ heard, H2.arrivedEvent c request ∈ known)
    (parts : List (Nat × H2.Part)) :
    ([∗list] _k ↦ part ∈ parts, C.completes c heard part) ⊢
      [∗list] _k ↦ e ∈ H2.sentEvent c false parts, C.answer known e := by
  have same : H2.sentEvent c false parts = H2.responsesOf c parts := by simp [H2.sentEvent]
  rw [same]
  clear same
  induction parts with
  | nil => exact .rfl
  | cons part parts ih =>
    obtain ⟨stream, part⟩ := part
    iintro Hall
    icases BigSepL.bigSepL_cons.1 $$ Hall with ⟨Hpart, Hall⟩
    ihave Hall := ih $$ Hall
    cases part with
    | ended v =>
      rw [show H2.responsesOf c ((stream, .ended v) :: parts) =
        .resp ⟨c, stream⟩ v :: H2.responsesOf c parts by simp [H2.responsesOf]]
      iapply BigSepL.bigSepL_cons.2
      iframe Hall
      icases (show C.completes c heard (stream, .ended v) ⊢
        iprop(∃ m, ⌜(stream, m) ∈ heard⌝ ∗ C.toOrdered.owed ⟨c, stream⟩ v m) from .rfl) $$ Hpart
        with ⟨%m, %mem, Howed⟩
      iapply (show iprop(∃ m, ⌜inEvent c stream m ∈ known⌝ ∗ C.toOrdered.owed ⟨c, stream⟩ v m) ⊢
        C.answer known (.resp ⟨c, stream⟩ v) from .rfl)
      iexists m
      iframe Howed
      ipureintro
      have := sub _ mem
      cases m <;> exact this
    | head status fields =>
      rw [show H2.responsesOf c ((stream, .head status fields) :: parts) =
        H2.responsesOf c parts by simp [H2.responsesOf]]
      iexact Hall
    | data content =>
      rw [show H2.responsesOf c ((stream, .data content) :: parts) =
        H2.responsesOf c parts by simp [H2.responsesOf]]
      iexact Hall

/-- Writing on a connection of HTTP/2: octets that the server may send by what it has read. If the
write fails, the connection is lost, and the server sends nothing more on it. -/
theorem wp_http2Write (unique : hpack.Unique) (c : w64) (seen : H2.Reading hpack.Table)
    (octets : Bytes) (heard : List (Nat × Except Refusal Request)) (out : Bytes)
    (server : H2.ServerSide hpack.Table) (parts : List (Nat × H2.Part))
    (maySend : H2.MaySendAll hpack seen.state out server parts) (Φ : val → IProp GF) :
    ⊢ httpInvAllAt limits hpack γ C -∗
      ownHttp2 limits hpack C γ (tcpConn GF c) seen octets heard -∗
      ([∗list] _k ↦ part ∈ parts, C.completes (tcpConn GF c) heard part) -∗
      ((ownHttp2 limits hpack C γ (tcpConn GF c) (seen.withServer server) octets heard -∗
          Φ #true) ∧ Φ #false) -∗
      WP (ExternalOp tcpExt.name "Write" (Val (PairV #c #(out : GoString)))) {{ Φ }} := by
  unfold ownHttp2
  iintro #Hinv ⟨%own, Hc, %known, Hgiven⟩ Hparts HΦ
  obtain ⟨version, behind, mem⟩ := known
  obtain ⟨sent, behind', waiting⟩ := behind.send unique (connection := tcpConn GF c) maySend
  have nowWhole := behind.now_whole
  have nowClean := behind.now_clean
  generalize isNow : H2.readingsAfter limits hpack own (tcpConn GF c) = now
    at behind sent behind' nowWhole nowClean
  have total : (now.send hpack (tcpConn GF c) out).1.junk = false := by rw [sent]; exact nowClean
  ihave Hanswers := completes_answers C (tcpConn GF c) heard (H2.h2Of limits hpack own)
    (fun request isHeard => mem request (List.mem_append_left _ isHeard)) parts $$ Hparts
  iapply wp_tcpWrite c out (fun rest => iprop(∃ (a : Bytes) (own' : List NetEvent),
      ⌜out = a ++ rest ∧ versionOf (received (tcpConn GF c) own') = .http2 ∧
        H2.readingsAfter limits hpack own' (tcpConn GF c) =
          (now.send hpack (tcpConn GF c) a).1 ∧
        ∀ e ∈ H2.h2Of limits hpack own, e ∈ H2.h2Of limits hpack own'⌝ ∗
      ownOctets γ (tcpConn GF c) own' ∗
      [∗list] _k ↦ e ∈ ((now.send hpack (tcpConn GF c) a).1.send hpack (tcpConn GF c) rest).2,
        C.answer (H2.h2Of limits hpack own) e)) Φ $$ [] [Hc Hanswers] [HΦ Hgiven]
  · iintro !> %d₁ %d₂ - ⟨%a, %own', %now', Hc, Hanswers⟩ Hlc
    obtain ⟨isOut, version', reading', sub⟩ := now'
    have cleanBoth : (now.send hpack (tcpConn GF c) (a ++ d₁)).1.junk = false :=
      H2.Reading.send_first _ d₂ (by rw [List.append_assoc, ← isOut]; exact total)
    have cleanFirst := H2.Reading.send_first _ _ cleanBoth
    have two := H2.Reading.send_two a d₁ cleanFirst
    have one : ((H2.readingsAfter limits hpack own' (tcpConn GF c)).send hpack (tcpConn GF c)
        d₁).1.junk = false := by
      rw [reading', ← congrArg Prod.fst two]; exact cleanBoth
    have split := H2.Reading.send_two (connection := tcpConn GF c)
      (reading := (now.send hpack (tcpConn GF c) a).1) d₁ d₂
      (by rw [← congrArg Prod.fst two]; exact cleanBoth)
    rw [split, ← congrArg Prod.fst two]
    icases BigSepL.bigSepL_append.1 $$ Hanswers with ⟨Hone, Hanswers⟩
    rw [← reading']
    imod http2_send limits hpack C γ (tcpConn GF c) own' own d₁ version' one sub
      $$ Hinv Hc Hone Hlc with ⟨%h, Hh, Hdone⟩
    imodintro
    iexists h
    iframe Hh
    iintro - Hh
    imod Hdone $$ Hh with Hc
    imodintro
    iexists a ++ d₁, own' ++ [.send (tcpConn GF c) d₁]
    iframe Hc Hanswers
    ipureintro
    refine ⟨by rw [isOut, List.append_assoc], by rw [received_send]; exact version', ?_,
      fun e isMem => ?_⟩
    · rw [H2.readingsAfter_send, reading', congrArg Prod.fst two]
    · rw [H2.h2Of_snoc]; exact List.mem_append_left _ (sub e isMem)
  · have nothing : now.send hpack (tcpConn GF c) [] = (now, []) :=
      H2.Reading.send_nothing nowWhole nowClean
    iexists [], own
    rw [nothing, sent]
    iframe Hc Hanswers
    ipureintro
    exact ⟨rfl, version, isNow, fun _ isMem => isMem⟩
  · isplit
    · iintro ⟨%a, %own', %now', Hc, -⟩
      obtain ⟨isOut, version', reading', sub⟩ := now'
      icases HΦ with ⟨HΦ, -⟩
      iapply HΦ
      iexists own'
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
    · iintro %rest -
      icases HΦ with ⟨-, HΦ⟩
      iexact HΦ

end ops

end Wandler
