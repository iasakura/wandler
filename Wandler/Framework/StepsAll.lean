/-
The framework's ghost steps for a server whose connections speak HTTP/1.1 or HTTP/2: what
`httpInvAll` gives and takes at each operation of the network.

The first part is for a connection of any version. Whoever accepts a connection owns the list of
its octets, which is empty (`all_accept`). What a client sends brings requests, and the owner gets
what their handlers are given (`all_recv`). What the server sends adds the next parts of a response,
for which the owner has what is owed (`all_send_parts`), or nothing (`all_send_silent`). Closing a
connection changes nothing (`all_close`).

The second part is for a connection of HTTP/1.1. `ownHttp1` is `ownConn` of
`Wandler/Framework/Contract.lean` for this invariant, and `all1_recv`, `all1_send` and
`all1_continue` are `http_recv`, `http_send` and `http_continue` of `Wandler/Framework/Steps.lean`.
They follow from the theorems about one connection of HTTP/1.1, which `Wandler/Http/VersionsSteps.lean`
and `Wandler/Http/VersionsStreamFacts.lean` carry over to this history. There is no step for the turn
of a request: a `PartsContract` gives the handler the same at the arrival of the request.

The last section applies the steps to the operations of the network, as that file does.
-/
module

public import Wandler.Framework.All
public import Wandler.Framework.Steps

@[expose] public section

noncomputable section

namespace Wandler

open Perennial Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

/-! ## The table of connections -/

theorem fresh_snoc {h : List NetEvent} {e : NetEvent} {c : Conn} :
    Fresh (h ++ [e]) c ↔ Fresh h c ∧ e.conn ≠ c := by
  simp [Fresh, or_imp, forall_and]

theorem octetsOn_of_fresh {h : List NetEvent} {c : Conn} (fresh : Fresh h c) : octetsOn c h = [] :=
  List.filter_eq_nil_iff.2 fun e mem carries => fresh e mem (NetEvent.conn_of_carries carries)

theorem octetsOn_snoc_other {c : Conn} (h : List NetEvent) {e : NetEvent}
    (other : e.carries c = false) : octetsOn c (h ++ [e]) = octetsOn c h := by
  rw [octetsOn_snoc, other]
  rfl

/-- Octets are received or sent on a connection. -/
theorem TracksAll.octets {M : GMap Conn (List NetEvent)} {h : List NetEvent} {e : NetEvent}
    (tracks : TracksAll M h) (carries : e.carries e.conn = true) :
    TracksAll (M.insert e.conn (octetsOn e.conn h ++ [e])) (h ++ [e]) := by
  intro c
  have inserted : (M.insert e.conn (octetsOn e.conn h ++ [e])).lookup c =
      if e.conn = c then some (octetsOn e.conn h ++ [e]) else M.lookup c :=
    GMap.lookup_insert_eq_iff M e.conn c _
  by_cases here : e.conn = c
  · right
    rw [inserted, ite_eq_left here]
    subst here
    refine ⟨fun fresh => (fresh_snoc.1 fresh).2 rfl, ?_⟩
    rw [octetsOn_snoc, carries]
    rfl
  · rw [inserted, ite_eq_right here, fresh_snoc,
      octetsOn_snoc_other h (by
        cases carried : e.carries c
        · rfl
        · exact absurd (NetEvent.conn_of_carries carried) here)]
    simpa [here] using tracks c

/-- A connection is accepted, or closed: no octets. -/
theorem TracksAll.noOctets {M : GMap Conn (List NetEvent)} {h : List NetEvent} {e : NetEvent}
    (tracks : TracksAll M h) (known : ¬ Fresh h e.conn) (none : ∀ c, e.carries c = false) :
    TracksAll M (h ++ [e]) := by
  intro c
  rw [fresh_snoc, octetsOn_snoc_other h (none c)]
  by_cases here : e.conn = c
  · subst here
    rcases tracks e.conn with ⟨fresh, _⟩ | ⟨_, found⟩
    · exact absurd fresh known
    · exact .inr ⟨fun fresh => known fresh.1, found⟩
  · simpa [here] using tracks c

/-- The table agrees with the owner of `c`. -/
theorem TracksAll.owned {M : GMap Conn (List NetEvent)} {h : List NetEvent} {c : Conn}
    {own : List NetEvent} (tracks : TracksAll M h) (found : M.lookup c = some own) :
    octetsOn c h = own := by
  rcases tracks c with ⟨-, none⟩ | ⟨-, some⟩
  · rw [none] at found; cases found
  · rw [some] at found; exact (Option.some.inj found)

section steps
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable (limits : Limits) (hpack : H2.Compression) (C : PartsContract GF)

/-! ## A connection of any version -/

/-- What the owner of a connection gets for an event that its client adds: for a request, what the
handler is given. -/
def PartsContract.arrival : Event → IProp GF
  | .req i r => C.pre i r
  | _ => iprop(True)

/-- The events that a client adds go into the application's invariant one by one. -/
theorem inv_arrivals (stream : List StreamEvent) (new : List Event)
    (arrivals : ∀ e ∈ new, e.IsArrival) (wf : Wf (wholeOf stream ++ new)) :
    ⊢ C.inv stream ={⊤ ∖ ↑httpN}=∗
      C.inv (stream ++ new.map .whole) ∗ [∗list] _k ↦ e ∈ new, C.arrival e := by
  induction new generalizing stream with
  | nil =>
    iintro HC
    imodintro
    rw [List.map_nil, List.append_nil]
    iframe HC
    iapply BigSepL.bigSepL_nil.2
    itrivial
  | cons e new ih =>
    rw [List.append_cons] at wf
    rw [List.map_cons, List.append_cons]
    have wf1 : Wf (wholeOf stream ++ [e]) := ((wf_append _ _).1 wf).1
    rw [← wholeOf_snoc_whole] at wf
    have ih := ih (stream ++ [.whole e]) (fun x mem => arrivals x (List.mem_cons_of_mem _ mem)) wf
    have arrives := arrivals e (List.mem_cons_self ..)
    iintro HC
    ihave Hstep : iprop(|={⊤ ∖ ↑httpN}=> C.inv (stream ++ [.whole e]) ∗ C.arrival e) $$ [HC]
    · cases e with
      | req i r =>
        iapply (show ⊢ C.inv stream ={⊤ ∖ ↑httpN}=∗ C.inv (stream ++ [.whole (.req i r)]) ∗ C.arrival (.req i r)
          from C.on_req stream i r wf1) $$ HC
      | bad i why =>
        imod C.on_bad stream i why wf1 $$ HC with HC
        imodintro
        iframe HC
        unfold PartsContract.arrival; itrivial
      | resp i v => exact arrives.elim
      | junk i => exact arrives.elim
    imod Hstep with ⟨HC, He⟩
    imod ih $$ HC with ⟨HC, Hnew⟩
    imodintro
    iframe HC
    iapply BigSepL.bigSepL_cons.2
    iframe He Hnew

variable (γ : GName)

/-- Accepting a connection: whoever accepts it owns it. If it fails, nothing happens. -/
theorem all_accept :
    ⊢ httpInvAllAt limits hpack γ C ={⊤,∅}=∗ ∃ h, tcpHist h ∗
      ((tcpHist h ={∅,⊤}=∗ True) ∧
       (∀ c, ⌜Fresh h c⌝ -∗ tcpHist (h ++ [.accept c]) ={∅,⊤}=∗
         ownOctets (GF := GF) γ c [])) := by
  unfold httpInvAllAt httpStateAll
  iintro #Hinv
  imod inv_acc (E := ⊤) (N := httpN) (fun _ _ => CoPset.mem_full) $$ Hinv
    with ⟨⟨%h, %M, >Hh, >HM, >%Ht, >%Hwf, HC⟩, Hclose⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  iexists h
  iframe Hh
  isplit
  · iintro Hh
    imod Hmask
    imod Hclose $$ [Hh HM HC] with -
    · inext
      iexists h, M
      iframe Hh HM HC
      ipureintro; exact ⟨Ht, Hwf⟩
    imodintro
    itrivial
  iintro %c %Hc Hh
  have hM : M.lookup c = none := by
    rcases Ht c with ⟨-, h1⟩ | ⟨h1, -⟩
    · exact h1
    · exact absurd Hc h1
  imod Hmask
  imod Perennial.ghost_map_insert c ([] : List NetEvent) hM $$ HM with ⟨HM, Hc⟩
  imod Hclose $$ [Hh HM HC] with -
  · inext
    iexists h ++ [.accept c], M.insert c []
    iframe Hh HM
    rw [historyOf_accept, streamAllOf_accept]
    iframe HC
    ipureintro
    refine ⟨fun c' => ?_, Hwf⟩
    have inserted : (M.insert c ([] : List NetEvent)).lookup c' =
        if c = c' then some [] else M.lookup c' := GMap.lookup_insert_eq_iff M c c' _
    rw [inserted, fresh_snoc, octetsOn_snoc_other h (by rfl)]
    by_cases here : c = c'
    · subst here
      exact .inr ⟨fun fresh => fresh.2 rfl, by rw [ite_eq_left rfl, octetsOn_of_fresh Hc]⟩
    · rw [ite_eq_right here]
      simpa [NetEvent.conn, here] using Ht c'
  imodintro
  unfold ownOctets
  iexact Hc

/-- Receiving: the octets `d` bring what they add to the history, which are arrivals, and the
owner gets what the handlers of the requests among them are given. If the read fails, nothing
happens. -/
theorem all_recv (c : Conn) (own : List NetEvent) :
    ⊢ httpInvAllAt limits hpack γ C -∗ ownOctets γ c own ={⊤,∅}=∗ ∃ h, tcpHist h ∗
      ((tcpHist h ={∅,⊤}=∗ ownOctets γ c own) ∧
       (∀ d, £ 1 -∗ tcpHist (h ++ [.recv c d]) ={∅,⊤}=∗ ownOctets γ c (own ++ [.recv c d]) ∗
         [∗list] _k ↦ e ∈ versionEventsAt limits hpack own (.recv c d), C.arrival e)) := by
  unfold httpInvAllAt httpStateAll ownOctets
  iintro #Hinv Hc
  imod inv_acc (E := ⊤) (N := httpN) (fun _ _ => CoPset.mem_full) $$ Hinv
    with ⟨⟨%h, %M, >Hh, >HM, >%Ht, >%Hwf, HC⟩, Hclose⟩
  icases Perennial.ghost_map_lookup $$ HM Hc with %HM
  have hown := Ht.owned HM
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  iexists h
  iframe Hh
  isplit
  · iintro Hh
    imod Hmask
    imod Hclose $$ [Hh HM HC] with -
    · inext
      iexists h, M
      iframe Hh HM HC
      ipureintro; exact ⟨Ht, Hwf⟩
    imodintro
    iexact Hc
  · iintro %d Hlc Hh
    imod Hmask
    imod lc_fupd_elim_later $$ Hlc HC with HC
    have Hwf' := wf_historyOf_recv (hpack := hpack) c d Hwf
    have heq : historyOf limits hpack (h ++ [.recv c d]) =
        historyOf limits hpack h ++ versionEventsAt limits hpack own (.recv c d) := by
      rw [historyOf_snoc, show (NetEvent.recv c d).conn = c from rfl, hown]
    have arrivals : ∀ e ∈ versionEventsAt limits hpack own (.recv c d), e.IsArrival :=
      versionEventsAt_recv_arrivals d (fun e mem => mem_octetsOn (hown ▸ mem))
        (hown ▸ not_sentEarly_of_wf (limits := limits) (hpack := hpack)
          ((wf_historyOf_iff h).1 Hwf c))
    have hstream : streamAllOf limits hpack (h ++ [.recv c d]) = streamAllOf limits hpack h ++
        (versionEventsAt limits hpack own (.recv c d)).map .whole := by
      rw [streamAllOf_snoc, show (NetEvent.recv c d).conn = c from rfl, hown,
        versionStreamAt_other fun _ _ same => by cases same]
    imod inv_arrivals C _ _ arrivals (by rw [wholeOf_streamAllOf, ← heq]; exact Hwf') $$ HC
      with ⟨HC, Hgiven⟩
    imod Perennial.ghost_map_update (own ++ [.recv c d] : List NetEvent) $$ HM Hc with ⟨HM, Hc⟩
    imod Hclose $$ [Hh HM HC] with -
    · inext
      iexists h ++ [.recv c d], M.insert c (own ++ [.recv c d])
      iframe Hh HM
      rw [hstream]
      iframe HC
      ipureintro
      refine ⟨?_, Hwf'⟩
      have tracks := Ht.octets (e := .recv c d) (by simp [NetEvent.carries, NetEvent.conn])
      rwa [show (NetEvent.recv c d).conn = c from rfl, hown] at tracks
    imodintro
    iframe Hc Hgiven

/-- Closing a connection changes nothing that the framework tracks. Its owner is not needed. -/
theorem all_close (c : Conn) :
    ⊢ httpInvAllAt limits hpack γ C ={⊤,∅}=∗ ∃ h, tcpHist (GF := GF) h ∗
      (tcpHist (if IsOpen h c then h ++ [.close c] else h) ={∅,⊤}=∗ True) := by
  unfold httpInvAllAt httpStateAll
  iintro #Hinv
  imod inv_acc (E := ⊤) (N := httpN) (fun _ _ => CoPset.mem_full) $$ Hinv
    with ⟨⟨%h, %M, >Hh, >HM, >%Ht, >%Hwf, HC⟩, Hclose⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  iexists h
  iframe Hh
  iintro Hh
  imod Hmask
  by_cases ho : IsOpen h c
  · rw [ite_eq_left ho]
    have Ht' : TracksAll M (h ++ [.close c]) :=
      Ht.noOctets (e := .close c) (fun fresh => fresh _ ho.1 rfl) (fun _ => rfl)
    imod Hclose $$ [Hh HM HC] with -
    · inext
      iexists h ++ [.close c], M
      iframe Hh HM
      rw [historyOf_close, streamAllOf_close]
      iframe HC
      ipureintro; exact ⟨Ht', Hwf⟩
    imodintro
    itrivial
  · rw [ite_eq_right ho]
    imod Hclose $$ [Hh HM HC] with -
    · inext
      iexists h, M
      iframe Hh HM HC
      ipureintro; exact ⟨Ht, Hwf⟩
    imodintro
    itrivial

/-- What the owner of a connection knows of its octets. -/
theorem ownOctets_known (c : Conn) (own : List NetEvent) :
    ⊢ httpInvAllAt limits hpack γ C -∗ ownOctets γ c own ={⊤}=∗ ownOctets γ c own ∗
      ⌜(∀ e ∈ own, e.carries c = true) ∧ Wf (historyOf limits hpack own)⌝ := by
  unfold httpInvAllAt httpStateAll ownOctets
  iintro #Hinv Hc
  imod inv_acc (E := ⊤) (N := httpN) (fun _ _ => CoPset.mem_full) $$ Hinv
    with ⟨⟨%h, %M, >Hh, >HM, >%Ht, >%Hwf, HC⟩, Hclose⟩
  icases Perennial.ghost_map_lookup $$ HM Hc with %HM
  have hown := Ht.owned HM
  imod Hclose $$ [Hh HM HC] with -
  · inext
    iexists h, M
    iframe Hh HM HC
    ipureintro; exact ⟨Ht, Hwf⟩
  imodintro
  iframe Hc
  ipureintro
  subst hown
  exact ⟨fun e mem => mem_octetsOn mem, (wf_historyOf_iff h).1 Hwf c⟩

/-- Sending the octets `d`. The step `step` is that of the application: it may take `P`, and give
`Q`. -/
theorem all_send (c : Conn) (own : List NetEvent) (d : Bytes) (P Q : IProp GF)
    (step : ∀ h : List NetEvent, octetsOn c h = own → Wf (historyOf limits hpack h) →
      Wf (historyOf limits hpack (h ++ [.send c d])) ∧
        (⊢ C.inv (streamAllOf limits hpack h) -∗ P ={⊤ ∖ ↑httpN}=∗
          C.inv (streamAllOf limits hpack (h ++ [.send c d])) ∗ Q)) :
    ⊢ httpInvAllAt limits hpack γ C -∗ ownOctets γ c own -∗ P -∗ £ 1 ={⊤,∅}=∗
      ∃ h, tcpHist h ∗ (tcpHist (h ++ [.send c d]) ={∅,⊤}=∗
        ownOctets γ c (own ++ [.send c d]) ∗ Q) := by
  unfold httpInvAllAt httpStateAll ownOctets
  iintro #Hinv Hc HP Hlc
  imod inv_acc (E := ⊤) (N := httpN) (fun _ _ => CoPset.mem_full) $$ Hinv
    with ⟨⟨%h, %M, >Hh, >HM, >%Ht, >%Hwf, HC⟩, Hclose⟩
  icases Perennial.ghost_map_lookup $$ HM Hc with %HM
  have hown : octetsOn c h = own := Ht.owned HM
  have Ht' : TracksAll (M.insert c (own ++ [.send c d])) (h ++ [.send c d]) := by
    have tracks := Ht.octets (e := .send c d) (by simp [NetEvent.carries, NetEvent.conn])
    rwa [show (NetEvent.send c d).conn = c from rfl, hown] at tracks
  obtain ⟨Hwf', step⟩ := step h hown Hwf
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  iexists h
  iframe Hh
  iintro Hh
  imod Hmask
  imod Perennial.ghost_map_update (own ++ [.send c d] : List NetEvent) $$ HM Hc with ⟨HM, Hc⟩
  imod lc_fupd_elim_later $$ Hlc HC with HC
  imod step $$ HC HP with ⟨HC, HQ⟩
  imod Hclose $$ [Hh HM HC] with -
  · inext
    iexists h ++ [.send c d], M.insert c (own ++ [.send c d])
    iframe Hh HM HC
    ipureintro; exact ⟨Ht', Hwf'⟩
  imodintro
  iframe Hc HQ

/-- Sending octets that add nothing to the history. -/
theorem all_send_silent (c : Conn) (own : List NetEvent) (d : Bytes)
    (silent : versionStreamAt limits hpack own (.send c d) = []) :
    ⊢ httpInvAllAt limits hpack γ C -∗ ownOctets γ c own -∗ £ 1 ={⊤,∅}=∗
      ∃ h, tcpHist h ∗ (tcpHist (h ++ [.send c d]) ={∅,⊤}=∗
        ownOctets γ c (own ++ [.send c d])) := by
  have all := all_send limits hpack C γ c own d iprop(True) iprop(True) fun h same wf => by
    have nothing : streamAllOf limits hpack (h ++ [.send c d]) = streamAllOf limits hpack h := by
      rw [streamAllOf_send same, silent, List.append_nil]
    refine ⟨by rw [← wholeOf_streamAllOf, nothing, wholeOf_streamAllOf]; exact wf, ?_⟩
    rw [nothing]
    iintro HC -
    imodintro
    iframe HC
  iintro #Hinv Hc Hlc
  imod all $$ Hinv Hc [] Hlc with ⟨%h, Hh, Hdone⟩
  · itrivial
  imodintro
  iexists h
  iframe Hh
  iintro Hh
  imod Hdone $$ Hh with ⟨Hc, -⟩
  imodintro
  iexact Hc

/-- Sending octets that add the events `new`, which are the next parts of the response `v` to the
message `m`. If the response is then complete, this takes what is owed for it. Before that, it is
kept. -/
theorem all_send_parts (c : Conn) (own : List NetEvent) (d : Bytes) (n : Nat)
    (m : Except Refusal Request) (v : Response) (ended : Bool) (new : List StreamEvent)
    (adds : versionStreamAt limits hpack own (.send c d) = new)
    (leave : MayLeave (streamAllOf limits hpack own) ⟨c, n⟩ v new)
    (arrived : inEvent c n m ∈ historyOf limits hpack own)
    (allowed : Allowed (historyOf limits hpack own) (.resp ⟨c, n⟩ v))
    (last : .whole (.resp ⟨c, n⟩ v) ∈ new → ended = true) :
    ⊢ httpInvAllAt limits hpack γ C -∗ ownOctets γ c own -∗ C.toStream.owed ⟨c, n⟩ v ended m -∗
      £ 1 ={⊤,∅}=∗ ∃ h, tcpHist h ∗ (tcpHist (h ++ [.send c d]) ={∅,⊤}=∗
        ownOctets γ c (own ++ [.send c d]) ∗
          (⌜.whole (.resp ⟨c, n⟩ v) ∈ new⌝ ∨ C.toStream.owed ⟨c, n⟩ v ended m)) :=
  all_send limits hpack C γ c own d _ _ fun h same wf => by
    have wf' := wf_historyOf_resp (i := ⟨c, n⟩) same wf allowed
    rw [← wholeOf_streamAllOf] at wf'
    have leave : MayLeave (streamAllOf limits hpack h) ⟨c, n⟩ v new := by
      subst same
      have parts := parts_streamAllOf_conn (limits := limits) (hpack := hpack) h ⟨c, n⟩
      exact leave.congr ⟨parts.1.symm, parts.2.symm⟩
    have added := streamAllOf_send (limits := limits) (hpack := hpack) same d
    rw [adds] at added
    refine ⟨by rw [← wholeOf_streamAllOf, added]; exact leave.wf wf', ?_⟩
    rw [added]
    exact inv_leave C m wf' (by rw [wholeOf_streamAllOf]; exact mem_historyOf_of_own same arrived)
      leave last

/-! ## A connection of HTTP/1.1 -/

/-- The bytes received on `c` are `rs`, those sent are `ss`, the client speaks HTTP/1.1, and only
the owner of this can change any of it: `ownConn`, for this invariant. -/
def ownHttp1 (γ : GName) (c : Conn) (rs ss : Bytes) : IProp GF :=
  iprop(∃ own, ownOctets γ c own ∗
    ⌜received c own = rs ∧ sent c own = ss ∧ versionOf rs = .http1⌝)

omit [HasExt tcpExt] in
/-- The arrivals that are the messages `l`, in the form that the code of HTTP/1.1 uses. -/
theorem arrivals_given (c : Conn) (l : List (Except Refusal Request)) (n : Nat) :
    ([∗list] _k ↦ e ∈ l.mapIdx (fun k m => inEvent c (n + k) m), C.arrival e) ⊢
      [∗list] k ↦ m ∈ l, C.toStream.given ⟨c, n + k⟩ m := by
  induction l generalizing n with
  | nil =>
    iintro -
    iapply BigSepL.bigSepL_nil.2
    itrivial
  | cons m l ih =>
    have shift : (l.mapIdx fun k m => inEvent c (n + (k + 1)) m) =
        l.mapIdx fun k m => inEvent c (n + 1 + k) m := by
      congr 1; funext k m; congr 1; omega
    rw [List.mapIdx_cons, shift]
    iintro Hall
    icases BigSepL.bigSepL_cons.1 $$ Hall with ⟨Hm, Hl⟩
    iapply BigSepL.bigSepL_cons.2
    isplitl [Hm]
    · cases m with
      | ok r =>
        iapply (show C.arrival (inEvent c (n + 0) (.ok r)) ⊢ C.toStream.given ⟨c, n + 0⟩ (.ok r)
          from .rfl) $$ Hm
      | error why =>
        unfold StreamContract.given; itrivial
    · ihave Hl := ih (n + 1) $$ Hl
      iapply BigSepL.bigSepL_mono (fun {k m'} _ => by
        rw [show n + 1 + k = n + (k + 1) by omega]) $$ Hl

/-- Receiving on a connection of HTTP/1.1: `http_recv`. -/
theorem all1_recv (c : Conn) (rs ss : Bytes) :
    ⊢ httpInvAllAt limits hpack γ C -∗ ownHttp1 γ c rs ss ={⊤,∅}=∗ ∃ h, tcpHist h ∗
      ((tcpHist h ={∅,⊤}=∗ ownHttp1 γ c rs ss) ∧
       (∀ d, £ 1 -∗ tcpHist (h ++ [.recv c d]) ={∅,⊤}=∗ ownHttp1 γ c (rs ++ d) ss ∗
         [∗list] k ↦ m ∈ newRequests limits rs d,
           C.toStream.given
             ⟨c, (messages (parseRequest limits) parseRequest_stable.lt rs).length + k⟩ m)) := by
  unfold ownHttp1
  iintro #Hinv ⟨%own, Hc, %known⟩
  obtain ⟨hrs, hss, version⟩ := known
  imod all_recv limits hpack C γ c own $$ Hinv Hc with ⟨%h, Hh, Hdone⟩
  imodintro
  iexists h
  iframe Hh
  isplit
  · iintro Hh
    icases Hdone with ⟨Hdone, -⟩
    imod Hdone $$ Hh with Hc
    imodintro
    iexists own
    iframe Hc
    ipureintro; exact ⟨hrs, hss, version⟩
  · iintro %d Hlc Hh
    icases Hdone with ⟨-, Hdone⟩
    imod Hdone $$ %d Hlc Hh with ⟨Hc, Hgiven⟩
    have adds := httpOf_recv limits own c d
    unfold requestsOn at adds
    rw [hrs] at adds
    have hversion : versionOf (received (NetEvent.recv c d).conn own) = .http1 := by
      rw [show (NetEvent.recv c d).conn = c from rfl, hrs]; exact version
    rw [versionEventsAt_http1 hversion, eventsAt_of_httpOf adds]
    imodintro
    isplitl [Hc]
    · iexists own ++ [.recv c d]
      iframe Hc
      ipureintro
      exact ⟨by simp [received_append, received, hrs], by simp [sent_append, sent, hss],
        versionOf_http1 d version⟩
    · iapply arrivals_given C c _ _ $$ Hgiven

/-- Sending the piece `d` of a response on a connection of HTTP/1.1: `http_send`. -/
theorem all1_send (c : Conn) (rs buf ss a d b : Bytes) (n : Nat) (told : Bool)
    (m : Except Refusal Request) (v : Response) (ended : Bool) (last : b = [] → ended = true)
    (hss : Sent limits rs buf ss n told) (hr : Renders (questionOf m) v (a ++ d ++ b)) (hd : d ≠ [])
    (hm : (messages (parseRequest limits) parseRequest_stable.lt rs)[n]? = some m)
    (hbuf : (messages (parseRequest limits) parseRequest_stable.lt buf)[0]? = some m) :
    ⊢ httpInvAllAt limits hpack γ C -∗ ownHttp1 γ c rs (ss ++ a) -∗
      C.toStream.owed ⟨c, n⟩ v ended m -∗ £ 1 ={⊤,∅}=∗
      ∃ h, tcpHist h ∗ (tcpHist (h ++ [.send c d]) ={∅,⊤}=∗
        ownHttp1 γ c rs (ss ++ a ++ d) ∗ (⌜b = []⌝ ∨ C.toStream.owed ⟨c, n⟩ v ended m)) := by
  unfold ownHttp1
  iintro #Hinv ⟨%own, Hc, %known⟩ Howed Hlc
  obtain ⟨hrs, hsent, version⟩ := known
  imod ownOctets_known limits hpack C γ c own $$ Hinv Hc with ⟨Hc, %known⟩
  obtain ⟨single, wf⟩ := known
  have hversion : versionOf (received c own) = .http1 := by rw [hrs]; exact version
  have notEarly := not_sentEarly_of_wf (limits := limits) (hpack := hpack) (c := c) wf
  have isHttp : historyOf limits hpack own = httpOf limits own := by
    rw [historyOf_single own single notEarly, hversion]
  have wf1 : Wf (httpOf limits own) := by rw [← isHttp]; exact wf
  have hreq : requestsOn limits c own =
      messages (parseRequest limits) parseRequest_stable.lt rs := by
    unfold requestsOn; rw [hrs]
  have hss' : Sent limits (received c own) buf ss n told := by rw [hrs]; exact hss
  have hresp : (responsesOn limits c own).length = n :=
    responsesOn_length hsent hss' hbuf (b := d ++ b) (by simpa using hr) (by simp [hd])
  have wf2 := wf_resp (v := v) wf1 (by
    rw [hresp, hreq]; exact (List.getElem?_eq_some_iff.1 hm).1)
  rw [hresp] at wf2
  obtain ⟨old, new, adds, head, shown, going, grows, whole⟩ :=
    streamOf_send hsent hss' hbuf hr hd wf1
  have parts := parts_streamAllOf_http1 (limits := limits) (hpack := hpack) own single notEarly
    (by rw [hversion]; decide) ⟨c, n⟩
  have adds : versionStreamAt limits hpack own (.send c d) =
      (new.map (partsOf ⟨c, n⟩ old)).getD [] := by
    unfold versionStreamAt
    rw [show (NetEvent.send c d).conn = c from rfl, hversion]
    exact List.append_cancel_left ((streamOf_snoc own (.send c d)).symm.trans adds)
  have leave : MayLeave (streamAllOf limits hpack own) ⟨c, n⟩ v
        ((new.map (partsOf ⟨c, n⟩ old)).getD []) ∧
      (.whole (.resp ⟨c, n⟩ v) ∈ (new.map (partsOf ⟨c, n⟩ old)).getD [] → b = []) := by
    cases new with
    | none => exact ⟨trivial, fun mem => by cases mem⟩
    | some seen =>
      obtain ⟨sameHead, begins, grows, going'⟩ := grows seen rfl
      have hlast : seen.ended = true → b = [] := fun done =>
        Classical.byContradiction fun more => by rw [going' more] at done; cases done
      obtain ⟨leave, isWhole⟩ := mayLeave_partsOf (stream := streamAllOf limits hpack own)
        (parts.1.trans head) (parts.2.trans shown) going sameHead begins grows
        fun done => by cases whole (hlast done); rfl
      exact ⟨leave, fun mem => hlast (isWhole.1 mem)⟩
  imod all_send_parts limits hpack C γ c own d n m v ended _ adds leave.1
    (by rw [isHttp]; exact inEvent_mem limits c own n m (by rw [hreq]; exact hm))
    (by rw [isHttp]; exact ((wf_snoc _ _).1 wf2).2) (fun mem => last (leave.2 mem))
    $$ Hinv Hc Howed Hlc with ⟨%h, Hh, Hdone⟩
  imodintro
  iexists h
  iframe Hh
  iintro Hh
  imod Hdone $$ Hh with ⟨Hc, Howed⟩
  imodintro
  isplitl [Hc]
  · iexists own ++ [.send c d]
    iframe Hc
    ipureintro
    exact ⟨by simp [received_append, received, hrs], by simp [sent_append, sent, hsent], version⟩
  · icases Howed with (%done | Howed)
    · ileft; ipureintro; exact leave.2 done
    · iright; iexact Howed

/-- Sending the piece `d` of `continueResponse` on a connection of HTTP/1.1: `http_continue`. -/
theorem all1_continue (c : Conn) (rs buf ss a d b : Bytes) (n : Nat)
    (hss : Sent limits rs buf ss n false) (expects : expectsContinue limits buf = true)
    (whole : a ++ d ++ b = continueResponse) :
    ⊢ httpInvAllAt limits hpack γ C -∗ ownHttp1 γ c rs (ss ++ a) -∗ £ 1 ={⊤,∅}=∗
      ∃ h, tcpHist h ∗ (tcpHist (h ++ [.send c d]) ={∅,⊤}=∗ ownHttp1 γ c rs (ss ++ a ++ d)) := by
  unfold ownHttp1
  iintro #Hinv ⟨%own, Hc, %known⟩ Hlc
  obtain ⟨hrs, hsent, version⟩ := known
  have same := streamOf_send_continue (d := d) hsent (by rw [hrs]; exact hss) expects whole
  have silent : versionStreamAt limits hpack own (.send c d) = [] := by
    unfold versionStreamAt
    rw [show (NetEvent.send c d).conn = c from rfl, hrs, version]
    exact List.append_right_eq_self.1 ((streamOf_snoc own (.send c d)).symm.trans same)
  imod all_send_silent limits hpack C γ c own d silent $$ Hinv Hc Hlc with ⟨%h, Hh, Hdone⟩
  imodintro
  iexists h
  iframe Hh
  iintro Hh
  imod Hdone $$ Hh with Hc
  imodintro
  iexists own ++ [.send c d]
  iframe Hc
  ipureintro
  exact ⟨by simp [received_append, received, hrs], by simp [sent_append, sent, hsent], version⟩

end steps

/-! ## At the operations of the network -/

section ops
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt]
variable [go_gctx : GoGlobalContext] [go.IntoValInj GoString] [go.IntoValInj w64]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable (limits : Limits) (hpack : H2.Compression) (C : PartsContract GF) (γ : GName)

theorem wp_allAccept (l : w64) (Φ : val → IProp GF) :
    ⊢ httpInvAllAt limits hpack γ C -∗
      (Φ (PairV #(W64 0) #false) ∧
       (∀ c : w64, ownOctets γ (tcpConn GF c) [] -∗ Φ (PairV #c #true))) -∗
      WP (ExternalOp tcpExt.name "Accept" (Val #l)) {{ Φ }} := by
  iintro #Hinv HΦ
  iapply wp_tcpAccept
  rw [Std.LawfulSet.diff_empty]
  inext
  imod all_accept limits hpack C γ $$ Hinv with ⟨%h, Hh, Hdone⟩
  imodintro
  iexists h
  iframe Hh
  iintro %c %ok ⟨-, Hh⟩
  cases ok with
  | false =>
    rw [ite_eq_right (by decide)]
    icases Hh with ⟨%zero, Hh⟩
    subst zero
    icases Hdone with ⟨Hdone, -⟩
    imod Hdone $$ Hh with -
    iintro !> -
    icases HΦ with ⟨HΦ, -⟩
    iexact HΦ
  | true =>
    rw [ite_eq_left rfl]
    icases Hh with ⟨%fresh, Hh⟩
    icases Hdone with ⟨-, Hdone⟩
    imod Hdone $$ %(tcpConn GF c) %fresh Hh with Hc
    iintro !> -
    icases HΦ with ⟨-, HΦ⟩
    iapply HΦ $$ Hc

theorem wp_allRead (c max : w64) (own : List NetEvent) (Φ : val → IProp GF) :
    ⊢ httpInvAllAt limits hpack γ C -∗ ownOctets γ (tcpConn GF c) own -∗
      ((ownOctets γ (tcpConn GF c) own -∗ Φ (PairV #(go!"") #false)) ∧
       (∀ d : GoString, ownOctets γ (tcpConn GF c) (own ++ [.recv (tcpConn GF c) d]) -∗
         ([∗list] _k ↦ e ∈ versionEventsAt limits hpack own (.recv (tcpConn GF c) d),
           C.arrival e) -∗
         Φ (PairV #d #true))) -∗
      WP (ExternalOp tcpExt.name "Read" (Val (PairV #c #max))) {{ Φ }} := by
  iintro #Hinv Hc HΦ
  iapply wp_tcpRead
  rw [Std.LawfulSet.diff_empty]
  inext
  imod all_recv limits hpack C γ (tcpConn GF c) own $$ Hinv Hc with ⟨%h, Hh, Hdone⟩
  imodintro
  iexists h
  iframe Hh
  iintro %d %ok ⟨Hlc, Hh⟩
  cases ok with
  | false =>
    rw [ite_eq_right (by decide)]
    icases Hh with ⟨%nothing, Hh⟩
    subst nothing
    icases Hdone with ⟨Hdone, -⟩
    imod Hdone $$ Hh with Hc
    iintro !> -
    icases HΦ with ⟨HΦ, -⟩
    iapply HΦ $$ Hc
  | true =>
    rw [ite_eq_left rfl]
    icases Hh with ⟨-, Hh⟩
    icases Hdone with ⟨-, Hdone⟩
    imod Hdone $$ %d Hlc Hh with ⟨Hc, Hgiven⟩
    iintro !> -
    icases HΦ with ⟨-, HΦ⟩
    iapply HΦ $$ %d Hc Hgiven

theorem wp_allClose (c : w64) (Φ : val → IProp GF) :
    ⊢ httpInvAllAt limits hpack γ C -∗ Φ #() -∗
      WP (ExternalOp tcpExt.name "Close" (Val #c)) {{ Φ }} := by
  iintro #Hinv HΦ
  iapply wp_tcpClose
  rw [Std.LawfulSet.diff_empty]
  inext
  imod all_close limits hpack C γ (tcpConn GF c) $$ Hinv with ⟨%h, Hh, Hdone⟩
  imodintro
  iexists h
  iframe Hh
  iintro ⟨-, Hh⟩
  imod Hdone $$ Hh with -
  iintro !> -
  iexact HΦ

theorem wp_all1Read (c max : w64) (rs ss : Bytes) (Φ : val → IProp GF) :
    ⊢ httpInvAllAt limits hpack γ C -∗ ownHttp1 γ (tcpConn GF c) rs ss -∗
      ((ownHttp1 γ (tcpConn GF c) rs ss -∗ Φ (PairV #(go!"") #false)) ∧
       (∀ d : GoString, ownHttp1 γ (tcpConn GF c) (rs ++ d) ss -∗
         ([∗list] k ↦ m ∈ newRequests limits rs d,
           C.toStream.given ⟨tcpConn GF c,
             (messages (parseRequest limits) parseRequest_stable.lt rs).length + k⟩ m) -∗
         Φ (PairV #d #true))) -∗
      WP (ExternalOp tcpExt.name "Read" (Val (PairV #c #max))) {{ Φ }} := by
  iintro #Hinv Hc HΦ
  iapply wp_tcpRead
  rw [Std.LawfulSet.diff_empty]
  inext
  imod all1_recv limits hpack C γ (tcpConn GF c) rs ss $$ Hinv Hc with ⟨%h, Hh, Hdone⟩
  imodintro
  iexists h
  iframe Hh
  iintro %d %ok ⟨Hlc, Hh⟩
  cases ok with
  | false =>
    rw [ite_eq_right (by decide)]
    icases Hh with ⟨%nothing, Hh⟩
    subst nothing
    icases Hdone with ⟨Hdone, -⟩
    imod Hdone $$ Hh with Hc
    iintro !> -
    icases HΦ with ⟨HΦ, -⟩
    iapply HΦ $$ Hc
  | true =>
    rw [ite_eq_left rfl]
    icases Hh with ⟨-, Hh⟩
    icases Hdone with ⟨-, Hdone⟩
    imod Hdone $$ %d Hlc Hh with ⟨Hc, Hgiven⟩
    iintro !> -
    icases HΦ with ⟨-, HΦ⟩
    iapply HΦ $$ %d Hc Hgiven

/-- Sending the bytes `d` of a response on a connection of HTTP/1.1: `wp_httpSend`. -/
theorem wp_all1Send (c : w64) (rs buf ss a d b : Bytes) (n : Nat) (told : Bool)
    (m : Except Refusal Request) (v : Response) (ended : Bool) (last : b = [] → ended = true)
    (hss : Sent limits rs buf ss n told) (hr : Renders (questionOf m) v (a ++ d ++ b))
    (hm : (messages (parseRequest limits) parseRequest_stable.lt rs)[n]? = some m)
    (hbuf : (messages (parseRequest limits) parseRequest_stable.lt buf)[0]? = some m)
    (Φ : val → IProp GF) :
    ⊢ httpInvAllAt limits hpack γ C -∗ ownHttp1 γ (tcpConn GF c) rs (ss ++ a) -∗
      C.toStream.owed ⟨tcpConn GF c, n⟩ v ended m -∗
      ((ownHttp1 γ (tcpConn GF c) rs (ss ++ a ++ d) -∗
          (⌜b = []⌝ ∨ C.toStream.owed ⟨tcpConn GF c, n⟩ v ended m) -∗ Φ #true) ∧ Φ #false) -∗
      WP (ExternalOp tcpExt.name "Write" (Val (PairV #c #(d : GoString)))) {{ Φ }} := by
  iintro #Hinv Hc HP HΦ
  iapply wp_tcpWrite c d (fun rest => iprop(∃ before, ⌜d = before ++ rest⌝ ∗
    ownHttp1 γ (tcpConn GF c) rs (ss ++ (a ++ before)) ∗
    (⌜rest ++ b = []⌝ ∨ C.toStream.owed ⟨tcpConn GF c, n⟩ v ended m))) Φ
    $$ [] [Hc HP] [HΦ]
  · iintro !> %d₁ %d₂ %Hd ⟨%before, %Hbefore, Hc, HP⟩ Hlc
    icases HP with (%Hnil | HP)
    · exact absurd (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 Hnil).1).1 Hd
    imod all1_send limits hpack C γ (tcpConn GF c) rs buf ss (a ++ before) d₁ (d₂ ++ b) n told m v
      ended (fun none => last (List.append_eq_nil_iff.1 none).2) hss
      (by rw [Hbefore] at hr; simpa using hr) Hd hm hbuf $$ Hinv Hc HP Hlc with ⟨%h, Hh, Hdone⟩
    imodintro
    iexists h
    iframe Hh
    iintro - Hh
    imod Hdone $$ Hh with ⟨Hc, HP⟩
    imodintro
    iexists before ++ d₁
    rw [show ss ++ (a ++ (before ++ d₁)) = ss ++ (a ++ before) ++ d₁ by simp]
    iframe Hc HP
    ipureintro; simpa using Hbefore
  · iexists []
    rw [List.append_nil]
    iframe Hc
    isplitr
    · ipureintro; rfl
    · iright; iexact HP
  · isplit
    · iintro ⟨%before, %Hbefore, Hc, HP⟩
      icases HΦ with ⟨HΦ, -⟩
      rw [List.append_nil] at Hbefore
      subst Hbefore
      rw [List.nil_append, ← List.append_assoc]
      iapply HΦ $$ Hc HP
    · iintro %rest -
      icases HΦ with ⟨-, HΦ⟩
      iexact HΦ

/-- Sending `continueResponse` on a connection of HTTP/1.1: `wp_httpContinue`. -/
theorem wp_all1Continue (c : w64) (rs buf ss : Bytes) (n : Nat)
    (hss : Sent limits rs buf ss n false) (expects : expectsContinue limits buf = true)
    (Φ : val → IProp GF) :
    ⊢ httpInvAllAt limits hpack γ C -∗ ownHttp1 γ (tcpConn GF c) rs ss -∗
      ((ownHttp1 γ (tcpConn GF c) rs (ss ++ continueResponse) -∗ Φ #true) ∧ Φ #false) -∗
      WP (ExternalOp tcpExt.name "Write" (Val (PairV #c #(continueResponse : GoString))))
        {{ Φ }} := by
  iintro #Hinv Hc HΦ
  iapply wp_tcpWrite c continueResponse (fun rest => iprop(∃ a, ⌜continueResponse = a ++ rest⌝ ∗
    ownHttp1 γ (tcpConn GF c) rs (ss ++ a))) Φ $$ [] [Hc] [HΦ]
  · iintro !> %d₁ %d₂ - ⟨%a, %Ha, Hc⟩ Hlc
    imod all1_continue limits hpack C γ (tcpConn GF c) rs buf ss a d₁ d₂ n hss expects
      (by rw [List.append_assoc, ← Ha]) $$ Hinv Hc Hlc with ⟨%h, Hh, Hdone⟩
    imodintro
    iexists h
    iframe Hh
    iintro - Hh
    imod Hdone $$ Hh with Hc
    imodintro
    iexists a ++ d₁
    rw [← List.append_assoc]
    iframe Hc
    ipureintro; simpa using Ha
  · iexists []
    rw [List.append_nil]
    iframe Hc
    ipureintro; rfl
  · isplit
    · iintro ⟨%a, %Ha, Hc⟩
      icases HΦ with ⟨HΦ, -⟩
      rw [List.append_nil] at Ha
      rw [Ha]
      iapply HΦ $$ Hc
    · iintro %rest -
      icases HΦ with ⟨-, HΦ⟩
      iexact HΦ

end ops

end Wandler
