/-
The framework's ghost steps for a server whose connections speak HTTP/1.1 or HTTP/2: what
`httpInvAll` gives and takes at each operation of the network.

The first part is for a connection of any version. Whoever accepts a connection owns the list of
its octets, which is empty (`all_accept`). What a client sends brings requests, and the owner gets
what their handlers are given (`all_recv`). Closing a connection changes nothing
(`all_close`).

The second part is for a connection of HTTP/1.1. `ownHttp1` is `ownConn` of
`Wandler/Framework/Contract.lean` for this invariant, and `all1_recv`, `all1_send` and
`all1_continue` are `http_recv`, `http_send` and `http_continue` of `Wandler/Framework/Steps.lean`.
They follow from the theorems about one connection of HTTP/1.1, which `Wandler/Http/VersionsSteps.lean`
carries over to `historyOf`.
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
variable (limits : Limits) (hpack : H2.Compression) (C : Contract GF)

/-! ## A connection of any version -/

/-- What the owner of a connection gets for an event that its client adds: for a request, what the
handler is given. -/
def Contract.arrival : Event → IProp GF
  | .req i r => C.pre i r
  | _ => iprop(True)

/-- The events that a client adds go into the application's invariant one by one. -/
theorem inv_arrivals (H new : List Event) (arrivals : ∀ e ∈ new, e.IsArrival)
    (wf : Wf (H ++ new)) :
    ⊢ C.inv H ={⊤ ∖ ↑httpN}=∗ C.inv (H ++ new) ∗ [∗list] _k ↦ e ∈ new, C.arrival e := by
  induction new generalizing H with
  | nil =>
    iintro HC
    imodintro
    rw [List.append_nil]
    iframe HC
    iapply BigSepL.bigSepL_nil.2
    itrivial
  | cons e new ih =>
    rw [List.append_cons] at wf ⊢
    have wf1 : Wf (H ++ [e]) := ((wf_append _ _).1 wf).1
    have ih := ih (H ++ [e]) (fun x mem => arrivals x (List.mem_cons_of_mem _ mem)) wf
    have arrives := arrivals e (List.mem_cons_self ..)
    iintro HC
    ihave Hstep : iprop(|={⊤ ∖ ↑httpN}=> C.inv (H ++ [e]) ∗ C.arrival e) $$ [HC]
    · cases e with
      | req i r =>
        iapply (show ⊢ C.inv H ={⊤ ∖ ↑httpN}=∗ C.inv (H ++ [.req i r]) ∗ C.arrival (.req i r)
          from C.on_req H i r wf1) $$ HC
      | bad i why =>
        imod C.on_bad H i why wf1 $$ HC with HC
        imodintro
        iframe HC
        unfold Contract.arrival; itrivial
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
    rw [historyOf_accept]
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
    ⊢ httpInvAllAt limits hpack γ C -∗ ownOctets γ c own -∗ £ 1 ={⊤,∅}=∗ ∃ h, tcpHist h ∗
      ((tcpHist h ={∅,⊤}=∗ ownOctets γ c own) ∧
       (∀ d, tcpHist (h ++ [.recv c d]) ={∅,⊤}=∗ ownOctets γ c (own ++ [.recv c d]) ∗
         [∗list] _k ↦ e ∈ versionEventsAt limits hpack own (.recv c d), C.arrival e)) := by
  unfold httpInvAllAt httpStateAll ownOctets
  iintro #Hinv Hc Hlc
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
  · iintro %d Hh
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
    rw [heq] at Hwf'
    imod inv_arrivals C _ _ arrivals Hwf' $$ HC with ⟨HC, Hgiven⟩
    imod Perennial.ghost_map_update (own ++ [.recv c d] : List NetEvent) $$ HM Hc with ⟨HM, Hc⟩
    imod Hclose $$ [Hh HM HC] with -
    · inext
      iexists h ++ [.recv c d], M.insert c (own ++ [.recv c d])
      iframe Hh HM
      rw [heq]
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
      rw [historyOf_close]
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

end steps

end Wandler
