/-
Reasoning principles for the network extension.

`tcpHist h` says that the history so far is `h`. There is one for the whole program, and it stays
when the server crashes. Whoever owns it decides what may be received and sent, so it lives in an
invariant (`httpInv`, `Wandler/Framework/Contract.lean`), and the specs of `Accept`, `Read` and
`Close` are logically atomic: they borrow it for one step. In

  `<<{ ∀∀ h, tcpHist h }>> e @@ ∅ <<{ ∃∃ y, β }>> {{ RET v; True }}`

the caller gives `tcpHist h`, whatever `h` is at that step, and gets `β` back at the same step; `e`
then returns `v`. The caller may open any invariant for the step (`∅` names those that it may not
open). `β` also has the later credit of the step (`£ 1`), to strip the later of what came out of
the invariant with `tcpHist`. `Write` takes many steps, and its spec says what each of them does.

`tcpRun` is the run of the server that a proof is about: one node, between two of its crashes.
`tcpConn c` is the connection that this run knows by the number `c`.
-/
module

public import Perennial.GooseLang.Lifting
public import Perennial.GooseLang.CrashAdequacy
public import Perennial.Ghost.GhostVar
public import Perennial.Golang.Defn.PostLang
public import Perennial.ProgramLogic.AtomicFupd
public import Wandler.Net.Impl

@[expose] public section

noncomputable section

namespace Wandler

open Perennial Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

def Conn.repr' (c : Conn) : (Nat × Nat) × w64 := ((c.run.node, c.run.starts), c.number)

theorem Conn.repr'_inj {c d : Conn} (h : c.repr' = d.repr') : c = d := by
  obtain ⟨⟨_, _⟩, _⟩ := c
  obtain ⟨⟨_, _⟩, _⟩ := d
  cases h; rfl

instance conn_countable : Pos.Countable Conn :=
  .ofInjective (fun c => Pos.Countable.encode c.repr') fun _ _ h =>
    Conn.repr'_inj (Pos.encode_inj h)

def NetEvent.repr' : NetEvent →
    (((Nat × Nat) × w64) ⊕ (((Nat × Nat) × w64) × Bytes)) ⊕
      ((((Nat × Nat) × w64) × Bytes) ⊕ ((Nat × Nat) × w64))
  | .accept c => .inl (.inl c.repr')
  | .recv c d => .inl (.inr (c.repr', d))
  | .send c d => .inr (.inl (c.repr', d))
  | .close c => .inr (.inr c.repr')

instance netEvent_countable : Pos.Countable NetEvent :=
  .ofInjective (fun e => Pos.Countable.encode e.repr') fun a b h => by
    have h := Pos.encode_inj h
    cases a <;> cases b <;> simp only [NetEvent.repr', Sum.inl.injEq, Sum.inr.injEq,
      Prod.mk.injEq, reduceCtorEq] at h
    · rw [Conn.repr'_inj h]
    · rw [Conn.repr'_inj h.1, h.2]
    · rw [Conn.repr'_inj h.1, h.2]
    · rw [Conn.repr'_inj h]

/-! ## Ghost state -/

/-- The ghost state of the network: the name of the history. -/
structure TcpGS (GF : BundledGFunctors) where
  allG : AllG GF
  name : GName

/-- What a run of the server knows of the network: which run it is. -/
structure TcpRunGS where
  run : Run

section ghost
variable {GF : BundledGFunctors}

def tcpHalf (hG : TcpGS GF) (h : List NetEvent) : IProp GF :=
  letI := hG.allG
  ghostVar hG.name (1 : Qp).half h

instance tcpHalf_timeless (hG : TcpGS GF) (h : List NetEvent) : Timeless (tcpHalf hG h) := by
  letI := hG.allG
  unfold tcpHalf; infer_instance

theorem tcpHalf_agree (hG : TcpGS GF) (h h' : List NetEvent) :
    ⊢ tcpHalf hG h -∗ tcpHalf hG h' -∗ ⌜h = h'⌝ := by
  letI := hG.allG
  exact ghostVar_agree _ _ _ _ _

theorem tcpHalf_update (hG : TcpGS GF) (h h' k : List NetEvent) :
    ⊢ tcpHalf hG h -∗ tcpHalf hG h' ==∗ tcpHalf hG k ∗ tcpHalf hG k := by
  letI := hG.allG
  exact ghostVar_update_halves _ _ _ _

theorem tcp_global_init (hPre : AllG GF) (h : List NetEvent) :
    ⊢@{IProp GF} |==> ∃ hG : TcpGS GF, tcpHalf hG h ∗ tcpHalf hG h := by
  letI := hPre
  imod ghostVar_alloc (GF := GF) h with ⟨%γ, H⟩
  imodintro
  iexists (⟨hPre, γ⟩ : TcpGS GF)
  unfold tcpHalf
  iapply (ghostVar_split_half γ 1 h).mp $$ H

end ghost

/-- The program starts with the history. A run knows which run it is. -/
instance tcp_interp : ExtInterp tcpExt where
  LocalGS _ := TcpRunGS
  GlobalGS := TcpGS
  localCtx hL run := iprop(⌜hL.run = run⌝)
  globalCtx := tcpHalf
  PreG := AllG
  initgP _ := True
  initP _ _ := True
  globalStart := tcpHalf
  localStart _ _ := iprop(True)
  global_init _ hPre h _ := tcp_global_init hPre h
  local_init _ _ run _ _ := by
    iapply bupd_intro
    iexists (⟨run⟩ : TcpRunGS)
    isplitl []
    · ipureintro; rfl
    · itrivial

instance tcp_init_compat : ExtInitCompat tcpExt where
  initgP_of_init _ _ := trivial
  initP_of_init _ _ _ := trivial

theorem tcp_local_crash (GF : BundledGFunctors) (hL : TcpRunGS) (run : Run) :
    ⊢@{IProp GF} iprop(⌜hL.run = run⌝) ==∗
      ∃ hL' : TcpRunGS, iprop(⌜hL'.run = run.next⌝) ∗ iprop(⌜hL'.run = hL.run.next⌝) := by
  iintro %Hrun
  imodintro
  iexists (⟨run.next⟩ : TcpRunGS)
  isplit
  · ipureintro; rfl
  · ipureintro; rw [Hrun]

/-- After a crash the node is in its next run. The history is as it was. -/
instance tcp_crash_interp : ExtCrashInterp tcpExt where
  crashStart hL hL' := iprop(⌜hL'.run = hL.run.next⌝)
  local_crash GF _ hL run run' crashed := by
    obtain rfl : run' = Run.next run := crashed
    exact tcp_local_crash GF hL run

/-! ## Specs -/

section lifting
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [GoGlobalContext]
  [go.IntoValInj GoString] [go.IntoValInj w64]
variable {hlc : HasLC} {GF : BundledGFunctors} [G : GooseGlobalGS hlc GF] [L : GooseLocalGS GF]
variable {s : Stuckness} {E : CoPset}

/-- The history so far. -/
abbrev tcpHist (h : List NetEvent) : IProp GF := tcpHalf (extGlobalGS tcpExt) h

variable (GF) in
/-- The run of the server that the proof is about. -/
abbrev tcpRun : Run := (extLocalGS (GF := GF) tcpExt).run

variable (GF) in
/-- The connection that this run of the server knows by the number `c`. -/
abbrev tcpConn (c : w64) : Conn := ⟨tcpRun GF, c⟩

theorem tcp_local_ctx_eq (run : Run) :
    ExtInterp.localCtx (E := tcpExt) (GF := GF) (extLocalGS tcpExt) run ⊣⊢
      ⌜tcpRun GF = run⌝ := .rfl

theorem tcp_local_ctx :
    ⊢ ExtInterp.localCtx (E := tcpExt) (GF := GF) (extLocalGS tcpExt) (tcpRun GF) := by
  iapply (tcp_local_ctx_eq _).mpr
  ipureintro; rfl

/-- `Listen(addr)` returns some number, and may fail. -/
theorem wp_tcpListen (addr : GoString) (Φ : val → IProp GF) :
    (∀ (l : w64) (ok : Bool), Φ (PairV #l #ok))
    ⊢ WP (ExternalOp tcpExt.name "Listen" (Val #addr)) @ s; E {{ Φ }} := by
  iintro HΦ
  iapply wp_extStep "Listen" #addr Φ (by simp)
  iintro %σ %u %h Hheap Hl Hg
  icases (tcp_local_ctx_eq u).mp $$ Hl with %Hrun
  subst Hrun
  ihave Hl := tcp_local_ctx
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplitr
  · ipureintro
    exact ⟨_, σ, _, h, rfl, rfl, addr, rfl, rfl, W64 0, false, rfl⟩
  inext
  iintro %e' %σ' %u' %h' %Hst _
  obtain ⟨rfl, rfl, _, -, rfl, l, ok, rfl⟩ := Hst
  imod Hclose
  imodintro
  iframe Hheap Hl Hg
  iapply wp_value'
  iapply HΦ

/-- `Accept(l)` returns a connection that was never used, or fails. -/
theorem wp_tcpAccept (l : w64) :
    <<{ ∀∀ h, tcpHist (GF := GF) h }>>
      (ExternalOp tcpExt.name "Accept" (Val #l)) @@ ∅
    <<{ ∃∃ (c : w64) (ok : Bool), £ 1 ∗
        if ok then ⌜Fresh h (tcpConn GF c)⌝ ∗ tcpHist (h ++ [.accept (tcpConn GF c)])
        else ⌜c = W64 0⌝ ∗ tcpHist h }>>
    {{ RET (PairV #c #ok); True }} := by
  iintro %Φ HAU
  rw [Std.LawfulSet.diff_empty]
  iloeb as IH
  iapply wp_extStep "Accept" #l Φ (by simp)
  iintro %σ %u %h Hheap Hl Hg
  icases (tcp_local_ctx_eq u).mp $$ Hl with %Hrun
  subst Hrun
  ihave Hl := tcp_local_ctx
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplitr
  · ipureintro
    exact ⟨_, σ, _, h, rfl, rfl, l, rfl, .inl ⟨rfl, rfl⟩⟩
  inext
  iintro %e' %σ' %u' %h' %Hst Hlc
  obtain ⟨rfl, rfl, l', -, Hst⟩ := Hst
  imod Hclose
  rcases Hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨c, Hc, rfl, rfl⟩
  · imodintro
    iframe Hheap Hl Hg
    iapply IH
    iexact HAU
  · imod HAU with ⟨%h₁, Hh, Hdone⟩
    icases tcpHalf_agree _ _ _ $$ Hg Hh with %Heq
    subst Heq
    imod Hdone $$ %(W64 0) %false [Hh Hlc] with HΦ
    · rw [ite_eq_right (by decide)]
      iframe Hlc Hh
      ipureintro; rfl
    imodintro
    iframe Hheap Hl Hg
    iapply wp_value'
    iapply HΦ
    itrivial
  · imod HAU with ⟨%h₁, Hh, Hdone⟩
    icases tcpHalf_agree _ _ _ $$ Hg Hh with %Heq
    subst Heq
    imod tcpHalf_update _ _ _ (_ ++ [.accept (tcpConn GF c)]) $$ Hg Hh with ⟨Hg, Hh⟩
    imod Hdone $$ %c %true [Hh Hlc] with HΦ
    · rw [ite_eq_left rfl]
      iframe Hlc Hh
      ipureintro; exact Hc
    imodintro
    iframe Hheap Hl Hg
    iapply wp_value'
    iapply HΦ
    itrivial

/-- `Read(c, max)` returns some bytes a client sent, or fails. -/
theorem wp_tcpRead (c max : w64) :
    <<{ ∀∀ h, tcpHist (GF := GF) h }>>
      (ExternalOp tcpExt.name "Read" (Val (PairV #c #max))) @@ ∅
    <<{ ∃∃ (data : GoString) (ok : Bool), £ 1 ∗
        if ok then
          ⌜data ≠ [] ∧ data.length ≤ max.toNat ∧ IsOpen h (tcpConn GF c)⌝ ∗
          tcpHist (h ++ [.recv (tcpConn GF c) data])
        else ⌜data = go!""⌝ ∗ tcpHist h }>>
    {{ RET (PairV #data #ok); True }} := by
  iintro %Φ HAU
  rw [Std.LawfulSet.diff_empty]
  iloeb as IH
  iapply wp_extStep "Read" (PairV #c #max) Φ (by simp [val.isPanic])
  iintro %σ %u %h Hheap Hl Hg
  icases (tcp_local_ctx_eq u).mp $$ Hl with %Hrun
  subst Hrun
  ihave Hl := tcp_local_ctx
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplitr
  · ipureintro
    exact ⟨_, σ, _, h, rfl, rfl, c, max, rfl, .inl ⟨rfl, rfl⟩⟩
  inext
  iintro %e' %σ' %u' %h' %Hst Hlc
  obtain ⟨rfl, rfl, c', max', Hv, Hst⟩ := Hst
  obtain ⟨Hc, Hmax⟩ := val.PairV.inj Hv
  obtain rfl := go.intoVal_inj Hc
  obtain rfl := go.intoVal_inj Hmax
  imod Hclose
  rcases Hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨data, Hne, Hlen, Hopen, rfl, rfl⟩
  · imodintro
    iframe Hheap Hl Hg
    iapply IH
    iexact HAU
  · imod HAU with ⟨%h₁, Hh, Hdone⟩
    icases tcpHalf_agree _ _ _ $$ Hg Hh with %Heq
    subst Heq
    imod Hdone $$ %(go!"") %false [Hh Hlc] with HΦ
    · rw [ite_eq_right (by decide)]
      iframe Hlc Hh
      ipureintro; rfl
    imodintro
    iframe Hheap Hl Hg
    iapply wp_value'
    iapply HΦ
    itrivial
  · imod HAU with ⟨%h₁, Hh, Hdone⟩
    icases tcpHalf_agree _ _ _ $$ Hg Hh with %Heq
    subst Heq
    imod tcpHalf_update _ _ _ (_ ++ [.recv (tcpConn GF c) data]) $$ Hg Hh with ⟨Hg, Hh⟩
    imod Hdone $$ %data %true [Hh Hlc] with HΦ
    · rw [ite_eq_left rfl]
      iframe Hlc Hh
      ipureintro; exact ⟨Hne, Hlen, Hopen⟩
    imodintro
    iframe Hheap Hl Hg
    iapply wp_value'
    iapply HΦ
    itrivial

/-- `Write(c, data)` sends `data` in pieces, each at a step of its own. `P rest` is what holds
while `rest` is still to be sent. If the call fails, some `rest` was not sent. -/
theorem wp_tcpWrite (c : w64) (data : GoString) (P : GoString → IProp GF) (Φ : val → IProp GF) :
    ⊢ □ (∀ (d₁ : GoString) (d₂ : GoString), ⌜d₁ ≠ []⌝ -∗ P (d₁ ++ d₂) -∗ £ 1 ={E,∅}=∗
        ∃ h, tcpHist h ∗ (⌜IsOpen h (tcpConn GF c)⌝ -∗
          tcpHist (h ++ [.send (tcpConn GF c) d₁]) ={∅,E}=∗ P d₂)) -∗
      P data -∗ ((P [] -∗ Φ #true) ∧ (∀ rest, P rest -∗ Φ #false)) -∗
      WP (ExternalOp tcpExt.name "Write" (Val (PairV #c #data))) @ s; E {{ Φ }} := by
  iintro #Hsend
  iloeb as IH generalizing %data
  iintro HP HΦ
  iapply wp_extStep "Write" (PairV #c #data) Φ (by simp [val.isPanic])
  iintro %σ %u %h Hheap Hl Hg
  icases (tcp_local_ctx_eq u).mp $$ Hl with %Hrun
  subst Hrun
  ihave Hl := tcp_local_ctx
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplitr
  · ipureintro
    exact ⟨_, σ, _, h, rfl, rfl, c, data, rfl, .inr (.inl ⟨rfl, rfl⟩)⟩
  inext
  iintro %e' %σ' %u' %h' %Hst Hlc
  obtain ⟨rfl, rfl, c', data', Hv, Hst⟩ := Hst
  obtain ⟨Hc, Hd⟩ := val.PairV.inj Hv
  obtain rfl := go.intoVal_inj Hc
  obtain rfl := go.intoVal_inj (V := GoString) Hd
  imod Hclose
  rcases Hst with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨d₁, d₂, rfl, Hne, Hopen, rfl, rfl⟩
  · imodintro
    iframe Hheap Hl Hg
    iapply wp_value'
    icases HΦ with ⟨HΦ, -⟩
    iapply HΦ $$ HP
  · imodintro
    iframe Hheap Hl Hg
    iapply wp_value'
    icases HΦ with ⟨-, HΦ⟩
    iapply HΦ $$ HP
  · imod Hsend $$ %d₁ %d₂ %Hne HP Hlc with ⟨%h₁, Hh, Hdone⟩
    icases tcpHalf_agree _ _ _ $$ Hg Hh with %Heq
    subst Heq
    imod tcpHalf_update _ _ _ _ $$ Hg Hh with ⟨Hg, Hh⟩
    imod Hdone $$ %Hopen Hh with HP
    imodintro
    iframe Hheap Hl Hg
    iapply IH $$ HP HΦ

/-- `RemoteAddr(c)` returns some string. -/
theorem wp_tcpRemoteAddr (c : w64) (Φ : val → IProp GF) :
    (∀ addr : GoString, Φ #addr)
    ⊢ WP (ExternalOp tcpExt.name "RemoteAddr" (Val #c)) @ s; E {{ Φ }} := by
  iintro HΦ
  iapply wp_extStep "RemoteAddr" #c Φ (by simp)
  iintro %σ %u %h Hheap Hl Hg
  icases (tcp_local_ctx_eq u).mp $$ Hl with %Hrun
  subst Hrun
  ihave Hl := tcp_local_ctx
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplitr
  · ipureintro
    exact ⟨_, σ, _, h, rfl, rfl, c, rfl, rfl, go!"", rfl⟩
  inext
  iintro %e' %σ' %u' %h' %Hst _
  obtain ⟨rfl, rfl, _, -, rfl, addr, rfl⟩ := Hst
  imod Hclose
  imodintro
  iframe Hheap Hl Hg
  iapply wp_value'
  iapply HΦ

/-- `Close(c)` closes `c` if it is open. -/
theorem wp_tcpClose (c : w64) :
    <<{ ∀∀ h, tcpHist (GF := GF) h }>>
      (ExternalOp tcpExt.name "Close" (Val #c)) @@ ∅
    <<{ £ 1 ∗ tcpHist (if IsOpen h (tcpConn GF c) then h ++ [.close (tcpConn GF c)] else h) }>>
    {{ RET #(); True }} := by
  iintro %Φ HAU
  rw [Std.LawfulSet.diff_empty]
  iapply wp_extStep "Close" #c Φ (by simp)
  iintro %σ %u %h Hheap Hl Hg
  icases (tcp_local_ctx_eq u).mp $$ Hl with %Hrun
  subst Hrun
  ihave Hl := tcp_local_ctx
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplitr
  · ipureintro
    exact ⟨_, σ, _, _, rfl, rfl, c, rfl, rfl, rfl⟩
  inext
  iintro %e' %σ' %u' %h' %Hst Hlc
  obtain ⟨rfl, rfl, c', Hc, rfl, rfl⟩ := Hst
  obtain rfl := go.intoVal_inj Hc
  imod Hclose
  imod HAU with ⟨%h₁, Hh, Hdone⟩
  icases tcpHalf_agree _ _ _ $$ Hg Hh with %Heq
  subst Heq
  imod tcpHalf_update _ _ _ _ $$ Hg Hh with ⟨Hg, Hh⟩
  imod Hdone $$ [$Hlc $Hh] with HΦ
  imodintro
  iframe Hheap Hl Hg
  iapply wp_value'
  iapply HΦ
  itrivial

end lifting

end Wandler
