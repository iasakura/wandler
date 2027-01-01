/-
Reasoning principles for the network extension.

`tcpHist h` says that the history so far is `h`. There is one for the whole program. Whoever
owns it decides what may be received and sent, so it lives in an invariant (`httpInv`,
`Wandler/Framework/Contract.lean`), and the specs below are logically atomic: they borrow it for
one step. They also hand over the later credit of that step, to strip the later of what comes
out of the invariant with it.
-/
module

public import Perennial.GooseLang.Lifting
public import Perennial.Ghost.GhostVar
public import Perennial.Golang.Defn.PostLang
public import Wandler.Net.Impl

@[expose] public section

noncomputable section

namespace Wandler

open Perennial Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

def NetEvent.repr' : NetEvent → (w64 ⊕ (w64 × Bytes)) ⊕ ((w64 × Bytes) ⊕ w64)
  | .accept c => .inl (.inl c)
  | .recv c d => .inl (.inr (c, d))
  | .send c d => .inr (.inl (c, d))
  | .close c => .inr (.inr c)

instance netEvent_countable : Pos.Countable NetEvent :=
  .ofInjective (fun e => Pos.Countable.encode e.repr') fun a b h => by
    have h := Pos.encode_inj h
    cases a <;> cases b <;> simp_all [NetEvent.repr']

/-! ## Ghost state -/

/-- The ghost state of the network: the name of the history. -/
structure TcpGS (GF : BundledGFunctors) where
  allG : AllG GF
  name : GName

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

/-- The program starts with the history. -/
instance tcp_interp : ExtInterp tcpExt where
  LocalGS _ := Unit
  GlobalGS := TcpGS
  localCtx _ _ := iprop(True)
  globalCtx := tcpHalf
  PreG := AllG
  initgP _ := True
  initP _ _ := True
  globalStart := tcpHalf
  localStart _ _ := iprop(True)
  global_init _ hPre h _ := tcp_global_init hPre h
  local_init _ _ _ _ _ := by
    iapply bupd_intro
    iexists ()
    isplitl [] <;> itrivial

instance tcp_init_compat : ExtInitCompat tcpExt where
  initgP_of_init _ _ := trivial
  initP_of_init _ _ _ := trivial

/-! ## Specs -/

section lifting
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt tcpExt] [GoGlobalContext]
  [go.IntoValInj GoString] [go.IntoValInj w64]
variable {hlc : HasLC} {GF : BundledGFunctors} [G : GooseGlobalGS hlc GF] [L : GooseLocalGS GF]
variable {s : Stuckness} {E : CoPset}

/-- The history so far. -/
abbrev tcpHist (h : List NetEvent) : IProp GF := tcpHalf (extGlobalGS tcpExt) h

/-- `Listen(addr)` returns some number, and may fail. -/
theorem wp_tcpListen (addr : GoString) (Φ : val → IProp GF) :
    (∀ (l : w64) (ok : Bool), Φ (PairV #l #ok))
    ⊢ WP (ExternalOp tcpExt.name "Listen" (Val #addr)) @ s; E {{ Φ }} := by
  iintro HΦ
  iapply wp_extStep "Listen" #addr Φ (by simp)
  iintro %σ %u %h Hheap Hl Hg
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplitr
  · ipureintro
    exact ⟨_, σ, u, h, rfl, addr, rfl, rfl, W64 0, false, rfl⟩
  inext
  iintro %e' %σ' %u' %h' %Hst _
  obtain ⟨rfl, _, -, rfl, l, ok, rfl⟩ := Hst
  imod Hclose
  imodintro
  iframe Hheap Hl Hg
  iapply wp_value'
  iapply HΦ

/-- `Accept(l)` returns a connection that was never used, or fails. -/
theorem wp_tcpAccept (l : w64) (Φ : val → IProp GF) :
    (£ 1 -∗ |={E,∅}=> ∃ h, tcpHist h ∗
      ((tcpHist h ={∅,E}=∗ Φ (PairV #(W64 0) #false)) ∧
       (∀ c, ⌜Fresh h c⌝ -∗ tcpHist (h ++ [.accept c]) ={∅,E}=∗ Φ (PairV #c #true))))
    ⊢ WP (ExternalOp tcpExt.name "Accept" (Val #l)) @ s; E {{ Φ }} := by
  iloeb as IH
  iintro HAU
  iapply wp_extStep "Accept" #l Φ (by simp)
  iintro %σ %u %h Hheap Hl Hg
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplitr
  · ipureintro
    exact ⟨_, σ, u, h, rfl, l, rfl, .inl ⟨rfl, rfl⟩⟩
  inext
  iintro %e' %σ' %u' %h' %Hst Hlc
  obtain ⟨rfl, l', -, Hst⟩ := Hst
  imod Hclose
  rcases Hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨c, Hc, rfl, rfl⟩
  · imodintro
    iframe Hheap Hl Hg
    iapply IH
    iexact HAU
  · imod HAU $$ Hlc with ⟨%h₁, Hh, Hdone, -⟩
    icases tcpHalf_agree _ _ _ $$ Hg Hh with %Heq
    subst Heq
    imod Hdone $$ Hh with HΦ
    imodintro
    iframe Hheap Hl Hg
    iapply wp_value'
    iexact HΦ
  · imod HAU $$ Hlc with ⟨%h₁, Hh, -, Hdone⟩
    icases tcpHalf_agree _ _ _ $$ Hg Hh with %Heq
    subst Heq
    imod tcpHalf_update _ _ _ _ $$ Hg Hh with ⟨Hg, Hh⟩
    imod Hdone $$ %c %Hc Hh with HΦ
    imodintro
    iframe Hheap Hl Hg
    iapply wp_value'
    iexact HΦ

/-- `Read(c, max)` returns some bytes a client sent, or fails. -/
theorem wp_tcpRead (c max : w64) (Φ : val → IProp GF) :
    (£ 1 -∗ |={E,∅}=> ∃ h, tcpHist h ∗
      ((tcpHist h ={∅,E}=∗ Φ (PairV #(go!"") #false)) ∧
       (∀ data : GoString, ⌜data ≠ [] ∧ data.length ≤ max.toNat ∧ IsOpen h c⌝ -∗
         tcpHist (h ++ [.recv c data]) ={∅,E}=∗ Φ (PairV #data #true))))
    ⊢ WP (ExternalOp tcpExt.name "Read" (Val (PairV #c #max))) @ s; E {{ Φ }} := by
  iloeb as IH
  iintro HAU
  iapply wp_extStep "Read" (PairV #c #max) Φ (by simp [val.isPanic])
  iintro %σ %u %h Hheap Hl Hg
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplitr
  · ipureintro
    exact ⟨_, σ, u, h, rfl, c, max, rfl, .inl ⟨rfl, rfl⟩⟩
  inext
  iintro %e' %σ' %u' %h' %Hst Hlc
  obtain ⟨rfl, c', max', Hv, Hst⟩ := Hst
  obtain ⟨Hc, Hmax⟩ := val.PairV.inj Hv
  obtain rfl := go.intoVal_inj Hc
  obtain rfl := go.intoVal_inj Hmax
  imod Hclose
  rcases Hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨data, Hne, Hlen, Hopen, rfl, rfl⟩
  · imodintro
    iframe Hheap Hl Hg
    iapply IH
    iexact HAU
  · imod HAU $$ Hlc with ⟨%h₁, Hh, Hdone, -⟩
    icases tcpHalf_agree _ _ _ $$ Hg Hh with %Heq
    subst Heq
    imod Hdone $$ Hh with HΦ
    imodintro
    iframe Hheap Hl Hg
    iapply wp_value'
    iexact HΦ
  · imod HAU $$ Hlc with ⟨%h₁, Hh, -, Hdone⟩
    icases tcpHalf_agree _ _ _ $$ Hg Hh with %Heq
    subst Heq
    imod tcpHalf_update _ _ _ _ $$ Hg Hh with ⟨Hg, Hh⟩
    imod Hdone $$ %data %(⟨Hne, Hlen, Hopen⟩ : _ ∧ _ ∧ _) Hh with HΦ
    imodintro
    iframe Hheap Hl Hg
    iapply wp_value'
    iexact HΦ

/-- `Write(c, data)` sends `data` in pieces, each at a step of its own. `P rest` is what holds
while `rest` is still to be sent. If the call fails, some `rest` was not sent. -/
theorem wp_tcpWrite (c : w64) (data : GoString) (P : GoString → IProp GF) (Φ : val → IProp GF) :
    ⊢ □ (∀ (d₁ : GoString) (d₂ : GoString), ⌜d₁ ≠ []⌝ -∗ P (d₁ ++ d₂) -∗ £ 1 ={E,∅}=∗
        ∃ h, tcpHist h ∗ (⌜IsOpen h c⌝ -∗ tcpHist (h ++ [.send c d₁]) ={∅,E}=∗ P d₂)) -∗
      P data -∗ ((P [] -∗ Φ #true) ∧ (∀ rest, P rest -∗ Φ #false)) -∗
      WP (ExternalOp tcpExt.name "Write" (Val (PairV #c #data))) @ s; E {{ Φ }} := by
  iintro #Hsend
  iloeb as IH generalizing %data
  iintro HP HΦ
  iapply wp_extStep "Write" (PairV #c #data) Φ (by simp [val.isPanic])
  iintro %σ %u %h Hheap Hl Hg
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplitr
  · ipureintro
    exact ⟨_, σ, u, h, rfl, c, data, rfl, .inr (.inl ⟨rfl, rfl⟩)⟩
  inext
  iintro %e' %σ' %u' %h' %Hst Hlc
  obtain ⟨rfl, c', data', Hv, Hst⟩ := Hst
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
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplitr
  · ipureintro
    exact ⟨_, σ, u, h, rfl, c, rfl, rfl, go!"", rfl⟩
  inext
  iintro %e' %σ' %u' %h' %Hst _
  obtain ⟨rfl, _, -, rfl, addr, rfl⟩ := Hst
  imod Hclose
  imodintro
  iframe Hheap Hl Hg
  iapply wp_value'
  iapply HΦ

/-- `Close(c)` closes `c` if it is open. -/
theorem wp_tcpClose (c : w64) (Φ : val → IProp GF) :
    (|={E,∅}=> ∃ h, tcpHist h ∗
      (tcpHist (if IsOpen h c then h ++ [.close c] else h) ={∅,E}=∗ Φ #()))
    ⊢ WP (ExternalOp tcpExt.name "Close" (Val #c)) @ s; E {{ Φ }} := by
  iintro HAU
  iapply wp_extStep "Close" #c Φ (by simp)
  iintro %σ %u %h Hheap Hl Hg
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplitr
  · ipureintro
    exact ⟨_, σ, u, _, rfl, c, rfl, rfl, rfl⟩
  inext
  iintro %e' %σ' %u' %h' %Hst _
  obtain ⟨rfl, c', Hc, rfl, rfl⟩ := Hst
  obtain rfl := go.intoVal_inj Hc
  imod Hclose
  imod HAU with ⟨%h₁, Hh, Hdone⟩
  icases tcpHalf_agree _ _ _ $$ Hg Hh with %Heq
  subst Heq
  imod tcpHalf_update _ _ _ _ $$ Hg Hh with ⟨Hg, Hh⟩
  imod Hdone $$ Hh with HΦ
  imodintro
  iframe Hheap Hl Hg
  iapply wp_value'
  iexact HΦ

end lifting

end Wandler
