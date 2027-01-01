/-
Reasoning principles for the connections that the program opens itself.

`dialHist h` says that their history so far is `h`. There is one for the whole program, and it stays
when the server crashes. Whoever owns it decides what may be sent to other servers, so an
application puts it in an invariant, with what it wants to hold of that. The specs of `Dial`,
`ReadDialed` and `CloseDialed` are logically atomic: they borrow it for one step, and give the later
credit of that step back with it (`Wandler/Net/Specs.lean` explains the notation).

`dialConn c` is the connection of this history that this run knows by the number `c`.
-/
module

public import Wandler.Dial.Impl
public import Wandler.Net.Specs

@[expose] public section

noncomputable section

namespace Wandler

open Perennial Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

def DialEvent.repr' :
    DialEvent → (Conn × Bytes) ⊕ (Conn × Bytes) ⊕ (Conn × Bytes) ⊕ Conn
  | .dial c address => .inl (c, address)
  | .recv c d => .inr (.inl (c, d))
  | .send c d => .inr (.inr (.inl (c, d)))
  | .close c => .inr (.inr (.inr c))

instance dialEvent_countable : Pos.Countable DialEvent :=
  .ofInjective (fun e => Pos.Countable.encode e.repr') fun a b h => by
    have h := Pos.encode_inj h
    cases a <;> cases b <;> simp_all [DialEvent.repr']

/-! ## Ghost state -/

/-- The ghost state of these connections: the name of their history. -/
structure DialGS (GF : BundledGFunctors) where
  allG : AllG GF
  name : GName

section ghost
variable {GF : BundledGFunctors}

def dialHalf (hG : DialGS GF) (h : List DialEvent) : IProp GF :=
  letI := hG.allG
  ghostVar hG.name (1 : Qp).half h

instance dialHalf_timeless (hG : DialGS GF) (h : List DialEvent) : Timeless (dialHalf hG h) := by
  letI := hG.allG
  unfold dialHalf; infer_instance

theorem dialHalf_agree (hG : DialGS GF) (h h' : List DialEvent) :
    ⊢ dialHalf hG h -∗ dialHalf hG h' -∗ ⌜h = h'⌝ := by
  letI := hG.allG
  exact ghostVar_agree _ _ _ _ _

theorem dialHalf_update (hG : DialGS GF) (h h' k : List DialEvent) :
    ⊢ dialHalf hG h -∗ dialHalf hG h' ==∗ dialHalf hG k ∗ dialHalf hG k := by
  letI := hG.allG
  exact ghostVar_update_halves _ _ _ _

theorem dial_global_init (hPre : AllG GF) (h : List DialEvent) :
    ⊢@{IProp GF} |==> ∃ hG : DialGS GF, dialHalf hG h ∗ dialHalf hG h := by
  letI := hPre
  imod ghostVar_alloc (GF := GF) h with ⟨%γ, H⟩
  imodintro
  iexists (⟨hPre, γ⟩ : DialGS GF)
  unfold dialHalf
  iapply (ghostVar_split_half γ 1 h).mp $$ H

end ghost

/-- The program starts with the history. A run knows which run it is. -/
instance dial_interp : ExtInterp dialExt where
  LocalGS _ := TcpRunGS
  GlobalGS := DialGS
  localCtx hL run := iprop(⌜hL.run = run⌝)
  globalCtx := dialHalf
  PreG := AllG
  initgP _ := True
  initP _ _ := True
  globalStart := dialHalf
  localStart _ _ := iprop(True)
  global_init _ hPre h _ := dial_global_init hPre h
  local_init _ _ run _ _ := by
    iapply bupd_intro
    iexists (⟨run⟩ : TcpRunGS)
    isplitl []
    · ipureintro; rfl
    · itrivial

instance dial_init_compat : ExtInitCompat dialExt where
  initgP_of_init _ _ := trivial
  initP_of_init _ _ _ := trivial

/-- After a crash the node is in its next run. The history is as it was. -/
instance dial_crash_interp : ExtCrashInterp dialExt where
  crashStart hL hL' := iprop(⌜hL'.run = hL.run.next⌝)
  local_crash GF _ hL run run' crashed := by
    obtain rfl : run' = Run.next run := crashed
    exact tcp_local_crash GF hL run

/-! ## Specs -/

section lifting
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt dialExt] [GoGlobalContext]
  [go.IntoValInj GoString] [go.IntoValInj w64]
variable {hlc : HasLC} {GF : BundledGFunctors} [G : GooseGlobalGS hlc GF] [L : GooseLocalGS GF]
variable {s : Stuckness} {E : CoPset}

/-- The history so far of the connections that the program opened. -/
abbrev dialHist (h : List DialEvent) : IProp GF := dialHalf (extGlobalGS dialExt) h

variable (GF) in
/-- The run of the server that the proof is about, as this history counts them. -/
abbrev dialRun : Run := (extLocalGS (GF := GF) dialExt).run

variable (GF) in
/-- The connection of this history that this run of the server knows by the number `c`. -/
abbrev dialConn (c : w64) : Conn := ⟨dialRun GF, c⟩

theorem dial_local_ctx_eq (run : Run) :
    ExtInterp.localCtx (E := dialExt) (GF := GF) (extLocalGS dialExt) run ⊣⊢
      ⌜dialRun GF = run⌝ := .rfl

theorem dial_local_ctx :
    ⊢ ExtInterp.localCtx (E := dialExt) (GF := GF) (extLocalGS dialExt) (dialRun GF) := by
  iapply (dial_local_ctx_eq _).mpr
  ipureintro; rfl

/-- `Dial(address)` returns a connection to `address` that was never used, or fails. -/
theorem wp_dialDial (address : GoString) :
    <<{ ∀∀ h, dialHist (GF := GF) h }>>
      (ExternalOp dialExt.name "Dial" (Val #address)) @@ ∅
    <<{ ∃∃ (c : w64) (ok : Bool), £ 1 ∗
        if ok then ⌜Dial.Fresh h (dialConn GF c)⌝ ∗ dialHist (h ++ [.dial (dialConn GF c) address])
        else ⌜c = W64 0⌝ ∗ dialHist h }>>
    {{ RET (PairV #c #ok); True }} := by
  iintro %Φ HAU
  rw [Std.LawfulSet.diff_empty]
  iloeb as IH
  iapply wp_extStep "Dial" #address Φ (by simp)
  iintro %σ %u %h Hheap Hl Hg
  icases (dial_local_ctx_eq u).mp $$ Hl with %Hrun
  subst Hrun
  ihave Hl := dial_local_ctx
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplitr
  · ipureintro
    exact ⟨_, σ, _, h, rfl, rfl, address, rfl, .inl ⟨rfl, rfl⟩⟩
  inext
  iintro %e' %σ' %u' %h' %Hst Hlc
  obtain ⟨rfl, rfl, address', Ha, Hst⟩ := Hst
  obtain rfl := go.intoVal_inj (V := GoString) Ha
  imod Hclose
  rcases Hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨c, Hc, rfl, rfl⟩
  · imodintro
    iframe Hheap Hl Hg
    iapply IH
    iexact HAU
  · imod HAU with ⟨%h₁, Hh, Hdone⟩
    icases dialHalf_agree _ _ _ $$ Hg Hh with %Heq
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
    icases dialHalf_agree _ _ _ $$ Hg Hh with %Heq
    subst Heq
    imod dialHalf_update _ _ _ (_ ++ [.dial (dialConn GF c) address]) $$ Hg Hh with ⟨Hg, Hh⟩
    imod Hdone $$ %c %true [Hh Hlc] with HΦ
    · rw [ite_eq_left rfl]
      iframe Hlc Hh
      ipureintro; exact Hc
    imodintro
    iframe Hheap Hl Hg
    iapply wp_value'
    iapply HΦ
    itrivial

/-- `ReadDialed(c, max)` returns some bytes that the other server sent, or fails. -/
theorem wp_dialRead (c max : w64) :
    <<{ ∀∀ h, dialHist (GF := GF) h }>>
      (ExternalOp dialExt.name "Read" (Val (PairV #c #max))) @@ ∅
    <<{ ∃∃ (data : GoString) (ok : Bool), £ 1 ∗
        if ok then
          ⌜data ≠ [] ∧ data.length ≤ max.toNat ∧ Dial.IsOpen h (dialConn GF c)⌝ ∗
          dialHist (h ++ [.recv (dialConn GF c) data])
        else ⌜data = go!""⌝ ∗ dialHist h }>>
    {{ RET (PairV #data #ok); True }} := by
  iintro %Φ HAU
  rw [Std.LawfulSet.diff_empty]
  iloeb as IH
  iapply wp_extStep "Read" (PairV #c #max) Φ (by simp [val.isPanic])
  iintro %σ %u %h Hheap Hl Hg
  icases (dial_local_ctx_eq u).mp $$ Hl with %Hrun
  subst Hrun
  ihave Hl := dial_local_ctx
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
    icases dialHalf_agree _ _ _ $$ Hg Hh with %Heq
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
    icases dialHalf_agree _ _ _ $$ Hg Hh with %Heq
    subst Heq
    imod dialHalf_update _ _ _ (_ ++ [.recv (dialConn GF c) data]) $$ Hg Hh with ⟨Hg, Hh⟩
    imod Hdone $$ %data %true [Hh Hlc] with HΦ
    · rw [ite_eq_left rfl]
      iframe Hlc Hh
      ipureintro; exact ⟨Hne, Hlen, Hopen⟩
    imodintro
    iframe Hheap Hl Hg
    iapply wp_value'
    iapply HΦ
    itrivial

/-- `WriteDialed(c, data)` sends `data` in pieces, each at a step of its own. `P rest` is what holds
while `rest` is still to be sent. If the call fails, some `rest` was not sent. -/
theorem wp_dialWrite (c : w64) (data : GoString) (P : GoString → IProp GF) (Φ : val → IProp GF) :
    ⊢ □ (∀ (d₁ : GoString) (d₂ : GoString), ⌜d₁ ≠ []⌝ -∗ P (d₁ ++ d₂) -∗ £ 1 ={E,∅}=∗
        ∃ h, dialHist h ∗ (⌜Dial.IsOpen h (dialConn GF c)⌝ -∗
          dialHist (h ++ [.send (dialConn GF c) d₁]) ={∅,E}=∗ P d₂)) -∗
      P data -∗ ((P [] -∗ Φ #true) ∧ (∀ rest, P rest -∗ Φ #false)) -∗
      WP (ExternalOp dialExt.name "Write" (Val (PairV #c #data))) @ s; E {{ Φ }} := by
  iintro #Hsend
  iloeb as IH generalizing %data
  iintro HP HΦ
  iapply wp_extStep "Write" (PairV #c #data) Φ (by simp [val.isPanic])
  iintro %σ %u %h Hheap Hl Hg
  icases (dial_local_ctx_eq u).mp $$ Hl with %Hrun
  subst Hrun
  ihave Hl := dial_local_ctx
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
    icases dialHalf_agree _ _ _ $$ Hg Hh with %Heq
    subst Heq
    imod dialHalf_update _ _ _ _ $$ Hg Hh with ⟨Hg, Hh⟩
    imod Hdone $$ %Hopen Hh with HP
    imodintro
    iframe Hheap Hl Hg
    iapply IH $$ HP HΦ

/-- `CloseDialed(c)` closes `c` if it is open. -/
theorem wp_dialClose (c : w64) :
    <<{ ∀∀ h, dialHist (GF := GF) h }>>
      (ExternalOp dialExt.name "Close" (Val #c)) @@ ∅
    <<{ £ 1 ∗ dialHist
          (if Dial.IsOpen h (dialConn GF c) then h ++ [.close (dialConn GF c)] else h) }>>
    {{ RET #(); True }} := by
  iintro %Φ HAU
  rw [Std.LawfulSet.diff_empty]
  iapply wp_extStep "Close" #c Φ (by simp)
  iintro %σ %u %h Hheap Hl Hg
  icases (dial_local_ctx_eq u).mp $$ Hl with %Hrun
  subst Hrun
  ihave Hl := dial_local_ctx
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
  icases dialHalf_agree _ _ _ $$ Hg Hh with %Heq
  subst Heq
  imod dialHalf_update _ _ _ _ $$ Hg Hh with ⟨Hg, Hh⟩
  imod Hdone $$ [$Hlc $Hh] with HΦ
  imodintro
  iframe Hheap Hl Hg
  iapply wp_value'
  iapply HΦ
  itrivial

end lifting

end Wandler
