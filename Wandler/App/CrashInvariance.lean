/-
A property of the shared state of the extensions that holds at every moment of every execution
with crashes.

Perennial's `goose_crash_adequacy` says of an execution with crashes that no thread goes wrong.
Its `goose_invariance` says more, that a property of the extensions' shared state holds at the
end, but only of executions without crashes. `goose_crash_invariance` says it of executions with
crashes. It has the premises of `goose_crash_adequacy`, and one more: at the first start, the
proof gives a way to read the property off the interpretation of the shared state.
-/
module

public import Perennial.GooseLang.CrashAdequacy

@[expose] public section

noncomputable section

namespace Wandler

open Perennial Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

section crash
variable [GooseExts] [GooseInterp] [GooseSemantics] [GoGlobalContext] [GooseCrashInterp]
variable {GF : BundledGFunctors}

/-- `goose_crash_invariance`, for the bounded semantics. -/
theorem goose_crash_invariance_blang [hPre : GooseGpreS GF] (N T : Nat) (hN : 0 < N) (hT : 1 < T)
    (e : Expr) (σ : state) (g : GlobalState) (φinv : ExtsGlobalState exts → Prop)
    (Hinitg : extsInitgP g.globalWorld) (Hinit : extsInitP σ.world g.globalWorld)
    (P : ∀ [GooseGlobalGS .hasLC GF], GooseLocalGS GF → IProp GF)
    (Hstart : ∀ [hG : HeapGS .hasLC GF],
      receiptBound GF = N →
      threadBound GF = T →
      hG.goose_localGS.goose_go_local_context = σ.goState.goLctx →
      ⊢ extsGlobalStart (GF := GF) g.globalWorld -∗
        extsLocalStart (GF := GF) σ.world -∗
        ownGoState σ.goState.packageState ={⊤}=∗
        P hG.goose_localGS ∗ (∀ g', extsGlobalCtx (GF := GF) g' ={⊤,∅}=∗ ⌜φinv g'⌝))
    (Hwp : ∀ [hG : HeapGS .hasLC GF],
      receiptBound GF = N →
      threadBound GF = T →
      hG.goose_localGS.goose_go_local_context = σ.goState.goLctx →
      ⊢ P hG.goose_localGS -∗ threadTok ={⊤}=∗
        WP e @ Stuckness.NotStuck; ⊤ {{ _v, True }} ∗
        ∀ L' : GooseLocalGS GF, crashed (hC := hG.goose_localGS.goose_crashGS) -∗
          extsCrashStart hG.goose_localGS L' -∗
          ownGoState (hG := L'.goose_go_stateGS) ∅ -∗ £ 1 ={⊤}=∗ P L')
    {n : Nat} {κs : List Observation} {t2 : List Expr} {σ2 : BcfgState} {b : Bool}
    (Hsteps : BoundedCrashNsteps e T n ([e], (((σ, g), ⟨N - 1, T - 2⟩) : BcfgState)) κs
      (t2, σ2) b) :
    φinv σ2.1.2.globalWorld := by
  -- the credits: one for each step and one for each crash
  obtain ⟨c, Hpres⟩ :=
    goose_crash_preservation (GF := GF) e T σ.goState.goLctx (fun _ => True) Hsteps
  apply pure_soundness (PROP := IProp GF)
  apply laterN_soundness (n := n + 1)
  rw [(laterN_succ_right _).to_eq]
  refine Entails.trans ?_ (laterN_mono _ except0_into_later)
  apply fupd_finally_soundness .hasLC (n + c) ⊤
  iintro %Hinv Hf
  -- the crash frame of a generation is its guarantee that `P` holds after its crash
  let Ψ : HeapGS .hasLC GF → IProp GF := fun hG =>
    iprop(∀ L' : GooseLocalGS GF, crashed (hC := hG.goose_localGS.goose_crashGS) -∗
      extsCrashStart hG.goose_localGS L' -∗
      ownGoState (hG := L'.goose_go_stateGS) ∅ -∗ £ 1 ={⊤}=∗ @P hG.goose_globalGS L')
  imod goose_init (Hinv := Hinv) N T hN hT σ g κs Hinitg Hinit
    (fun (hG : HeapGS .hasLC GF) => iprop(
      ⌜receiptBound GF = N ∧ threadBound GF = T ∧
        hG.goose_localGS.goose_go_local_context = σ.goState.goLctx⌝ ∗
      WP e @ Stuckness.NotStuck; ⊤ {{ v, ⌜(fun _ : val => True) v⌝ }} ∗ Ψ hG ∗
      (∀ g', extsGlobalCtx (GF := GF) g' ={⊤,∅}=∗ ⌜φinv g'⌝)))
    (@fun hG HinvEq HN HT Hlctx => by
      subst HinvEq
      iintro Hg Hl Hgs Htok
      imod Hstart (hG := hG) HN HT Hlctx $$ Hg Hl Hgs with ⟨HP, Hφ⟩
      imod Hwp (hG := hG) HN HT Hlctx $$ HP Htok with ⟨Hwp, HΨ⟩
      imodintro
      iframe HΨ Hφ
      isplitr
      · ipureintro; exact ⟨HN, HT, Hlctx⟩
      iapply wp_wand $$ Hwp
      iintro %v _
      ipureintro; trivial)
    with ⟨%hG, %HinvEq, Hσ, %⟨HN, HT, Hlctx⟩, Hwp, HΨ, Hφ⟩
  obtain ⟨⟨Ginv, Gall, Gproph, Gext, Grcpt⟩, L⟩ := hG
  cases HinvEq
  let G : GooseGlobalGS .hasLC GF := ⟨Ginv, Gall, Gproph, Gext, Grcpt⟩
  have Hboot : ∀ (L L' : GooseLocalGS GF),
      @ThreadGS.threadBound GF L'.goose_threadGS = T →
      L'.goose_go_local_context = σ.goState.goLctx →
      ⊢ Ψ ⟨G, L⟩ -∗ crashed (hC := L.goose_crashGS) -∗ extsCrashStart L L' -∗
        ownGoState (hG := L'.goose_go_stateGS) ∅ -∗ threadTok (hT := L'.goose_threadGS) -∗
        £ 1 ={⊤}=∗ WP e @ Stuckness.NotStuck; ⊤ {{ v, ⌜(fun _ : val => True) v⌝ }} ∗
          Ψ ⟨G, L'⟩ := by
    intro L L' HT' Hlctx'
    iintro HΨ Hcr Hcs Hgs Htok Hc
    imod HΨ $$ %L' Hcr Hcs Hgs Hc with HP
    imod Hwp (hG := ⟨G, L'⟩) HN HT' Hlctx' $$ HP Htok with ⟨Hwp, HΨ⟩
    imodintro
    iframe HΨ
    iapply wp_wand $$ Hwp
    iintro %v _
    ipureintro; trivial
  have Hpres := @Hpres G (fun L => Ψ ⟨G, L⟩) Hboot L [] 0 HT Hlctx
  rw [List.append_nil] at Hpres
  imod Hpres $$ Hσ Hf [Hwp] HΨ with H
  · simp only [gooseWptp, forkPosts, List.replicate_zero]
    iapply BigSepL2.bigSepL2_singleton.2
    iexact Hwp
  iapply step_fupdN_fupd_finally
  iapply step_fupdN_wand $$ H
  iintro >⟨%L', %k', Hσ, -⟩
  unfold gooseBstateInterp gooseStateInterp
  icases Hσ with ⟨⟨-, -, -, -, Hg, -⟩, -, -, -⟩
  imod Hφ $$ Hg with %Hfinal
  imodintro
  ipureintro; exact Hfinal

/-- Invariance for executions with crashes. `e` is the boot program: it runs at the start and
again after every crash. `P L` is what a run with the local ghost state `L` starts from. If

* `Hstart`: at the first start, `P` holds, and `φinv` can be read off the interpretation of any
  shared state of the extensions;
* `Hwp`: every run proves `e` from `P` and guarantees `P` for the run after its crash;

then `φinv` holds of the shared state at the end of every execution with crashes of `e`. -/
theorem goose_crash_invariance [hPre : GooseGpreS GF] (N T : Nat)
    (e : Expr) (σ : state) (g : GlobalState) (φinv : ExtsGlobalState exts → Prop)
    (Hinitg : extsInitgP g.globalWorld) (Hinit : extsInitP σ.world g.globalWorld)
    (P : ∀ [GooseGlobalGS .hasLC GF], GooseLocalGS GF → IProp GF)
    (Hstart : ∀ [hG : HeapGS .hasLC GF],
      receiptBound GF = N →
      threadBound GF = T →
      hG.goose_localGS.goose_go_local_context = σ.goState.goLctx →
      ⊢ extsGlobalStart (GF := GF) g.globalWorld -∗
        extsLocalStart (GF := GF) σ.world -∗
        ownGoState σ.goState.packageState ={⊤}=∗
        P hG.goose_localGS ∗ (∀ g', extsGlobalCtx (GF := GF) g' ={⊤,∅}=∗ ⌜φinv g'⌝))
    (Hwp : ∀ [hG : HeapGS .hasLC GF],
      receiptBound GF = N →
      threadBound GF = T →
      hG.goose_localGS.goose_go_local_context = σ.goState.goLctx →
      ⊢ P hG.goose_localGS -∗ threadTok ={⊤}=∗
        WP e @ Stuckness.NotStuck; ⊤ {{ _v, True }} ∗
        ∀ L' : GooseLocalGS GF, crashed (hC := hG.goose_localGS.goose_crashGS) -∗
          extsCrashStart hG.goose_localGS L' -∗
          ownGoState (hG := L'.goose_go_stateGS) ∅ -∗ £ 1 ={⊤}=∗ P L')
    {n : Nat} {κs : List Observation} {t2 : List Expr} {σ2 : CfgState} {b : Bool}
    (Hsteps : RealCrashNsteps e n ([e], ((σ, g) : CfgState)) κs (t2, σ2) b)
    (Hbound : n < N) (Hthreads : σ.threads = 1)
    (Hlive : RealCrashThreadsBelow e T n ([e], ((σ, g) : CfgState))) :
    φinv σ2.2.globalWorld := by
  have hT : 1 < T := by have := Hlive.start; simp only at this; omega
  obtain ⟨c, t, Hb⟩ := bounded_crash_nsteps_of_real Hsteps (N - 1) (by omega) T (T - 2) Hlive
    (by simp only; omega)
  exact goose_crash_invariance_blang (σ2 := (σ2, ⟨c, t⟩)) N T (by omega) hT e σ g φinv Hinitg
    Hinit P Hstart Hwp Hb

end crash

end Wandler
