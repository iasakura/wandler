/-
A property of the state that several nodes share, which holds at every moment of every execution
of the nodes, with crashes.

Perennial's `goose_dist_crash_adequacy` says of an execution of several nodes that no thread of any
node goes wrong. `goose_dist_crash_invariance` says that a property of the extensions' shared state
holds at the end. It has the premises of `goose_dist_crash_adequacy`, and one more: at the start,
before the nodes get their parts, the proof gives a way to read the property off the interpretation
of the shared state. `goose_crash_invariance` (`Wandler/App/CrashInvariance.lean`) is the same for
one node.
-/
module

public import Perennial.GooseLang.DistAdequacy

@[expose] public section

noncomputable section

namespace Wandler

open Perennial Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

section dist
variable [GooseExts] [GooseInterp] [GooseSemantics] [GoGlobalContext] [GooseCrashInterp]
variable {GF : BundledGFunctors}

attribute [local instance] GSet.lawfulSet

/- Under the global ghost state alone, the invariants of the fancy updates are its own. -/
set_option warn.classDefReducibility false in
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- `goose_dist_crash_invariance`, for the bounded semantics. -/
theorem goose_dist_crash_invariance_blang [hPre : GooseGpreS GF] (N T : Nat) (hN : 0 < N)
    (hT : 1 < T) (es : List (Expr × state)) (g : GlobalState)
    (φinv : ExtsGlobalState exts → Prop)
    (Hinitg : extsInitgP g.globalWorld)
    (Hinit : ∀ n, n ∈ es → extsInitP n.2.world g.globalWorld)
    (P : ∀ [GooseGlobalGS .hasLC GF], Nat → GooseLocalGS GF → IProp GF)
    (Hstart : ∀ [GooseGlobalGS .hasLC GF],
      receiptBound GF = N →
      ⊢ extsGlobalStart (GF := GF) g.globalWorld ={⊤}=∗
        ([∗list] i ↦ n ∈ es, nodeStart T n.2 (P i)) ∗
        (∀ g', extsGlobalCtx (GF := GF) g' ={⊤,∅}=∗ ⌜φinv g'⌝))
    (Hwp : ∀ [hG : HeapGS .hasLC GF],
      receiptBound GF = N →
      threadBound GF = T →
      ∀ (i : Nat) (e : Expr) (σ : state), es[i]? = some (e, σ) →
      hG.goose_localGS.goose_go_local_context = σ.goState.goLctx →
      ⊢ P i hG.goose_localGS -∗ threadTok ={⊤}=∗
        WP e @ Stuckness.NotStuck; ⊤ {{ _v, True }} ∗
        ∀ L' : GooseLocalGS GF, crashed (hC := hG.goose_localGS.goose_crashGS) -∗
          extsCrashStart hG.goose_localGS L' -∗
          ownGoState (hG := L'.goose_go_stateGS) ∅ -∗ £ 1 ={⊤}=∗ P i L')
    {n : Nat} {κs : List Observation} {c : BDistCfg}
    (Hsteps : BDistCrashNsteps (es.map Prod.fst) T n (bdistInit N T es g) κs c) :
    φinv c.global.globalWorld := by
  apply pure_soundness (PROP := IProp GF)
  apply laterN_soundness (n := n + 1)
  rw [(laterN_succ_right _).to_eq]
  refine Entails.trans ?_ (laterN_mono _ except0_into_later)
  apply fupd_finally_soundness .hasLC n ⊤
  iintro %Hinv Hf
  -- the global ghost state
  imod ProphMap.init (H := GMap proph_id) (V := val) κs g.usedProphId with ⟨%hProph, Hp⟩
  imod Exts.global_init exts _ hPre.goosePreGExts g.globalWorld Hinitg with ⟨%hFG, Hgctx, Hgstart⟩
  letI := hPre.goosePreGAllG
  imod receipt_init N hN with ⟨%γR, %γL, HR⟩
  let G : GooseGlobalGS .hasLC GF :=
    ⟨Hinv, hPre.goosePreGAllG, hProph, hFG, ⟨γR, γL, N, hN⟩⟩
  -- what every run of a node owes: its program, and `P` for the run after its crash
  have Hboot : BootWp (G := G) T es (fun _ _ => True) P := by
    intro L i e σ Hes HT Hlctx
    iintro HP Htok
    imod (@Hwp ⟨G, L⟩ rfl HT i e σ Hes Hlctx) $$ HP Htok with ⟨Hwp, HΨ⟩
    imodintro
    isplitl [Hwp]
    · simp only [gooseWptp]
      iapply BigSepL2.bigSepL2_singleton.2
      iapply wp_wand $$ Hwp
      iintro %v _
      ipureintro; trivial
    unfold crashFrame
    ileft
    iexists e, σ
    iframe HΨ
    ipureintro
    exact ⟨Hes, HT, Hlctx⟩
  -- the start: what the nodes share, and the first run of every node
  imod (@Hstart G rfl) $$ Hgstart with ⟨Hnodes, Hφ⟩
  imod goose_nodes_init_gen (G := G) T hT g es (fun _ _ => True) Hinit
    (fun i n => nodeStart T n.2 (P i)) (crashFrame T es P) ?_ $$ Hnodes with Hnodes
  · intro i e σ L Hes HT Hlctx
    iintro Hn Hstart Hgs Htok
    unfold nodeStart
    imod Hn $$ %L %HT %Hlctx Hstart Hgs with HP
    iapply Hboot L i e σ Hes HT Hlctx $$ HP Htok
  -- the execution
  have Hpres := dist_crash_preservation (G := G) T es (fun _ _ => True) P Hboot Hsteps []
  rw [List.append_nil] at Hpres
  imod Hpres $$ [Hp Hgctx HR Hnodes] Hf with H
  · unfold distInv bdistInit globalInterp
    iframe
  iapply step_fupdN_fupd_finally
  iapply step_fupdN_wand $$ H
  iintro >H
  unfold distInv globalInterp
  icases H with ⟨⟨Hg, -, -⟩, -⟩
  imod Hφ $$ Hg with %Hfinal
  imodintro
  ipureintro; exact Hfinal

/-- Invariance for executions of several nodes, with crashes. Node `i` has the boot program
`es[i].1`, which it runs from the local state `es[i].2` at the start and again after each of its
crashes. All nodes share the global state `g`. `P i L` is what a run of node `i` with the local
ghost state `L` starts from. If

* `Hstart`: at the start, from what the extensions give for the shared state, the proof gives the
  first `P i` of every node, and a way to read `φinv` off the interpretation of any shared state
  of the extensions;
* `Hwp`: every run of every node `i` proves its program from `P i` and guarantees `P i` for the
  run after its crash;

then `φinv` holds of the shared state at the end of every execution of the nodes, in which any of
them may crash and start again at any time. -/
theorem goose_dist_crash_invariance [hPre : GooseGpreS GF] (N T : Nat)
    (es : List (Expr × state)) (g : GlobalState) (φinv : ExtsGlobalState exts → Prop)
    (Hinitg : extsInitgP g.globalWorld)
    (Hinit : ∀ n, n ∈ es → extsInitP n.2.world g.globalWorld)
    (P : ∀ [GooseGlobalGS .hasLC GF], Nat → GooseLocalGS GF → IProp GF)
    (Hstart : ∀ [GooseGlobalGS .hasLC GF],
      receiptBound GF = N →
      ⊢ extsGlobalStart (GF := GF) g.globalWorld ={⊤}=∗
        ([∗list] i ↦ n ∈ es, nodeStart T n.2 (P i)) ∗
        (∀ g', extsGlobalCtx (GF := GF) g' ={⊤,∅}=∗ ⌜φinv g'⌝))
    (Hwp : ∀ [hG : HeapGS .hasLC GF],
      receiptBound GF = N →
      threadBound GF = T →
      ∀ (i : Nat) (e : Expr) (σ : state), es[i]? = some (e, σ) →
      hG.goose_localGS.goose_go_local_context = σ.goState.goLctx →
      ⊢ P i hG.goose_localGS -∗ threadTok ={⊤}=∗
        WP e @ Stuckness.NotStuck; ⊤ {{ _v, True }} ∗
        ∀ L' : GooseLocalGS GF, crashed (hC := hG.goose_localGS.goose_crashGS) -∗
          extsCrashStart hG.goose_localGS L' -∗
          ownGoState (hG := L'.goose_go_stateGS) ∅ -∗ £ 1 ={⊤}=∗ P i L')
    (n : Nat) (κs : List Observation) (c : DistCfg)
    (Hsteps : DistCrashNsteps (es.map Prod.fst) n (distInit es g) κs c)
    (Hbound : n < N) (Hthreads : ∀ n, n ∈ es → n.2.threads = 1)
    (Hlive : DistCrashThreadsBelow (es.map Prod.fst) T n (distInit es g)) :
    φinv c.global.globalWorld := by
  -- with no node the bound `T` says nothing, and any bound above 1 does
  obtain ⟨T', hT, Hstart', Hwp', Hlive'⟩ : ∃ T', 1 < T' ∧
      (∀ [GooseGlobalGS .hasLC GF], receiptBound GF = N →
        ⊢ extsGlobalStart (GF := GF) g.globalWorld ={⊤}=∗
          ([∗list] i ↦ n ∈ es, nodeStart T' n.2 (P i)) ∗
          (∀ g', extsGlobalCtx (GF := GF) g' ={⊤,∅}=∗ ⌜φinv g'⌝)) ∧
      (∀ [hG : HeapGS .hasLC GF], receiptBound GF = N → threadBound GF = T' →
        ∀ (i : Nat) (e : Expr) (σ : state), es[i]? = some (e, σ) →
        hG.goose_localGS.goose_go_local_context = σ.goState.goLctx →
        ⊢ P i hG.goose_localGS -∗ threadTok ={⊤}=∗
          WP e @ Stuckness.NotStuck; ⊤ {{ _v, True }} ∗
          ∀ L' : GooseLocalGS GF, crashed (hC := hG.goose_localGS.goose_crashGS) -∗
            extsCrashStart hG.goose_localGS L' -∗
            ownGoState (hG := L'.goose_go_stateGS) ∅ -∗ £ 1 ={⊤}=∗ P i L') ∧
      DistCrashThreadsBelow (es.map Prod.fst) T' n (distInit es g) := by
    cases es with
    | nil =>
      refine ⟨2, by omega, fun {G} HN => ?_, fun {hG} _ _ i e σ h => by simp at h, ?_⟩
      · iintro Hg
        imod (@Hstart G HN) $$ Hg with ⟨-, Hφ⟩
        imodintro
        iframe Hφ
        iapply BigSepL.bigSepL_nil.2
        iempintro
      · intro k κs' c' _ h i tp σ hi
        have := (List.getElem?_eq_some_iff.mp hi).1
        rw [h.length] at this
        simp [distInit] at this
    | cons first rest =>
      refine ⟨T, ?_, Hstart, Hwp, Hlive⟩
      have := Hlive.start (i := 0) (tp := [first.1]) (σ := first.2) (by simp [distInit])
      rw [Hthreads first (by simp)] at this
      exact this
  obtain ⟨bc, Hb, He⟩ := bdist_crash_nsteps_of_real Hsteps T' Hlive'
    (bdistInit N T' es g) (bdistInit_erase N T' es g)
    (by simp only [bdistInit]; omega) (bdistInit_fuelOk Hthreads)
  subst He
  exact goose_dist_crash_invariance_blang N T' (by omega) hT es g φinv Hinitg Hinit P Hstart' Hwp'
    Hb

end dist

end Wandler
