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
  sorry

end crash

end Wandler
