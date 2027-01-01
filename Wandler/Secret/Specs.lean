/-
Reasoning principles for passwords: `Fits(stored, password)` returns `Secret.fits stored password`.
-/
module

public import Perennial.GooseLang.Lifting
public import Perennial.GooseLang.CrashAdequacy
public import Perennial.Golang.Defn.PostLang
public import Wandler.Secret.Impl

@[expose] public section

noncomputable section

namespace Wandler

open Perennial Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

/-- There is nothing to know of a run. -/
instance secret_interp : ExtInterp secretExt where
  LocalGS _ := Unit
  GlobalGS _ := Unit
  localCtx _ _ := iprop(True)
  globalCtx _ _ := iprop(True)
  PreG _ := Unit
  initgP _ := True
  initP _ _ := True
  globalStart _ _ := iprop(True)
  localStart _ _ := iprop(True)
  global_init _ _ _ _ := by
    iapply bupd_intro
    iexists ()
    isplitl [] <;> itrivial
  local_init _ _ _ _ _ := by
    iapply bupd_intro
    iexists ()
    isplitl [] <;> itrivial

instance secret_init_compat : ExtInitCompat secretExt where
  initgP_of_init _ _ := trivial
  initP_of_init _ _ _ := trivial

instance secret_crash_interp : ExtCrashInterp secretExt where
  crashStart _ _ := iprop(True)
  local_crash _ _ _ _ _ _ := by
    unfold ExtInterp.localCtx secret_interp
    simp only
    iintro -
    imodintro
    iexists ()
    isplitl [] <;> itrivial

section lifting
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt secretExt] [GoGlobalContext]
  [go.IntoValInj GoString]
variable {hlc : HasLC} {GF : BundledGFunctors} [G : GooseGlobalGS hlc GF] [L : GooseLocalGS GF]
variable {s : Stuckness} {E : CoPset}

theorem wp_secretFits (stored password : GoString) (Φ : val → IProp GF) :
    Φ #(Secret.fits stored password)
    ⊢ WP (ExternalOp secretExt.name "Fits" (Val (PairV #stored #password))) @ s; E {{ Φ }} := by
  iintro HΦ
  iapply wp_extStep "Fits" (PairV #stored #password) Φ (by simp)
  iintro %σ %l %g Hheap Hl Hg
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplitr
  · ipureintro
    exact ⟨_, σ, _, g, rfl, rfl, rfl, stored, password, rfl, rfl⟩
  inext
  iintro %e' %σ' %l' %g' %Hst _
  obtain ⟨rfl, rfl, rfl, stored', password', Hargs, rfl⟩ := Hst
  obtain ⟨Hstored, Hpassword⟩ := val.PairV.inj Hargs
  obtain rfl := go.intoVal_inj (V := GoString) Hstored
  obtain rfl := go.intoVal_inj (V := GoString) Hpassword
  imod Hclose
  imodintro
  iframe Hheap Hl Hg
  iapply wp_value'
  iexact HΦ

theorem wp_secretDigest (token : GoString) (Φ : val → IProp GF) :
    Φ #(Secret.digest token)
    ⊢ WP (ExternalOp secretExt.name "Digest" (Val #token)) @ s; E {{ Φ }} := by
  iintro HΦ
  iapply wp_extStep "Digest" #token Φ (by simp)
  iintro %σ %l %g Hheap Hl Hg
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplitr
  · ipureintro
    exact ⟨_, σ, _, g, rfl, rfl, rfl, token, rfl, rfl⟩
  inext
  iintro %e' %σ' %l' %g' %Hst _
  obtain ⟨rfl, rfl, rfl, token', Hargs, rfl⟩ := Hst
  obtain rfl := go.intoVal_inj (V := GoString) Hargs
  imod Hclose
  imodintro
  iframe Hheap Hl Hg
  iapply wp_value'
  iexact HΦ

end lifting

end Wandler
