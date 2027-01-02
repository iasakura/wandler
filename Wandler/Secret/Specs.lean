/-
Reasoning principles for passwords and tokens: what `Fits`, `Hash`, `Digest` and `NewToken` return.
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

theorem wp_secretHash (password : GoString) (Φ : val → IProp GF) :
    (∀ stored : GoString, ⌜Secret.fits stored password = true⌝ -∗ Φ #stored)
    ⊢ WP (ExternalOp secretExt.name "Hash" (Val #password)) @ s; E {{ Φ }} := by
  iintro HΦ
  iapply wp_extStep "Hash" #password Φ (by simp)
  iintro %σ %l %g Hheap Hl Hg
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplitr
  · ipureintro
    obtain ⟨stored, fits⟩ := Secret.exists_fits password
    exact ⟨_, σ, _, g, rfl, rfl, rfl, password, stored, rfl, fits, rfl⟩
  inext
  iintro %e' %σ' %l' %g' %Hst _
  obtain ⟨rfl, rfl, rfl, password', stored, Hargs, fits, rfl⟩ := Hst
  obtain rfl := go.intoVal_inj (V := GoString) Hargs
  imod Hclose
  imodintro
  iframe Hheap Hl Hg
  iapply wp_value'
  iapply HΦ
  ipureintro; exact fits

theorem wp_secretNewToken (Φ : val → IProp GF) :
    (∀ token : GoString, ⌜Secret.IsToken token⌝ -∗ Φ #token)
    ⊢ WP (ExternalOp secretExt.name "NewToken" (Val #())) @ s; E {{ Φ }} := by
  iintro HΦ
  iapply wp_extStep "NewToken" #() Φ (by simp)
  iintro %σ %l %g Hheap Hl Hg
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplitr
  · ipureintro
    exact ⟨_, σ, _, g, rfl, rfl, rfl, List.replicate 26 65, rfl, by unfold Secret.IsToken; decide, rfl⟩
  inext
  iintro %e' %σ' %l' %g' %Hst _
  obtain ⟨rfl, rfl, rfl, token, _, isToken, rfl⟩ := Hst
  imod Hclose
  imodintro
  iframe Hheap Hl Hg
  iapply wp_value'
  iapply HΦ
  ipureintro; exact isToken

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
