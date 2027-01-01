/-
Reasoning principles for the settings of a process.

`nodeSettings GF` is the table of settings of the node that a proof is about. It is the same in
every run of the node. `Get(name)` returns `nodeSettings GF name`. A proof about a program that
depends on its settings is told what holds of `nodeSettings GF` by the theorem that it is for
(`App.adequacy_service`, `Wandler/Service/Adequacy.lean`).
-/
module

public import Perennial.GooseLang.Lifting
public import Perennial.GooseLang.CrashAdequacy
public import Perennial.Golang.Defn.PostLang
public import Wandler.Settings.Impl

@[expose] public section

noncomputable section

namespace Wandler

open Perennial Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

/-- What a run of a node knows of its settings: the table. -/
structure SettingsGS where
  settings : Settings

/-- A run knows its settings, from its start. -/
instance settings_interp : ExtInterp settingsExt where
  LocalGS _ := SettingsGS
  GlobalGS _ := Unit
  localCtx hL settings := iprop(⌜hL.settings = settings⌝)
  globalCtx _ _ := iprop(True)
  PreG _ := Unit
  initgP _ := True
  initP _ _ := True
  globalStart _ _ := iprop(True)
  localStart hL settings := iprop(⌜hL.settings = settings⌝)
  global_init _ _ _ _ := by
    iapply bupd_intro
    iexists ()
    isplitl [] <;> itrivial
  local_init _ _ settings _ _ := by
    iapply bupd_intro
    iexists (⟨settings⟩ : SettingsGS)
    isplitl [] <;> (ipureintro; rfl)

instance settings_init_compat : ExtInitCompat settingsExt where
  initgP_of_init _ _ := trivial
  initP_of_init _ _ _ := trivial

theorem settings_local_crash (GF : BundledGFunctors) (hL : SettingsGS) (settings : Settings) :
    ⊢@{IProp GF} iprop(⌜hL.settings = settings⌝) ==∗
      ∃ hL' : SettingsGS, iprop(⌜hL'.settings = settings⌝) ∗
        iprop(⌜hL'.settings = hL.settings⌝) := by
  iintro %known
  imodintro
  iexists (⟨settings⟩ : SettingsGS)
  isplit
  · ipureintro; rfl
  · ipureintro; exact known.symm

/-- After a crash the node has the settings that it had. -/
instance settings_crash_interp : ExtCrashInterp settingsExt where
  crashStart hL hL' := iprop(⌜hL'.settings = hL.settings⌝)
  local_crash GF _ hL settings settings' crashed := by
    obtain rfl : settings' = settings := crashed
    exact settings_local_crash GF hL settings'

section lifting
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt settingsExt] [GoGlobalContext]
  [go.IntoValInj GoString]
variable {hlc : HasLC} {GF : BundledGFunctors} [G : GooseGlobalGS hlc GF] [L : GooseLocalGS GF]
variable {s : Stuckness} {E : CoPset}

variable (GF) in
/-- The settings of the node that the proof is about. -/
abbrev nodeSettings : Settings := (extLocalGS (GF := GF) settingsExt).settings

omit [GoGlobalContext] [go.IntoValInj GoString] in
theorem settings_local_ctx_eq (settings : Settings) :
    ExtInterp.localCtx (E := settingsExt) (GF := GF) (extLocalGS settingsExt) settings ⊣⊢
      ⌜nodeSettings GF = settings⌝ := .rfl

/-- `Get(name)` returns the value of `name` in the settings of the node. -/
theorem wp_settingsGet (name : GoString) (Φ : val → IProp GF) :
    Φ #(nodeSettings GF name)
    ⊢ WP (ExternalOp settingsExt.name "Get" (Val #name)) @ s; E {{ Φ }} := by
  iintro HΦ
  iapply wp_extStep "Get" #name Φ (by simp)
  iintro %σ %settings %g Hheap Hl Hg
  icases (settings_local_ctx_eq settings).mp $$ Hl with %known
  subst known
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplitr
  · ipureintro
    exact ⟨_, σ, _, g, rfl, rfl, rfl, name, rfl, rfl⟩
  inext
  iintro %e' %σ' %settings' %g' %Hst _
  obtain ⟨rfl, rfl, rfl, name', Hname, rfl⟩ := Hst
  obtain rfl := go.intoVal_inj (V := GoString) Hname
  imod Hclose
  imodintro
  iframe Hheap Hg
  isplitr
  · iapply (settings_local_ctx_eq _).mpr
    ipureintro; rfl
  iapply wp_value'
  iexact HΦ

end lifting

end Wandler
