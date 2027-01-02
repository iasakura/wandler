/-
The clock of `clock/clock.go`: its specification and proof. That of `Unix` in `clock/date.go`, the
computer's date, is here too (`wp_Unix`): it may be any number at any time. So is that of `Sleep` in
`clock/sleep.go` (`wp_Sleep`): it returns.

`Now` never returns less than an earlier call did, so handlers can follow a model with
`App.withClock`. This holds for every behaviour of the computer's clocks that Perennial's model of
them allows, and its proof rests on the specifications of `time.Now` and `time.Since`, which are
proved from it.

It says nothing of real time: that model lets the monotonic clock stand still. What `Now` returns is
the difference between two readings of the monotonic clock (`ClockNames.Measures`), unless
`time.Now` left the first one out.
-/
module

public import Perennial.Proof.sync.Link
public import Perennial.Proof.time.Link
public import Perennial.Ghost.MonoNat
public import Wandler.App.Clock
public import Wandler.App.Contract
public import Wandler.GeneratedProof.github_com.iasakura.wandler.clock

@[expose] public section

noncomputable section

namespace Wandler

open Perennial

/-- For ghost state. -/
instance timed_countable {Value : Type} [Pos.Countable Value] : Pos.Countable (Timed Value) :=
  .ofInjective (fun timed => Pos.Countable.encode (timed.time, timed.value)) fun s t h => by
    have h := Pos.encode_inj h
    cases s; cases t; cases h; rfl

end Wandler

namespace Perennial

/-! ## The clock -/

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.iasakura.wandler.clock

/-- What is fixed when a clock is made: the name of its ghost state, and the reading of the
machine's monotonic clock from which it measures. There is none if Go's `time.Now` left it out. Go
does so if the computer's date is before 1885 or after 2157; the specification of `New` does not say
whether it did. -/
structure ClockNames where
  last : GName
  started : Option w64

/-- `now` is what has passed on the machine's monotonic clock since the clock was made, when the
machine's clock is at `reading`. Readings are positive on the systems that Go supports. -/
def ClockNames.Measures (γ : ClockNames) (reading now : w64) : Prop :=
  ∀ started : w64, γ.started = some started → 0 < sint.Z started →
    sint.Z now = sint.Z reading - sint.Z started

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.clock.Assumptions]

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.github_com.iasakura.wandler.clock :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.github_com.iasakura.wandler.clock :=
  build_get_is_pkg_init_wf

/-- The clock has reached `time`: from now on `Now` returns at least that. -/
def clockReached (γ : ClockNames) (time : Wandler.Time) : IProp GF := monoNatLbOwn γ.last time

instance clockReached_persistent (γ : ClockNames) (time : Wandler.Time) :
    Persistent (clockReached (GF := GF) γ time) := by
  unfold clockReached; infer_instance

/-- What the clock's lock protects. -/
def clockInv (c : Loc) (γ : ClockNames) : IProp GF :=
  iprop(∃ (last reading : w64),
    "Hlast" ∷ structFieldRef Clock go!"last" c ↦ last ∗
    "Hreached" ∷ monoNatAuthOwn γ.last 1 (sint.nat last) ∗
    "#Hreading" ∷ machineClockLb (L := hG.goose_localGS) reading ∗
    "%Hlast" ∷ ⌜0 ≤ sint.Z last ∧ γ.Measures reading last⌝)

/-- `c` is a clock that `New` made. Any number of goroutines may use it. -/
def isClock (c : Loc) (γ : ClockNames) : IProp GF :=
  iprop(∃ (start : time.Time) (mu : Loc) (lock : internal.sync.LockNames) (startNano : w64),
    "#Hstart" ∷ structFieldRef Clock go!"start" c ↦□ start ∗
    "#Hmu" ∷ structFieldRef Clock go!"mu" c ↦□ mu ∗
    "#Hlock" ∷ sync.isMutex lock mu (clockInv c γ) ∗
    "#HstartNano" ∷ globalAddr time.startNano ↦□ startNano ∗
    "%Hstarted" ∷ ⌜∀ started : w64, γ.started = some started →
      start.hasMono = true ∧ start.ext' = started - startNano⌝)

instance isClock_persistent (c : Loc) (γ : ClockNames) :
    Persistent (isClock (GF := GF) c γ) := by
  unfold isClock named; infer_instance

theorem wp_New :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.clock }}
      (App (Val (@! New)) (Val #()))
    {{ (c : Loc) (γ : ClockNames), RET #c; isClock c γ ∗ clockReached γ 0 }} := by
  wp_start as -
  wp_auto
  iapply wp_fupd
  imod machineClockLb_min (L := hG.goose_localGS) with #Hmin
  wp_apply time.wp_Now _ $$ [$Hmin]
    as %start ⟨%sec, %reading, %startNano, #Hreading, -, #HstartNano, %Hmono, -⟩
  irename «$r0» => Hc
  irename «$v1» => Hmu
  generalize «$r0_ptr» = c at *
  generalize «$v1_ptr» = mu at *
  iStructNamed Hc
  ipersist start
  ipersist mu
  imod mono_nat_own_alloc (GF := GF) (sint.nat (0 : w64)) with ⟨%last, Hlast, #Hreached⟩
  let started : Option w64 := if start.hasMono then some reading else none
  have Hstarted (r : w64) (h : started = some r) : start.hasMono = true ∧ r = reading := by
    cases hm : start.hasMono <;> simp_all [started]
  imod sync.init_Mutex (clockInv c ⟨last, started⟩) ⊤ mu $$ Hmu [last Hlast]
    with ⟨%lock, #Hlock⟩
  · inext
    unfold clockInv
    iexists 0, reading
    iframe # ∗
    ipureintro
    refine ⟨by decide, fun r h _ => ?_⟩
    obtain ⟨-, rfl⟩ := Hstarted r h
    simp
  imodintro
  iapply HΦ $$ %c %(⟨last, started⟩ : ClockNames)
  unfold isClock clockReached
  isplitr
  · iexists start, mu, lock, startNano
    iframe #
    ipureintro
    intro r h
    obtain ⟨hm, rfl⟩ := Hstarted r h
    exact ⟨hm, Hmono hm⟩
  · iapply monoNatLbOwn_le 0 (Nat.zero_le _) $$ Hreached

omit [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics clockExt] [ClockSemOk]
  [HasExt clockExt] go_gctx sem package_sem in
/-- What `time.Since` computes from two readings: their difference. -/
theorem since_eq {reading started startNano : w64} (hs : 0 ≤ sint.Z startNano)
    (hp : 0 < sint.Z started) (h : sint.Z started ≤ sint.Z reading) :
    time.subMonoOf (time.nanoOf reading - startNano) (started - startNano) = reading - started := by
  rw [time.nanoOf, ite_eq_right (by omega), time.subMonoOf, ite_eq_right (by word),
    ite_eq_right (by word)]
  word

/-- `Now` returns a time that is not before any time that the clock has reached. -/
theorem wp_Clock_Now (c : Loc) (γ : ClockNames) (earlier : Wandler.Time) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.clock ∗
        isClock c γ ∗ clockReached γ earlier }}
      (App (Val (c @!! go.GoType.PointerType Clock.ty @!! go!"Now")) (Val #()))
    {{ (now : w64), RET #now; clockReached γ (sint.nat now) ∗
        ⌜0 ≤ sint.Z now ∧ earlier ≤ sint.nat now⌝ ∗
        ∃ reading : w64, machineClockLb (L := hG.goose_localGS) reading ∗
          ⌜γ.Measures reading now⌝ }} := by
  wp_start as ⟨#Hclock, #Hearlier⟩
  unfold isClock clockReached
  iNamed Hclock
  wp_auto
  wp_apply sync.Mutex.wp_Lock $$ [$Hlock] as ⟨Hlocked, Hinv⟩
  unfold clockInv
  iNamed Hinv
  obtain ⟨Hpos, Hmeasures⟩ := Hlast
  icases time.isPkgInit_startNano $$ [] with ⟨%startNano', %first, #HstartNano', -, %Hfirst⟩
  · iPkgInit
  ihave %Hsame := typedPointsto_agree_wand _ _ _ _ _ $$ HstartNano HstartNano'
  subst Hsame
  wp_apply time.wp_Since reading start $$ [$Hreading]
    as %passed ⟨%reading', %startNano', #Hreading', %Hlater, #Hs, %Hpassed⟩
  ihave %Hsame := typedPointsto_agree_wand _ _ _ _ _ $$ HstartNano Hs
  subst Hsame
  have Hnew : γ.Measures reading' passed ∧
      (sint.Z passed ≤ sint.Z last → γ.Measures reading' last) := by
    have Hexact (started : w64) (h : γ.started = some started) (hp : 0 < sint.Z started) :
        sint.Z last ≤ sint.Z passed ∧ sint.Z passed = sint.Z reading' - sint.Z started := by
      have Hold := Hmeasures started h hp
      obtain ⟨hm, ext⟩ := Hstarted started h
      rw [Hpassed hm, ext, since_eq (time.nanoOf_pred_nonneg Hfirst) hp (by omega)]
      word
    refine ⟨fun started h hp => (Hexact started h hp).2, fun hle started h hp => ?_⟩
    have := Hexact started h hp
    omega
  wp_if_destruct
  · imod mono_nat_own_update (sint.nat passed) (by word) $$ Hreached with ⟨Hreached, #Hnow⟩
    ihave %Hlb := monoNatLbOwn_valid _ _ _ _ $$ Hreached Hearlier
    wp_apply sync.Mutex.wp_Unlock $$ [$Hlock $Hlocked Hlast Hreached]
    · inext
      iexists passed, reading'
      iframe # ∗
      ipureintro
      exact ⟨by omega, Hnew.1⟩
    iapply HΦ
    iframe Hnow
    isplitr
    · ipureintro
      exact ⟨by omega, Hlb.2⟩
    iexists reading'
    iframe #
    ipureintro
    exact Hnew.1
  · ihave #Hnow := monoNatLbOwn_get _ _ _ $$ Hreached
    ihave %Hlb := monoNatLbOwn_valid _ _ _ _ $$ Hreached Hearlier
    wp_apply sync.Mutex.wp_Unlock $$ [$Hlock $Hlocked Hlast Hreached]
    · inext
      iexists last, reading'
      iframe # ∗
      ipureintro
      exact ⟨Hpos, Hnew.2 (by omega)⟩
    iapply HΦ
    iframe Hnow
    isplitr
    · ipureintro
      exact ⟨Hpos, Hlb.2⟩
    iexists reading'
    iframe #
    ipureintro
    exact Hnew.2 (by omega)

/-- `Unix` returns any number that fits in an `int64`: nothing is said of the computer's date. -/
theorem wp_Unix :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.clock }}
      (App (Val (@! Unix)) (Val #()))
    {{ (now : w64), RET #now; ⌜uint.nat now < 2 ^ 63⌝ }} := by
  wp_start as -
  wp_auto
  imod machineClockLb_min (L := hG.goose_localGS) with #Hmin
  wp_apply time.wp_Now _ $$ [$Hmin] as %now -
  wp_apply time.Time.wp_Unix as %seconds -
  wp_if_destruct
  · iapply HΦ
    ipureintro; decide
  · iapply HΦ
    ipureintro; word

omit [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] in
/-- `Sleep` returns: nothing is said of when. -/
theorem wp_Sleep (seconds : w64) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.clock }}
      (App (Val (@! Sleep)) (Val #seconds)) {{ RET #(); True }} := by
  wp_start as -
  rw [show longest = #(W64 8589934592) from rfl]
  wp_auto
  wp_if_destruct
  all_goals
    wp_apply time.wp_Sleep
    iapply HΦ; itrivial

/-- Initializing the package. Package time uses package errors, which needs the model of types. -/
theorem wp_initialize' [HasExt reflectExt] (table : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.github_com.iasakura.wandler.clock table) :
    {{ ownInitializing table }}
      (App (Val initialize') (Val #()))
    {{ RET #(); ownInitializing table ∗
        isPkgInit (PROP := IProp GF) pkg_id.github_com.iasakura.wandler.clock }} := by
  wp_start as Hown
  iapply wp_package_init (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  wp_apply time.wp_initialize' _ Hinit.2.2.1 $$ Hown as ⟨Hown, #Htime⟩
  wp_apply sync.wp_initialize' _ Hinit.2.1 $$ Hown as ⟨Hown, #Hsync⟩
  iframe Hown
  is_pkg_init_finish

end proof

end github_com.iasakura.wandler.clock

end Perennial
