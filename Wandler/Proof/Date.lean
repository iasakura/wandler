/-
The Go functions of `date.go` compute the Lean ones (`Wandler/Http/Date.lean`).
-/
module

public import Wandler.Http.DateFacts
public import Wandler.Proof.Render

@[expose] public section

noncomputable section

namespace Perennial

open Wandler Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.wandler.Assumptions]

namespace github_com.iasakura.wandler

attribute [local irreducible] dayAfter

omit [GooseSemantics] [GooseInterp] in
/-- The slice `names[first : last]`, which is the name with the number `n` in `names`. -/
theorem name_slice {names : GoString} {first last : w64} {n : Nat} {e : Expr}
    (hfirst : uint.nat first = 3 * n) (hlast : uint.nat last = 3 * n + 3)
    (h : 3 * n + 3 ≤ names.length) (few : names.length < 100) :
    (if 0 ≤ sint.Z first ∧ sint.Z first ≤ sint.Z last ∧ sint.Z last ≤ (names.length : Int) then
      Val #((names.drop (sint.nat first)).take (sint.nat last - sint.nat first)) else e) =
      Val #((names.drop (3 * n)).take 3) := by
  have h1 : sint.Z first = (uint.nat first : Int) :=
    BitVec.toInt_eq_toNat_of_lt (show 2 * uint.nat first < 2 ^ 64 by omega)
  have h2 : sint.Z last = (uint.nat last : Int) :=
    BitVec.toInt_eq_toNat_of_lt (show 2 * uint.nat last < 2 ^ 64 by omega)
  have h3 : sint.nat first = 3 * n := by rw [← hfirst]; exact congrArg Int.toNat h1
  have h4 : sint.nat last = 3 * n + 3 := by rw [← hlast]; exact congrArg Int.toNat h2
  rw [ite_eq_left (by omega), h3, h4, Nat.add_sub_cancel_left]

theorem wp_unixTime :
    {{ (True : IProp GF) }} (App (Val (@! unixTime)) (Val #()))
    {{ (now : w64), RET #now; (True : IProp GF) }} := by
  wp_start
  wp_apply wp_ArbitraryInt as %now
  iapply HΦ

theorem wp_isLeap (year : w64) :
    {{ (True : IProp GF) }} (App (Val (@! isLeap)) (Val #year))
    {{ RET #(Wandler.isLeap (uint.nat year)); (True : IProp GF) }} := by
  wp_start
  wp_auto
  rw [show Wandler.isLeap (uint.nat year) = Bool.and (decide (year % W64 4 = W64 0))
    (Bool.or (!decide (year % W64 100 = W64 0)) (decide (year % W64 400 = W64 0))) from
    isLeap_word year]
  cases decide (year % W64 4 = W64 0) with
  | false => wp_auto; iapply HΦ; ipureintro; trivial
  | true =>
  wp_auto
  cases decide (year % W64 100 = W64 0) with
  | false =>
    wp_auto; simp only [Bool.not_false, Bool.true_or, Bool.and_true]
    iapply HΦ; ipureintro; trivial
  | true =>
    wp_auto; simp only [Bool.not_true, Bool.false_or, Bool.true_and]
    iapply HΦ; ipureintro; trivial

theorem wp_daysInYear (year : w64) :
    {{ (True : IProp GF) }} (App (Val (@! daysInYear)) (Val #year))
    {{ RET #(W64 (Wandler.daysInYear (uint.nat year) : Int)); (True : IProp GF) }} := by
  wp_start
  wp_auto
  wp_apply wp_isLeap
  unfold Wandler.daysInYear
  cases Wandler.isLeap (uint.nat year) with
  | true => rw [ite_eq_left rfl]; wp_auto; iapply HΦ; ipureintro; trivial
  | false => rw [ite_eq_right (by decide)]; wp_auto; iapply HΦ; ipureintro; trivial

theorem wp_daysInMonth (year month : w64) :
    {{ (True : IProp GF) }} (App (App (Val (@! daysInMonth)) (Val #year)) (Val #month))
    {{ RET #(W64 (Wandler.daysInMonth (uint.nat year) (uint.nat month) : Int));
        (True : IProp GF) }} := by
  wp_start
  wp_auto
  by_cases h2 : uint.nat month = 2
  · rw [decide_true_of (by word)]
    wp_auto
    wp_apply wp_isLeap
    rw [Wandler.daysInMonth, ite_eq_left h2]
    cases Wandler.isLeap (uint.nat year) with
    | true => rw [ite_eq_left rfl]; wp_auto; iapply HΦ; ipureintro; trivial
    | false => rw [ite_eq_right (by decide)]; wp_auto; iapply HΦ; ipureintro; trivial
  rw [decide_false_of (by word)]
  wp_auto
  by_cases h4 : uint.nat month = 4
  · rw [decide_true_of (by word)]
    wp_auto
    rw [show Wandler.daysInMonth _ _ = 30 by simp [Wandler.daysInMonth, h4]]
    iapply HΦ; ipureintro; trivial
  rw [decide_false_of (by word)]
  wp_auto
  by_cases h6 : uint.nat month = 6
  · rw [decide_true_of (by word)]
    wp_auto
    rw [show Wandler.daysInMonth _ _ = 30 by simp [Wandler.daysInMonth, h6]]
    iapply HΦ; ipureintro; trivial
  rw [decide_false_of (by word)]
  wp_auto
  by_cases h9 : uint.nat month = 9
  · rw [decide_true_of (by word)]
    wp_auto
    rw [show Wandler.daysInMonth _ _ = 30 by simp [Wandler.daysInMonth, h9]]
    iapply HΦ; ipureintro; trivial
  rw [decide_false_of (by word)]
  wp_auto
  by_cases h11 : uint.nat month = 11
  · rw [decide_true_of (by word)]
    wp_auto
    rw [show Wandler.daysInMonth _ _ = 30 by simp [Wandler.daysInMonth, h11]]
    iapply HΦ; ipureintro; trivial
  rw [decide_false_of (by word)]
  wp_auto
  rw [show Wandler.daysInMonth _ _ = 31 by simp [Wandler.daysInMonth, h2, h4, h6, h9, h11]]
  iapply HΦ; ipureintro; trivial

theorem wp_twoDigits (n : w64) :
    {{ (True : IProp GF) }} (App (Val (@! twoDigits)) (Val #n))
    {{ RET #(Wandler.twoDigits (uint.nat n)); (True : IProp GF) }} := by
  wp_start
  wp_auto
  unfold Wandler.twoDigits
  by_cases low : uint.nat n < 10
  · rw [decide_true_of (by word), ite_eq_left low, show ascii "0" = go!"0" by decide]
    wp_auto
    wp_apply wp_decimal
    iapply HΦ; ipureintro; trivial
  · rw [decide_false_of (by word), ite_eq_right low, List.nil_append]
    wp_auto
    wp_apply wp_decimal
    iapply HΦ; ipureintro; trivial

theorem wp_dayName (n : w64) (hn : uint.nat n < 7) :
    {{ (True : IProp GF) }} (App (Val (@! dayName)) (Val #n))
    {{ RET #(dayNames.getD (uint.nat n) []); (True : IProp GF) }} := by
  wp_start
  wp_auto
  have from3 : uint.nat (W64 3 * n) = 3 * uint.nat n := three_mul (Nat.lt_trans hn (by decide))
  rw [name_slice (names := go!"ThuFriSatSunMonTueWed") from3 (by word) (show _ ≤ 21 by omega)
    (show 21 < 100 by decide),
    show (go!"ThuFriSatSunMonTueWed" : GoString) = ascii "ThuFriSatSunMonTueWed" by decide,
    dayName_eq hn]
  wp_auto
  iapply HΦ; ipureintro; trivial

theorem wp_monthName (month : w64) (low : 1 ≤ uint.nat month) (high : uint.nat month ≤ 12) :
    {{ (True : IProp GF) }} (App (Val (@! monthName)) (Val #month))
    {{ RET #(monthNames.getD (uint.nat month - 1) []); (True : IProp GF) }} := by
  wp_start
  wp_auto
  have before : uint.nat (month - W64 1) = uint.nat month - 1 := by word
  have from3 : uint.nat (W64 3 * (month - W64 1)) = 3 * (uint.nat month - 1) := by
    rw [← before]; exact three_mul (Nat.lt_of_le_of_lt (Nat.le_of_eq before) (by omega))
  have to3 : uint.nat (W64 3 * month) = 3 * (uint.nat month - 1) + 3 := by
    have : uint.nat (W64 3 * month) = 3 * uint.nat month :=
      three_mul (Nat.lt_of_le_of_lt high (by decide))
    omega
  rw [name_slice (names := go!"JanFebMarAprMayJunJulAugSepOctNovDec") from3 to3
    (show _ ≤ 36 by omega) (show 36 < 100 by decide),
    show (go!"JanFebMarAprMayJunJulAugSepOctNovDec" : GoString) =
      ascii "JanFebMarAprMayJunJulAugSepOctNovDec" by decide, monthName_eq (by omega)]
  wp_auto
  iapply HΦ; ipureintro; trivial

theorem wp_httpDate (now : w64) (clock : uint.nat now < Wandler.endOfDates) :
    {{ (True : IProp GF) }} (App (Val (@! httpDate)) (Val #now))
    {{ RET #(Wandler.httpDate (uint.nat now)); (True : IProp GF) }} := by
  wp_start
  wp_auto
  have hyear := year_lt clock
  generalize hdays : uint.nat now / 86400 = days at hyear
  have few : days < 2932897 := by unfold Wandler.endOfDates at clock; omega
  rw [show now / W64 86400 = W64 (days : Int) by word]
  -- `day` days after the start of `year`
  ihave HI : (∃ day year : Nat,
      "day" ∷ day_ptr ↦ W64 (day : Int) ∗ "year" ∷ year_ptr ↦ W64 (year : Int) ∗
      "%Hyear" ∷ ⌜day ≤ days ∧ dayAfter (days - day) = ⟨year, 1, 1⟩⌝ : IProp GF) $$ [day year]
  · iexists days, 1970
    iframe
    ipureintro
    rw [Nat.sub_self, dayAfter_zero]
    exact ⟨Nat.le_refl _, rfl⟩
  wp_for HI
  obtain ⟨hday, hstart⟩ := Hyear
  have hyears : year < 10000 := by
    have := dayAfter_year_le (days - day) day
    rw [Nat.sub_add_cancel hday, hstart] at this
    exact Nat.lt_of_le_of_lt this hyear
  have hlen : Wandler.daysInYear year ≤ 366 := by unfold Wandler.daysInYear; split <;> omega
  wp_apply wp_daysInYear
  rw [show uint.nat (W64 (year : Int)) = year by word]
  by_cases more : Wandler.daysInYear year ≤ day
  · rw [decide_true_of (P := uint.Z (W64 (Wandler.daysInYear year : Int)) ≤ uint.Z (W64 (day : Int)))
      (by word), loop_true]
    wp_auto
    wp_apply wp_daysInYear
    rw [show uint.nat (W64 (year : Int)) = year by word]
    wp_for_post
    iframe
    iexists day - Wandler.daysInYear year, year + 1
    rw [show W64 (day : Int) - W64 (Wandler.daysInYear year : Int) =
      W64 ((day - Wandler.daysInYear year : Nat) : Int) by word,
      show W64 (year : Int) + W64 1 = W64 ((year + 1 : Nat) : Int) by word]
    iframe
    ipureintro
    refine ⟨by omega, ?_⟩
    rw [show days - (day - Wandler.daysInYear year) = days - day + Wandler.daysInYear year by omega]
    exact dayAfter_year hstart
  rw [decide_false_of (P := uint.Z (W64 (Wandler.daysInYear year : Int)) ≤ uint.Z (W64 (day : Int)))
    (by word), loop_false]
  wp_auto
  have inYear : (dayAfter days).year = year := by
    have := year_of_lt hstart (k := day) (by omega)
    rwa [Nat.sub_add_cancel hday] at this
  -- `day` days after the start of `month`
  ihave HI : (∃ day month : Nat,
      "day" ∷ day_ptr ↦ W64 (day : Int) ∗ "month" ∷ month_ptr ↦ W64 (month : Int) ∗
      "%Hmonth" ∷ ⌜day ≤ days ∧ dayAfter (days - day) = ⟨year, month, 1⟩⌝ : IProp GF) $$ [day month]
  · iexists day, 1
    iframe
    ipureintro
    exact ⟨hday, hstart⟩
  clear hstart more hday
  wp_for HI
  obtain ⟨hday, hstart⟩ := Hmonth
  obtain ⟨-, hlow, hhigh, -, -⟩ := dayAfter_valid (days - day)
  rw [hstart] at hlow hhigh
  simp only at hlow hhigh
  have hlen : Wandler.daysInMonth year month ≤ 31 := by
    unfold Wandler.daysInMonth; repeat' split
    all_goals omega
  wp_apply wp_daysInMonth
  rw [show uint.nat (W64 (year : Int)) = year by word, show uint.nat (W64 (month : Int)) = month by word]
  by_cases more : Wandler.daysInMonth year month ≤ day
  · rw [decide_true_of (P := uint.Z (W64 (Wandler.daysInMonth year month : Int)) ≤
      uint.Z (W64 (day : Int))) (by word), loop_true]
    wp_auto
    wp_apply wp_daysInMonth
    rw [show uint.nat (W64 (year : Int)) = year by word,
      show uint.nat (W64 (month : Int)) = month by word]
    have next := dayAfter_month hstart
    have notLast : month < 12 := by
      -- otherwise the next year would have begun
      refine Classical.byContradiction fun last => ?_
      rw [ite_eq_right last] at next
      have := dayAfter_year_le (days - day + Wandler.daysInMonth year month)
        (day - Wandler.daysInMonth year month)
      rw [next, show days - day + Wandler.daysInMonth year month +
        (day - Wandler.daysInMonth year month) = days by omega, inYear] at this
      simp only at this
      omega
    wp_for_post
    iframe
    iexists day - Wandler.daysInMonth year month, month + 1
    rw [show W64 (day : Int) - W64 (Wandler.daysInMonth year month : Int) =
      W64 ((day - Wandler.daysInMonth year month : Nat) : Int) by word,
      show W64 (month : Int) + W64 1 = W64 ((month + 1 : Nat) : Int) by word]
    iframe
    ipureintro
    refine ⟨by omega, ?_⟩
    rw [show days - (day - Wandler.daysInMonth year month) =
      days - day + Wandler.daysInMonth year month by omega, next, ite_eq_left notLast]
  rw [decide_false_of (P := uint.Z (W64 (Wandler.daysInMonth year month : Int)) ≤
    uint.Z (W64 (day : Int))) (by word), loop_false]
  wp_auto
  have hdate : dayAfter days = ⟨year, month, day + 1⟩ := by
    have := dayAfter_add hstart (k := day) (by omega)
    rwa [Nat.sub_add_cancel hday] at this
  wp_apply wp_dayName _ (by word)
  wp_apply wp_twoDigits
  wp_apply wp_monthName _ (by word) (by word)
  wp_apply wp_decimal
  wp_apply wp_twoDigits
  wp_apply wp_twoDigits
  wp_apply wp_twoDigits
  have same : Wandler.httpDate (uint.nat now) =
      dayNames.getD (uint.nat (W64 (days : Int) % W64 7)) [] ++ go!", " ++
        Wandler.twoDigits (uint.nat (W64 (day : Int) + W64 1)) ++ go!" " ++
        monthNames.getD (uint.nat (W64 (month : Int)) - 1) [] ++ go!" " ++
        Bytes.ofNat (uint.nat (W64 (year : Int))) ++ go!" " ++
        Wandler.twoDigits (uint.nat (now / W64 3600 % W64 24)) ++ go!":" ++
        Wandler.twoDigits (uint.nat (now / W64 60 % W64 60)) ++ go!":" ++
        Wandler.twoDigits (uint.nat (now % W64 60)) ++ go!" GMT" := by
    rw [show uint.nat (W64 (days : Int) % W64 7) = days % 7 by word,
      show uint.nat (W64 (day : Int) + W64 1) = day + 1 by word,
      show uint.nat (W64 (month : Int)) = month by word,
      show uint.nat (W64 (year : Int)) = year by word,
      show uint.nat (now / W64 3600 % W64 24) = uint.nat now / 3600 % 24 by word,
      show uint.nat (now / W64 60 % W64 60) = uint.nat now / 60 % 60 by word,
      show uint.nat (now % W64 60) = uint.nat now % 60 by word,
      Wandler.httpDate]
    simp only [hdays, hdate]
    rfl
  rw [← same]
  iapply HΦ; ipureintro; trivial

theorem wp_FormatDate (seconds : w64) :
    {{ (True : IProp GF) }} (App (Val (@! FormatDate)) (Val #seconds))
    {{ RET #(Wandler.dateText (uint.nat seconds)); (True : IProp GF) }} := by
  wp_start
  wp_auto
  unfold Wandler.dateText
  by_cases isDate : uint.nat seconds < Wandler.endOfDates
  · rw [decide_false_of (by unfold Wandler.endOfDates at isDate; word), ite_eq_left isDate]
    wp_auto
    wp_apply wp_httpDate _ isDate
    iapply HΦ; ipureintro; trivial
  · rw [decide_true_of (by unfold Wandler.endOfDates at isDate; word), ite_eq_right isDate]
    wp_auto
    iapply HΦ; ipureintro; trivial

theorem wp_dateLine (now : w64) :
    {{ (True : IProp GF) }} (App (Val (@! dateLine)) (Val #now))
    {{ RET #(Wandler.dateLine (uint.nat now)); (True : IProp GF) }} := by
  wp_start
  wp_auto
  unfold Wandler.dateLine
  by_cases clock : uint.nat now < Wandler.endOfDates
  · rw [decide_false_of (by unfold Wandler.endOfDates at clock; word), ite_eq_left clock,
      show ascii "\r\nDate: " = go!"\r\nDate: " by decide]
    wp_auto
    wp_apply wp_httpDate _ clock
    iapply HΦ; ipureintro; trivial
  · rw [decide_true_of (by unfold Wandler.endOfDates at clock; word), ite_eq_right clock]
    wp_auto
    iapply HΦ; ipureintro; trivial

/-- The cache of the last line that was sent. -/
def ownDateCache (p : Loc) : IProp GF :=
  iprop(∃ (now : w64) (line : GoString), p ↦ dateCache.mk now line ∗
    ⌜line = [] ∨ line = Wandler.dateLine (uint.nat now)⌝)

/-- The line is that for `now`, also when it was not written now. -/
theorem wp_dateCache_at (p : Loc) (now : w64) :
    {{ (ownDateCache p : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType dateCache.ty @!! go!"at")) (Val #now))
    {{ RET #(Wandler.dateLine (uint.nat now)); ownDateCache p }} := by
  wp_start as Hp
  iunfold ownDateCache at Hp
  icases Hp with ⟨%last, %line, Hp, %Hline⟩
  wp_auto
  by_cases empty : line = []
  · rw [decide_true_of empty]
    wp_auto
    wp_apply wp_dateLine
    iapply HΦ
    unfold ownDateCache
    iexists now, _
    iframe
    ipureintro; exact .inr rfl
  rw [decide_false_of empty]
  wp_auto
  by_cases same : last = now
  · rw [decide_true_of same]
    wp_auto
    obtain rfl := same
    obtain rfl := Hline.resolve_left empty
    iapply HΦ
    unfold ownDateCache
    iexists last, _
    iframe
    ipureintro; exact .inr rfl
  · rw [decide_false_of same]
    wp_auto
    wp_apply wp_dateLine
    iapply HΦ
    unfold ownDateCache
    iexists now, _
    iframe
    ipureintro; exact .inr rfl

end github_com.iasakura.wandler

end proof

end Perennial
