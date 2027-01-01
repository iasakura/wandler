/-
Facts about dates, for the proofs: the value of `Date` is one by the grammar of RFC 9110
(`httpDate_imfFixdate`), and where a year and a month begin, which is how the Go code finds the day
(`Wandler/Proof/Date.lean`).
-/
module

public import Wandler.Http.UriAgree
public import Wandler.Http.Render

@[expose] public section

namespace Wandler

/-! ## Where months and years begin -/

def daysInYear (year : Nat) : Nat := if isLeap year then 366 else 365

theorem dayAfter_zero : dayAfter 0 = ⟨1970, 1, 1⟩ := rfl

theorem dayAfter_succ (n : Nat) : dayAfter (n + 1) = (dayAfter n).next := rfl

-- Otherwise Lean counts the days when it compares two numbers.
attribute [local irreducible] dayAfter

theorem dayAfter_add {n : Nat} {year month : Nat} (h : dayAfter n = ⟨year, month, 1⟩) {k : Nat}
    (hk : k < daysInMonth year month) : dayAfter (n + k) = ⟨year, month, k + 1⟩ := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [← Nat.add_assoc, dayAfter_succ, ih (by omega), Day.next, ite_eq_left (by simpa using hk)]

theorem daysInMonth_pos (year month : Nat) : 28 ≤ daysInMonth year month := by
  unfold daysInMonth
  repeat' split
  all_goals omega

/-- The next month begins after the days of the month. -/
theorem dayAfter_month {n : Nat} {year month : Nat} (h : dayAfter n = ⟨year, month, 1⟩) :
    dayAfter (n + daysInMonth year month) =
      if month < 12 then ⟨year, month + 1, 1⟩ else ⟨year + 1, 1, 1⟩ := by
  have hpos := daysInMonth_pos year month
  have := dayAfter_add h (k := daysInMonth year month - 1) (by omega)
  rw [show n + daysInMonth year month = n + (daysInMonth year month - 1) + 1 by omega,
    dayAfter_succ, this, Day.next, ite_eq_right (by simp; omega)]

/-- The next year begins after the days of the year. -/
theorem dayAfter_year {n : Nat} {year : Nat} (h : dayAfter n = ⟨year, 1, 1⟩) :
    dayAfter (n + daysInYear year) = ⟨year + 1, 1, 1⟩ := by
  have month {n m : Nat} (h : dayAfter n = ⟨year, m, 1⟩) (hm : m < 12) :
      dayAfter (n + daysInMonth year m) = ⟨year, m + 1, 1⟩ := by
    rw [dayAfter_month h, ite_eq_left hm]
  have h := month (month (month (month (month (month (month (month (month (month (month h
    (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide))
    (by decide)) (by decide)) (by decide)) (by decide)
  have h := dayAfter_month h
  rw [ite_eq_right (by decide)] at h
  rw [← h, show n + daysInYear year = _ from ?_]
  unfold daysInYear daysInMonth
  cases isLeap year <;> simp <;> omega

/-! ## The dates that have four digits for the year -/

/-- The day on which the year `1970 + k` begins: 365 days for each year before it, one more for every
fourth, one less for every hundredth, and one more for every four hundredth. -/
theorem year_begins (k : Nat) : ∃ n, dayAfter n = ⟨1970 + k, 1, 1⟩ ∧
    n + 719162 + (1969 + k) / 100 = 365 * (1969 + k) + (1969 + k) / 4 + (1969 + k) / 400 := by
  induction k with
  | zero => exact ⟨0, dayAfter_zero, by decide⟩
  | succ k ih =>
    obtain ⟨n, hn, count⟩ := ih
    refine ⟨n + daysInYear (1970 + k), dayAfter_year hn, ?_⟩
    have leap : daysInYear (1970 + k) + (if 100 ∣ 1969 + k + 1 then 1 else 0) =
        365 + (if 4 ∣ 1969 + k + 1 then 1 else 0) + (if 400 ∣ 1969 + k + 1 then 1 else 0) := by
      clear count hn
      unfold daysInYear isLeap
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      by_cases h4 : 4 ∣ 1969 + k + 1 <;> by_cases h100 : 100 ∣ 1969 + k + 1 <;>
        by_cases h400 : 400 ∣ 1969 + k + 1 <;> simp only [h4, h100, h400, ite_true, ite_false] <;>
        split <;> omega
    rw [show 1969 + (k + 1) = 1969 + k + 1 from rfl, Nat.succ_div, Nat.succ_div, Nat.succ_div]
    omega

theorem dayAfter_valid (n : Nat) : 1970 ≤ (dayAfter n).year ∧ 1 ≤ (dayAfter n).month ∧
    (dayAfter n).month ≤ 12 ∧ 1 ≤ (dayAfter n).day ∧ (dayAfter n).day ≤ 31 := by
  have most (year month : Nat) : daysInMonth year month ≤ 31 := by
    unfold daysInMonth
    repeat' split
    all_goals omega
  induction n with
  | zero => rw [dayAfter_zero]; decide
  | succ n ih =>
    have := most (dayAfter n).year (dayAfter n).month
    rw [dayAfter_succ, Day.next]
    split
    · simp only; omega
    · split <;> simp only <;> omega

theorem dayAfter_year_le (n k : Nat) : (dayAfter n).year ≤ (dayAfter (n + k)).year := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    refine Nat.le_trans ih ?_
    rw [← Nat.add_assoc, dayAfter_succ, Day.next]
    split
    · exact Nat.le_refl _
    · split <;> simp only <;> omega

/-- The day before the first day of a year is in the year before. -/
theorem year_before {n year : Nat} (h : dayAfter (n + 1) = ⟨year + 1, 1, 1⟩) :
    (dayAfter n).year = year := by
  have valid := dayAfter_valid n
  rw [dayAfter_succ, Day.next] at h
  split at h
  · simp at h; omega
  · split at h <;> simp at h <;> omega

/-- The days of a year, from its first. -/
theorem year_of_lt {n year k : Nat} (h : dayAfter n = ⟨year, 1, 1⟩) (hk : k < daysInYear year) :
    (dayAfter (n + k)).year = year := by
  have low : (dayAfter n).year ≤ (dayAfter (n + k)).year := dayAfter_year_le n k
  have last : (dayAfter (n + (daysInYear year - 1))).year = year := year_before (by
    rw [show n + (daysInYear year - 1) + 1 = n + daysInYear year by omega, dayAfter_year h])
  have high := dayAfter_year_le (n + k) (daysInYear year - 1 - k)
  rw [show n + k + (daysInYear year - 1 - k) = n + (daysInYear year - 1) by omega, last] at high
  rw [h] at low
  exact Nat.le_antisymm high low

theorem year_lt {now : Nat} (h : now < endOfDates) : (dayAfter (now / 86400)).year < 10000 := by
  obtain ⟨n, begins, count⟩ := year_begins 8030
  obtain rfl : n = 2932896 + 1 := by omega
  have := dayAfter_year_le (now / 86400) (2932896 - now / 86400)
  rw [show now / 86400 + (2932896 - now / 86400) = 2932896 by
    unfold endOfDates at h; omega, year_before begins] at this
  omega

/-! ## The names, as the Go code finds them, and words -/

theorem dayName_eq {n : Nat} (h : n < 7) :
    ((ascii "ThuFriSatSunMonTueWed").drop (3 * n)).take 3 = dayNames.getD n [] := by
  have all : ∀ n : Fin 7, ((ascii "ThuFriSatSunMonTueWed").drop (3 * n)).take 3 =
      dayNames.getD n [] := by decide
  exact all ⟨n, h⟩

theorem monthName_eq {n : Nat} (h : n < 12) :
    ((ascii "JanFebMarAprMayJunJulAugSepOctNovDec").drop (3 * n)).take 3 =
      monthNames.getD n [] := by
  have all : ∀ n : Fin 12, ((ascii "JanFebMarAprMayJunJulAugSepOctNovDec").drop (3 * n)).take 3 =
      monthNames.getD n [] := by decide
  exact all ⟨n, h⟩

theorem three_mul {n : BitVec 64} (h : n.toNat < 100) :
    (BitVec.ofInt 64 3 * n).toNat = 3 * n.toNat := by
  rw [BitVec.toNat_mul, show (BitVec.ofInt 64 3).toNat = 3 from rfl]
  omega

theorem isLeap_word (year : BitVec 64) :
    isLeap year.toNat = (decide (year % 4#64 = 0#64) &&
      (!decide (year % 100#64 = 0#64) || decide (year % 400#64 = 0#64))) := by
  have rem (n : BitVec 64) : decide (year % n = 0#64) = decide (year.toNat % n.toNat = 0) := by
    rw [decide_eq_decide, ← BitVec.toNat_inj, BitVec.toNat_umod]; rfl
  rw [rem, rem, rem, isLeap]
  simp

/-! ## The value of `Date` -/

theorem ofNat_length {n k : Nat} (hk : 0 < k) (low : 10 ^ k ≤ n) (high : n < 10 ^ (k + 1)) :
    (Bytes.ofNat n).length = k + 1 := by
  rw [Bytes.ofNat, List.length_map]
  have a := (Nat.length_toDigits_le_iff (n := n) (k := k + 1) (b := 10) (by decide)
    (by omega)).2 high
  have b := mt (Nat.length_toDigits_le_iff (n := n) (k := k) (b := 10) (by decide)
    (by omega)).1 (by omega)
  omega

open Rule Rfc5234 in
theorem times_digits {n : Nat} {bs : Bytes} (length : bs.length = n)
    (digits : ∀ b ∈ bs, Byte.isDigit b = true) : times n DIGIT bs :=
  (times_byte digit_iff n bs).2 ⟨length, List.all_eq_true.2 digits⟩

open Rule Rfc5234 in
theorem twoDigits_digits {n : Nat} (h : n < 100) : times 2 DIGIT (twoDigits n) := by
  unfold twoDigits
  split
  · next low =>
    have one : (Bytes.ofNat n).length = 1 := by
      have a := (Nat.length_toDigits_le_iff (n := n) (k := 1) (b := 10) (by decide)
        (by omega)).2 (by omega)
      have b := Nat.length_toDigits_pos (b := 10) (n := n)
      rw [Bytes.ofNat, List.length_map]
      omega
    refine times_digits (by rw [List.length_append, one]; rfl) fun b hb => ?_
    rcases List.mem_append.1 hb with hb | hb
    · rw [List.mem_singleton.1 hb]; decide
    · exact Bytes.ofNat_digit hb
  · exact times_digits (ofNat_length (by decide) (by omega) (by omega)) fun b hb =>
      Bytes.ofNat_digit (by simpa using hb)

open Rule Rfc5234 Rfc9110 in
/-- The value of `Date` is an `IMF-fixdate`. -/
theorem httpDate_imfFixdate {now : Nat} (h : now < endOfDates) : imfFixdate (httpDate now) := by
  have mem {names : List Bytes} {n : Nat} (hn : n < names.length) : names.getD n [] ∈ names := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn]
    exact List.getElem_mem hn
  have hday : dayNames.getD (now / 86400 % 7) [] ∈ dayNames :=
    mem (show _ < 7 from Nat.mod_lt _ (by decide))
  obtain ⟨y, m0, m, d0, d⟩ := dayAfter_valid (now / 86400)
  have hyear := year_lt h
  unfold httpDate
  dsimp only
  generalize dayAfter (now / 86400) = date at *
  have hmonth : monthNames.getD (date.month - 1) [] ∈ monthNames :=
    mem (show _ < 12 by omega)
  have cat {a b : Rule} {x y : Bytes} (hx : a x) (hy : b y) : (a ++ b) (x ++ y) :=
    ⟨x, y, rfl, hx, hy⟩
  have space : SP (ascii " ") := ⟨32, by decide, by decide, by decide⟩
  have name : dayName (dayNames.getD (now / 86400 % 7) []) := by
    generalize dayNames.getD _ _ = name at hday
    simp only [dayNames, List.mem_cons, List.not_mem_nil, or_false] at hday
    simp only [dayName, alt_apply, exact]
    rcases hday with h | h | h | h | h | h | h <;> simp only [h, true_or, or_true]
  have month : Rfc9110.month (monthNames.getD (date.month - 1) []) := by
    generalize monthNames.getD _ _ = name at hmonth
    simp only [monthNames, List.mem_cons, List.not_mem_nil, or_false] at hmonth
    simp only [Rfc9110.month, alt_apply, exact]
    rcases hmonth with h | h | h | h | h | h | h | h | h | h | h | h <;>
      simp only [h, true_or, or_true]
  have year : times 4 DIGIT (Bytes.ofNat date.year) :=
    times_digits (ofNat_length (by decide) (by omega) (by omega)) fun _ => Bytes.ofNat_digit
  have date1 : Rfc9110.date1 _ :=
    cat (cat (cat (cat (twoDigits_digits (show date.day < 100 by omega)) space) month) space) year
  have time : timeOfDay _ :=
    cat (cat (cat (cat (twoDigits_digits (show now / 3600 % 24 < 100 by omega))
      (show (":" : Rule) (ascii ":") from rfl))
      (twoDigits_digits (show now / 60 % 60 < 100 by omega)))
      (show (":" : Rule) (ascii ":") from rfl))
      (twoDigits_digits (show now % 60 < 100 by omega))
  have all : imfFixdate _ :=
    cat (cat (cat (cat (cat (cat (cat name (show ("," : Rule) (ascii ",") from rfl)) space) date1)
      space) time) space) (show exact "GMT" (ascii "GMT") from rfl)
  rw [show ascii ", " = ascii "," ++ ascii " " by decide,
    show ascii " GMT" = ascii " " ++ ascii "GMT" by decide]
  simpa only [List.append_assoc] using all

end Wandler
