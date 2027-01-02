/-
Dates as HTTP writes them (RFC 9110, 5.6.7), such as `Sun, 06 Nov 1994 08:49:37 GMT`.

A time is a number of seconds since the start of 1970 in UTC, as the clock of a computer gives it.
It has no leap seconds: every day has 86400.
-/
module

public import Wandler.Http.Rfc9110

@[expose] public section

namespace Wandler

/-! ## Days -/

/-- A day of the calendar. Months and days count from 1. -/
structure Day where
  year : Nat
  month : Nat
  day : Nat
deriving Repr, DecidableEq

/-- Every fourth year is a leap year. Of the years that end a century, only every fourth is. -/
def isLeap (year : Nat) : Bool := year % 4 = 0 && (year % 100 ≠ 0 || year % 400 = 0)

def daysInMonth (year month : Nat) : Nat :=
  if month = 2 then if isLeap year then 29 else 28
  else if month = 4 || month = 6 || month = 9 || month = 11 then 30
  else 31

/-- The day after `d`. -/
def Day.next (d : Day) : Day :=
  if d.day < daysInMonth d.year d.month then { d with day := d.day + 1 }
  else if d.month < 12 then ⟨d.year, d.month + 1, 1⟩
  else ⟨d.year + 1, 1, 1⟩

/-- The day that is `days` days after 1 January 1970. -/
def dayAfter (days : Nat) : Day := Nat.repeat Day.next days ⟨1970, 1, 1⟩

/-! ## Dates -/

/-- The names of the days of the week, from that of 1 January 1970. -/
def dayNames : List Bytes :=
  [ascii "Thu", ascii "Fri", ascii "Sat", ascii "Sun", ascii "Mon", ascii "Tue", ascii "Wed"]

def monthNames : List Bytes :=
  [ascii "Jan", ascii "Feb", ascii "Mar", ascii "Apr", ascii "May", ascii "Jun",
    ascii "Jul", ascii "Aug", ascii "Sep", ascii "Oct", ascii "Nov", ascii "Dec"]

/-- `n` with two digits, if it is less than 100. -/
def twoDigits (n : Nat) : Bytes := (if n < 10 then ascii "0" else []) ++ Bytes.ofNat n

/-- The time `now`, in seconds since the start of 1970, as the value of a field. -/
def httpDate (now : Nat) : Bytes :=
  let days := now / 86400
  let date := dayAfter days
  dayNames.getD (days % 7) [] ++ ascii ", " ++
    twoDigits date.day ++ ascii " " ++ monthNames.getD (date.month - 1) [] ++ ascii " " ++
    Bytes.ofNat date.year ++ ascii " " ++
    twoDigits (now / 3600 % 24) ++ ascii ":" ++ twoDigits (now / 60 % 60) ++ ascii ":" ++
    twoDigits (now % 60) ++ ascii " GMT"

/-- The start of the year 10000, as a time. A date has four digits for the year (RFC 9110, 5.6.7). -/
def endOfDates : Nat := 253402300800

/-- A time as text, for a page: as in the field `Date`. From the year 10000 on it is `[]`. -/
def dateText (seconds : Nat) : Bytes := if seconds < endOfDates then httpDate seconds else []

end Wandler
