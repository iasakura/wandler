package wandler

import "time"

// unixTime returns the seconds from the start of 1970 to now, by the computer's clock. It is not
// translated: in the model it returns any number, so nothing is proved about whether the clock is
// right.
func unixTime() uint64 {
	return uint64(time.Now().Unix())
}

// A dateCache keeps the last line that a connection has sent for Date, so that the connection
// writes a date at most once a second.
type dateCache struct {
	now  uint64
	line string // "", or dateLine(now)
}

// at returns dateLine(now).
func (d *dateCache) at(now uint64) string {
	if d.line == "" || d.now != now {
		d.now = now
		d.line = dateLine(now)
	}
	return d.line
}

// endOfDates is the start of the year 10000, in seconds since the start of 1970. A date has four
// digits for the year.
const endOfDates uint64 = 253402300800

// dateLine is the line of Date in a response at the time now, in seconds since the start of 1970,
// after the line before it. It is "" from the year 10000 on, and so for a clock that shows a time
// before 1970, which unixTime makes a large number: such a clock is no clock, and a server without
// one must not send Date (RFC 9110, section 6.6.1).
func dateLine(now uint64) string {
	if now >= endOfDates {
		return ""
	}
	return "\r\nDate: " + httpDate(now)
}

// FormatDate returns a time, in seconds since the start of 1970, as text: for example
// "Sun, 06 Nov 1994 08:49:37 GMT". From the year 10000 on it returns "".
func FormatDate(seconds uint64) string {
	if seconds >= endOfDates {
		return ""
	}
	return httpDate(seconds)
}

// httpDate writes the time now as, for example, "Sun, 06 Nov 1994 08:49:37 GMT" (IMF-fixdate in
// RFC 9110, section 5.6.7).
func httpDate(now uint64) string {
	days := now / 86400
	// day counts from the start of year, and then from the start of month.
	day := days
	year := uint64(1970)
	for day >= daysInYear(year) {
		day -= daysInYear(year)
		year++
	}
	month := uint64(1)
	for day >= daysInMonth(year, month) {
		day -= daysInMonth(year, month)
		month++
	}
	return dayName(days%7) + ", " + twoDigits(day+1) + " " + monthName(month) + " " + decimal(year) +
		" " + twoDigits(now/3600%24) + ":" + twoDigits(now/60%60) + ":" + twoDigits(now%60) + " GMT"
}

// dayName is the name of the day that is n days after 1 January 1970, a Thursday. n is at most 6.
func dayName(n uint64) string {
	names := "ThuFriSatSunMonTueWed"
	return names[3*n : 3*n+3]
}

// monthName is the name of a month from 1 to 12.
func monthName(month uint64) string {
	names := "JanFebMarAprMayJunJulAugSepOctNovDec"
	return names[3*(month-1) : 3*month]
}

func isLeap(year uint64) bool {
	return year%4 == 0 && (year%100 != 0 || year%400 == 0)
}

func daysInYear(year uint64) uint64 {
	if isLeap(year) {
		return 366
	}
	return 365
}

func daysInMonth(year uint64, month uint64) uint64 {
	if month == 2 {
		if isLeap(year) {
			return 29
		}
		return 28
	}
	if month == 4 || month == 6 || month == 9 || month == 11 {
		return 30
	}
	return 31
}

// twoDigits writes n, which is less than 100, with two digits.
func twoDigits(n uint64) string {
	if n < 10 {
		return "0" + decimal(n)
	}
	return decimal(n)
}
