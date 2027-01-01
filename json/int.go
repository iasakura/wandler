package json

// formatInt writes n in decimal.
func formatInt(n int64) string {
	if n < 0 {
		return "-" + formatUint(-uint64(n))
	}
	return formatUint(uint64(n))
}

func formatUint(n uint64) string {
	s := ""
	for n >= 10 {
		s = string([]byte{'0' + byte(n%10)}) + s
		n = n / 10
	}
	return string([]byte{'0' + byte(n)}) + s
}

// parseInt reads the integer s, a number of JSON. It returns false if s has a fraction or an exponent,
// or does not fit.
func parseInt(s string) (int64, bool) {
	if s != "" && s[0] == '-' {
		n, ok := parseUint(s[1:])
		return -int64(n), ok && n <= 1<<63
	}
	n, ok := parseUint(s)
	return int64(n), ok && n < 1<<63
}

// parseUint reads decimal digits. It returns false if s has another character, or does not fit.
func parseUint(s string) (uint64, bool) {
	n := uint64(0)
	for i := uint64(0); i < uint64(len(s)); i++ {
		if !isDigit(s[i]) {
			return 0, false
		}
		digit := uint64(s[i] - '0')
		if n > (1<<64-1-digit)/10 {
			return 0, false
		}
		n = n*10 + digit
	}
	return n, true
}
