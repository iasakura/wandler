package wandler

// FormatUint writes n in decimal.
func FormatUint(n uint64) string {
	return decimal(n)
}

// ParseUint reads a number from s, which must be one or more decimal digits and nothing else. It
// returns false if s is something else, or if the number is more than limit.
func ParseUint(s string, limit uint64) (uint64, bool) {
	if s == "" || !isDigits(s) {
		return 0, false
	}
	return parseLength(s, limit)
}
