package wandler

// Cut cuts s around the first separator, and returns what is before it and after it. It returns false
// if there is none.
func Cut(s string, separator byte) (string, string, bool) {
	return cutByte(s, separator)
}
