package wandler

// This file checks the addresses that a host in brackets may have: an IPv6 address, or one of a
// later version (RFC 3986, section 3.2.2).

// isIPv6 says whether s is an IPv6 address: 128 bits, of which one "::" may stand for 16 or more
// that are zero.
func isIPv6(s string) bool {
	left, right, found := cutColons(s)
	if !found {
		n, ok := countH16(s, true)
		return ok && n == 8
	}
	a, ok := countPart(left, false)
	if !ok {
		return false
	}
	b, ok := countPart(right, true)
	return ok && a+b <= 7
}

// cutColons cuts s around the first "::".
func cutColons(s string) (string, string, bool) {
	n := uint64(len(s))
	for i := uint64(0); i < n; i++ {
		if s[i] == ':' && n-i >= 2 && s[i+1] == ':' {
			return s[:i], s[i+2:], true
		}
	}
	return "", "", false
}

// countPart is countH16 for a part of an address that may be empty.
func countPart(s string, dotted bool) (uint64, bool) {
	if s == "" {
		return 0, true
	}
	return countH16(s, dotted)
}

// countH16 returns how many times 16 bits s has: one or more numbers of 16 bits in hexadecimal,
// with colons between them. If dotted is true, the last may be an IPv4 address, which has 32
// bits. The result is false if s is not of this form.
func countH16(s string, dotted bool) (uint64, bool) {
	n := uint64(0)
	rest := s
	for {
		first, after, found := cutByte(rest, ':')
		if !found {
			if isH16(rest) {
				return n + 1, true
			}
			if dotted && isIPv4(rest) {
				return n + 2, true
			}
			return 0, false
		}
		if !isH16(first) {
			return 0, false
		}
		n++
		rest = after
	}
}

// isH16 says whether s is a number of 16 bits in hexadecimal.
func isH16(s string) bool {
	return s != "" && uint64(len(s)) <= 4 && isHexDigits(s)
}

func isHexDigits(s string) bool {
	for i := uint64(0); i < uint64(len(s)); i++ {
		if !isHex(s[i]) {
			return false
		}
	}
	return true
}

// isIPv4 says whether s is an IPv4 address: four numbers up to 255, with dots between them.
func isIPv4(s string) bool {
	rest := s
	for i := uint64(0); i < 3; i++ {
		octet, after, found := cutByte(rest, '.')
		if !found || !isDecOctet(octet) {
			return false
		}
		rest = after
	}
	return isDecOctet(rest)
}

// isDecOctet says whether s is a number up to 255, without leading zeros.
func isDecOctet(s string) bool {
	n := uint64(len(s))
	if n == 0 || n > 3 || !isDigits(s) {
		return false
	}
	if n == 1 {
		return true
	}
	if n == 2 {
		return s[0] != '0'
	}
	return s[0] == '1' || s[0] == '2' && (s[1] < '5' || s[1] == '5' && s[2] <= '5')
}

// isIPvFuture says whether s is an address of a later version: "v", the version in hexadecimal, a
// dot and the address.
func isIPvFuture(s string) bool {
	if s == "" || toLower(s[0]) != 'v' {
		return false
	}
	version, address, found := cutByte(s[1:], '.')
	return found && version != "" && isHexDigits(version) &&
		address != "" && !hasByte(address, '%') && isEncoded(address, ":")
}
