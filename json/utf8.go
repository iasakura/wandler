package json

// characterSize returns how many bytes the character at the start of s has in UTF-8 (RFC 3629). It
// returns 0 if there is none, because s is empty or its first bytes are not UTF-8.
func characterSize(s string) uint64 {
	n := uint64(len(s))
	if n == 0 {
		return 0
	}
	b := s[0]
	if b < 0x80 {
		return 1
	}
	if b < 0xC2 || b > 0xF4 {
		return 0
	}
	if b < 0xE0 {
		if n >= 2 && isTail(s[1]) {
			return 2
		}
		return 0
	}
	if n < 3 || !isTail(s[1]) || !isTail(s[2]) {
		return 0
	}
	if b < 0xF0 {
		// Smaller numbers have a shorter form, and U+D800 to U+DFFF are not characters.
		if b == 0xE0 && s[1] < 0xA0 || b == 0xED && s[1] >= 0xA0 {
			return 0
		}
		return 3
	}
	// Smaller numbers have a shorter form, and U+10FFFF is the last character.
	if n < 4 || !isTail(s[3]) || b == 0xF0 && s[1] < 0x90 || b == 0xF4 && s[1] >= 0x90 {
		return 0
	}
	return 4
}

// isTail says whether b is a byte of a character after the first one.
func isTail(b byte) bool {
	return 0x80 <= b && b < 0xC0
}

// appendCharacter appends the character with this number to b, in UTF-8.
func appendCharacter(b []byte, character uint64) []byte {
	if character < 0x80 {
		return append(b, byte(character))
	}
	if character < 0x800 {
		return append(b, 0xC0+byte(character/0x40), tail(character))
	}
	if character < 0x10000 {
		return append(b, 0xE0+byte(character/0x1000), tail(character/0x40), tail(character))
	}
	return append(b, 0xF0+byte(character/0x40000), tail(character/0x1000), tail(character/0x40),
		tail(character))
}

// tail returns the byte with the last six bits of n.
func tail(n uint64) byte {
	return 0x80 + byte(n%0x40)
}
