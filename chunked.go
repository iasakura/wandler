package wandler

// The lines of a chunked body (RFC 9112, section 7.1): cutting them, and the chunk extensions
// after the size of a chunk.

// nextLine returns the first line of s, without its CRLF, and what follows it. The line has at
// most limit bytes, with its CRLF: the verdict is refused for a longer one, and for bytes that can
// only be the start of a longer one.
func nextLine(s string, limit uint64) (uint64, string, string) {
	end := uint64(len(s))
	for i := uint64(0); i+1 < end; i++ {
		if i+2 > limit {
			return refused, "", ""
		}
		if s[i] == '\r' && s[i+1] == '\n' {
			return complete, s[:i], s[i+2:]
		}
	}
	if limit <= end {
		return refused, "", ""
	}
	return needMore, "", ""
}

// isChunkExt says whether s is what may follow the size of a chunk: any number of chunk
// extensions.
func isChunkExt(s string) bool {
	rest := s
	for rest != "" {
		after, ok := skipExtension(rest)
		if !ok {
			return false
		}
		rest = after
	}
	return true
}

// skipExtension returns what follows the chunk extension at the start of s: a semicolon and a
// name, and possibly an equals sign and a value. There may be blanks around the signs. It returns
// false if there is no extension.
func skipExtension(s string) (string, bool) {
	semicolon := skipBlanks(s)
	if semicolon == "" || semicolon[0] != ';' {
		return "", false
	}
	rest, ok := skipToken(skipBlanks(semicolon[1:]))
	if !ok {
		return "", false
	}
	equals := skipBlanks(rest)
	if equals == "" || equals[0] != '=' {
		return rest, true
	}
	value := skipBlanks(equals[1:])
	if value != "" && value[0] == '"' {
		return skipQuoted(value[1:])
	}
	return skipToken(value)
}

// skipBlanks returns s without the spaces and tabs at its start.
func skipBlanks(s string) string {
	end := uint64(len(s))
	i := uint64(0)
	for i < end && isBlank(s[i]) {
		i++
	}
	return s[i:]
}

// skipToken returns what follows the token at the start of s, and false if there is none.
func skipToken(s string) (string, bool) {
	end := uint64(len(s))
	i := uint64(0)
	for i < end && isTokenByte(s[i]) {
		i++
	}
	if i == 0 {
		return "", false
	}
	return s[i:], true
}

// skipQuoted returns what follows a quoted string. s is what follows its first quotation mark. It
// returns false if the string does not end, or has a byte that it may not have.
func skipQuoted(s string) (string, bool) {
	end := uint64(len(s))
	i := uint64(0)
	for i < end {
		if s[i] == '"' {
			return s[i+1:], true
		}
		if s[i] == '\\' {
			i++
			if i == end {
				return "", false
			}
		}
		if !isFieldByte(s[i]) {
			return "", false
		}
		i++
	}
	return "", false
}

// isFieldByte says whether a field value may have the byte b.
func isFieldByte(b byte) bool {
	return b == '\t' || b >= 32 && b != 127
}
