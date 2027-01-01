package json

// Encode returns v as a JSON text, without white space.
func (v Value) Encode() string {
	return string(appendValue(nil, v))
}

// The functions below append a text to b.

func appendValue(b []byte, v Value) []byte {
	if v.kind == kindString {
		return appendString(b, v.text)
	}
	if v.kind == kindNumber {
		return append(b, v.text...)
	}
	if v.kind == kindArray {
		b = append(b, '[')
		for i, element := range v.parts.elements {
			if i != 0 {
				b = append(b, ',')
			}
			b = appendValue(b, element)
		}
		return append(b, ']')
	}
	if v.kind == kindObject {
		b = append(b, '{')
		for i, member := range v.parts.members {
			if i != 0 {
				b = append(b, ',')
			}
			b = appendString(b, member.Name)
			b = append(b, ':')
			b = appendValue(b, member.Value)
		}
		return append(b, '}')
	}
	if v.kind == kindTrue {
		return append(b, "true"...)
	}
	if v.kind == kindFalse {
		return append(b, "false"...)
	}
	return append(b, "null"...)
}

// appendString writes a string. Only the characters that must be escaped are (RFC 8259, section 7).
func appendString(b []byte, s string) []byte {
	b = append(b, '"')
	n := uint64(len(s))
	start := uint64(0) // s[start:i] is not written yet
	i := uint64(0)
	for i < n {
		character := s[i]
		if ' ' <= character && character < 0x80 && character != '"' && character != '\\' {
			i++
			continue
		}
		size := characterSize(s[i:])
		if size > 1 {
			i += size
			continue
		}
		b = append(b, s[start:i]...)
		if size == 0 {
			b = append(b, `\ufffd`...)
		} else {
			b = appendEscape(b, character)
		}
		i++
		start = i
	}
	b = append(b, s[start:]...)
	return append(b, '"')
}

// appendEscape writes the escape of a quotation mark, a reverse solidus or a control character.
func appendEscape(b []byte, character byte) []byte {
	if character == '"' || character == '\\' {
		return append(b, '\\', character)
	}
	if character == '\n' {
		return append(b, '\\', 'n')
	}
	if character == '\r' {
		return append(b, '\\', 'r')
	}
	if character == '\t' {
		return append(b, '\\', 't')
	}
	return append(b, '\\', 'u', '0', '0', '0'+character/16, lowerHexDigit(character%16))
}

func lowerHexDigit(n byte) byte {
	if n < 10 {
		return '0' + n
	}
	return 'a' + (n - 10)
}
