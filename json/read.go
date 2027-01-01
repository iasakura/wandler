package json

// MaxDepth is how deep arrays and objects can be nested in a text that Parse accepts: [[1]] has the
// depth 2.
const MaxDepth uint64 = 128

// Parse returns the value of a JSON text. It returns false if text is not one, by the grammar of
// RFC 8259. It also refuses what the RFC allows and gives no certain meaning, or lets a program limit:
//
//   - an object that has a name twice,
//   - a string with one half of a surrogate pair, such as "\ud800",
//   - arrays and objects that are nested deeper than MaxDepth.
//
// A number has any size and precision: it stays as it is written.
//
// The caller has to limit the length of text, as a server does with the bodies of requests. Time is
// proportional to it. So is the memory that the value takes, which also keeps text itself: for an
// array of zeros about 17 times as much as its text, and for nested empty arrays, [[[]]], 40 times.
// Parse allocates more in between: for the zeros, 84 times as much as the text in all.
func Parse(text string) (Value, bool) {
	v, rest, ok := readValue(skipSpace(text), MaxDepth)
	return v, ok && rest == ""
}

// The functions below read something at the start of s, where there is no white space. They return it,
// and what is after it and after the white space that follows.

// readValue reads a value. Arrays and objects can be nested up to depth in it.
func readValue(s string, depth uint64) (Value, string, bool) {
	if s == "" {
		return Value{}, "", false
	}
	b := s[0]
	if b == '"' {
		text, rest, ok := readString(s[1:])
		return Value{kind: kindString, text: text}, rest, ok
	}
	if b == '{' {
		if depth == 0 {
			return Value{}, "", false
		}
		return readObject(skipSpace(s[1:]), depth-1)
	}
	if b == '[' {
		if depth == 0 {
			return Value{}, "", false
		}
		return readArray(skipSpace(s[1:]), depth-1)
	}
	if b == '-' || isDigit(b) {
		text, rest, ok := readNumber(s)
		return Value{kind: kindNumber, text: text}, rest, ok
	}
	if b == 't' {
		rest, ok := cutPrefix(s, "true")
		return Value{kind: kindTrue}, skipSpace(rest), ok
	}
	if b == 'f' {
		rest, ok := cutPrefix(s, "false")
		return Value{kind: kindFalse}, skipSpace(rest), ok
	}
	rest, ok := cutPrefix(s, "null")
	return Value{}, skipSpace(rest), ok
}

// readArray reads the elements of an array and the bracket after them. Each of them is a value with this
// depth.
func readArray(s string, depth uint64) (Value, string, bool) {
	if startsWith(s, ']') {
		return Array(nil), skipSpace(s[1:]), true
	}
	var elements []Value
	for {
		element, rest, ok := readValue(s, depth)
		if !ok || rest == "" {
			return Value{}, "", false
		}
		elements = append(elements, element)
		s = skipSpace(rest[1:])
		if rest[0] == ']' {
			return Array(elements), s, true
		}
		if rest[0] != ',' {
			return Value{}, "", false
		}
	}
}

// readObject reads the members of an object and the brace after them.
func readObject(s string, depth uint64) (Value, string, bool) {
	if startsWith(s, '}') {
		return Object(nil), skipSpace(s[1:]), true
	}
	var members []Member
	for {
		member, rest, ok := readMember(s, depth)
		if !ok || rest == "" {
			return Value{}, "", false
		}
		members = append(members, member)
		s = skipSpace(rest[1:])
		if rest[0] == '}' {
			return Object(members), s, distinct(members)
		}
		if rest[0] != ',' {
			return Value{}, "", false
		}
	}
}

// readMember reads a name, a colon and a value.
func readMember(s string, depth uint64) (Member, string, bool) {
	if !startsWith(s, '"') {
		return Member{}, "", false
	}
	name, rest, ok := readString(s[1:])
	if !ok || !startsWith(rest, ':') {
		return Member{}, "", false
	}
	value, rest, ok := readValue(skipSpace(rest[1:]), depth)
	return Member{Name: name, Value: value}, rest, ok
}

// distinct says whether the names of members differ. Comparing each name with each other one is fast for
// a few names, and takes too long for many.
func distinct(members []Member) bool {
	n := uint64(len(members))
	if n > 8 {
		return distinctMany(members)
	}
	for i := uint64(0); i < n; i++ {
		m := members[i]
		for j := uint64(0); j < i; j++ {
			other := members[j]
			if m.Name == other.Name {
				return false
			}
		}
	}
	return true
}

// distinctMany is distinct, with a map of the names.
func distinctMany(members []Member) bool {
	seen := make(map[string]bool)
	for _, m := range members {
		if seen[m.Name] {
			return false
		}
		seen[m.Name] = true
	}
	return true
}

// readNumber reads a number, and returns it as it is written.
func readNumber(s string) (string, string, bool) {
	rest := s
	if startsWith(rest, '-') {
		rest = rest[1:]
	}
	rest, ok := skipInt(rest)
	if !ok {
		return "", "", false
	}
	rest, ok = skipFrac(rest)
	if !ok {
		return "", "", false
	}
	rest, ok = skipExp(rest)
	if !ok {
		return "", "", false
	}
	return s[:uint64(len(s))-uint64(len(rest))], skipSpace(rest), true
}

// skipInt returns what is after the integer part of a number: a zero, or digits that do not start with
// one.
func skipInt(s string) (string, bool) {
	if startsWith(s, '0') {
		return s[1:], true
	}
	return skipDigits(s)
}

// skipFrac returns what is after the fraction of a number, if it has one.
func skipFrac(s string) (string, bool) {
	if startsWith(s, '.') {
		return skipDigits(s[1:])
	}
	return s, true
}

// skipExp returns what is after the exponent of a number, if it has one.
func skipExp(s string) (string, bool) {
	if !startsWith(s, 'e') && !startsWith(s, 'E') {
		return s, true
	}
	s = s[1:]
	if startsWith(s, '+') || startsWith(s, '-') {
		s = s[1:]
	}
	return skipDigits(s)
}

// skipDigits returns what is after the digits at the start of s. It returns false if there are none.
func skipDigits(s string) (string, bool) {
	n := uint64(len(s))
	i := uint64(0)
	for i < n && isDigit(s[i]) {
		i++
	}
	return s[i:], i != 0
}

// readString reads the characters of a string and the quotation mark after them. Where the string has no
// escapes, the result is a part of s.
func readString(s string) (string, string, bool) {
	n := uint64(len(s))
	i := uint64(0)
	for i < n {
		b := s[i]
		if b == '"' {
			return s[:i], skipSpace(s[i+1:]), true
		}
		if b == '\\' {
			return readEscaped(s[:i], s[i:])
		}
		if b < ' ' {
			return "", "", false
		}
		if b < 0x80 {
			i++
		} else {
			size := characterSize(s[i:])
			if size == 0 {
				return "", "", false
			}
			i += size
		}
	}
	return "", "", false
}

// readEscaped reads the rest of a string with escapes, whose first characters are start.
func readEscaped(start string, s string) (string, string, bool) {
	text := []byte(start)
	for s != "" {
		b := s[0]
		if b == '"' {
			return string(text), skipSpace(s[1:]), true
		}
		if b == '\\' {
			character, rest, ok := readEscape(s[1:])
			if !ok {
				return "", "", false
			}
			text = appendCharacter(text, character)
			s = rest
		} else {
			size := characterSize(s)
			if b < ' ' || size == 0 {
				return "", "", false
			}
			text = append(text, s[:size]...)
			s = s[size:]
		}
	}
	return "", "", false
}

// readEscape reads an escape without its reverse solidus, or the escapes of a surrogate pair. It returns
// the number of the character, and what is after it.
func readEscape(s string) (uint64, string, bool) {
	if s == "" {
		return 0, "", false
	}
	if s[0] != 'u' {
		character, ok := escapedCharacter(s[0])
		return character, s[1:], ok
	}
	unit, rest, ok := readUnit(s[1:])
	if !ok || unit < 0xD800 || unit > 0xDFFF {
		return unit, rest, ok
	}
	if unit > 0xDBFF || uint64(len(rest)) < 2 || rest[0] != '\\' || rest[1] != 'u' {
		return 0, "", false
	}
	low, rest, ok := readUnit(rest[2:])
	if !ok || low < 0xDC00 || low > 0xDFFF {
		return 0, "", false
	}
	return 0x10000 + (unit-0xD800)*0x400 + (low - 0xDC00), rest, true
}

// escapedCharacter returns the character that a letter after a reverse solidus stands for.
func escapedCharacter(letter byte) (uint64, bool) {
	if letter == '"' || letter == '\\' || letter == '/' {
		return uint64(letter), true
	}
	if letter == 'b' {
		return 0x08, true
	}
	if letter == 'f' {
		return 0x0C, true
	}
	if letter == 'n' {
		return 0x0A, true
	}
	if letter == 'r' {
		return 0x0D, true
	}
	if letter == 't' {
		return 0x09, true
	}
	return 0, false
}

// readUnit reads four hexadecimal digits.
func readUnit(s string) (uint64, string, bool) {
	if uint64(len(s)) < 4 {
		return 0, "", false
	}
	unit := uint64(0)
	for i := uint64(0); i < 4; i++ {
		digit, ok := hexDigit(s[i])
		if !ok {
			return 0, "", false
		}
		unit = unit*16 + digit
	}
	return unit, s[4:], true
}

// hexDigit returns the value of a hexadecimal digit.
func hexDigit(b byte) (uint64, bool) {
	if '0' <= b && b <= '9' {
		return uint64(b - '0'), true
	}
	if 'A' <= b && b <= 'F' {
		return uint64(b-'A') + 10, true
	}
	if 'a' <= b && b <= 'f' {
		return uint64(b-'a') + 10, true
	}
	return 0, false
}

func startsWith(s string, b byte) bool {
	return s != "" && s[0] == b
}

// cutPrefix returns what is after prefix in s. It returns false if s does not start with it.
func cutPrefix(s string, prefix string) (string, bool) {
	n := uint64(len(prefix))
	if uint64(len(s)) < n || s[:n] != prefix {
		return "", false
	}
	return s[n:], true
}

// skipSpace returns s without the white space at its start.
func skipSpace(s string) string {
	for s != "" && isSpace(s[0]) {
		s = s[1:]
	}
	return s
}

func isSpace(b byte) bool {
	return b == ' ' || b == '\n' || b == '\t' || b == '\r'
}

func isDigit(b byte) bool {
	return '0' <= b && b <= '9'
}
