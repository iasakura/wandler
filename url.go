package wandler

// The helpers in this file read what a client encoded in a request. Wandler/Http/Url.lean says what
// their results are.

// Header returns the value of the first header field of r with this name, in upper or lower case, and
// how many there are. If there is none it returns "".
func (r *Request) Header(name string) (string, uint64) {
	return lookup(r.Fields, lowerCase(name))
}

// PathSegments returns the parts of r's path between the slashes, decoded: "a b" and "c" for the
// target "/a%20b/c?x=1", and for a request that a program makes itself with the target
// "http://host/a%20b/c". The last one is empty if the path ends in a slash.
//
// The path is cut before it is decoded, so "%2F" is a slash inside a segment, and never separates two.
// A segment may have any bytes, also "..", which has no special meaning.
//
// It returns false if the target is not a path or an http URL, or has a "#", or if the path has a "%"
// without two hexadecimal digits after it. The answer to such a request should be a 400.
func (r *Request) PathSegments() ([]string, bool) {
	path, _, ok := splitTarget(r.Target)
	if !ok {
		return nil, false
	}
	return decodePath(path)
}

// A Param is a name with its value.
type Param struct {
	Name  string
	Value string
}

// Query returns the parameters after the "?" in the target of r, decoded, in their order. It returns
// false for the same targets as PathSegments, except that the "%" that matter are those of the query.
func (r *Request) Query() ([]Param, bool) {
	_, query, ok := splitTarget(r.Target)
	if !ok {
		return nil, false
	}
	return decodeForm(query)
}

// Form returns the parameters in the body of r, decoded, in their order. It returns false if the body
// is not a form, which a Content-Type of application/x-www-form-urlencoded says, or if it has a "%"
// without two hexadecimal digits after it.
func (r *Request) Form() ([]Param, bool) {
	contentType, count := lookup(r.Fields, "content-type")
	if count != 1 || !isFormType(contentType) {
		return nil, false
	}
	return decodeForm(r.Body)
}

// Lookup returns the value of the first of params with this name, and how many there are. If there is
// none it returns "". A client may send a name twice, and another program may take the last value where
// this one takes the first: where that matters, accept a count of 1 only.
func Lookup(params []Param, name string) (string, uint64) {
	value := ""
	count := uint64(0)
	for _, p := range params {
		if p.Name == name {
			if count == 0 {
				value = p.Value
			}
			count++
		}
	}
	return value, count
}

// splitTarget returns the path and the query in target, both still encoded.
func splitTarget(target string) (path string, query string, ok bool) {
	_, _, hasFragment := cutByte(target, '#')
	if hasFragment {
		return "", "", false
	}
	resource, ok := cutAuthority(target)
	if !ok {
		return "", "", false
	}
	path, query, hasQuery := cutByte(resource, '?')
	if !hasQuery {
		path = resource
		query = ""
	}
	if path == "" {
		path = "/"
	}
	return path, query, true
}

// cutAuthority returns target if it is a path, and what follows the host and the port if it is an
// http or https URL.
func cutAuthority(target string) (string, bool) {
	if target != "" && target[0] == '/' {
		return target, true
	}
	authority, rest, ok := cutURL(target)
	return rest, ok && authority != ""
}

// cutURL cuts an http or https URL after its host and port: it returns them, and the path and the query.
// It returns false for another string.
func cutURL(url string) (string, string, bool) {
	rest, ok := cutPrefixLower(url, "http://")
	if !ok {
		rest, ok = cutPrefixLower(url, "https://")
	}
	if !ok {
		return "", "", false
	}
	n := uint64(len(rest))
	i := uint64(0)
	for i < n && rest[i] != '/' && rest[i] != '?' {
		i++
	}
	return rest[:i], rest[i:], true
}

// isHTTPScheme says whether s is the scheme of a URL that this server serves. The case of the letters
// does not matter.
func isHTTPScheme(s string) bool {
	return equalLower(s, "http") || equalLower(s, "https")
}

// hasHost says whether s is a host with or without a port. An empty host is none: a server must refuse
// a URL with one (RFC 9110, section 4.2.1).
func hasHost(s string) bool {
	return s != "" && s[0] != ':' && isHostPort(s)
}

// cutPrefixLower returns what follows prefix in s, if s in lower case starts with prefix.
func cutPrefixLower(s string, prefix string) (string, bool) {
	n := uint64(len(prefix))
	if uint64(len(s)) < n || !equalLower(s[:n], prefix) {
		return "", false
	}
	return s[n:], true
}

// decodePath returns the decoded segments of path, which starts with a slash.
func decodePath(path string) ([]string, bool) {
	var segments []string
	rest := path[1:]
	for {
		segment, after, more := cutByte(rest, '/')
		if !more {
			segment = rest
		}
		decoded, ok := percentDecode(segment, false)
		if !ok {
			return nil, false
		}
		segments = append(segments, decoded)
		if !more {
			return segments, true
		}
		rest = after
	}
}

// decodeForm returns the parameters in s, which has the form a=1&b=2.
func decodeForm(s string) ([]Param, bool) {
	var params []Param
	rest := s
	for {
		pair, after, more := cutByte(rest, '&')
		if !more {
			pair = rest
		}
		if pair != "" {
			p, ok := decodeParam(pair)
			if !ok {
				return nil, false
			}
			params = append(params, p)
		}
		if !more {
			return params, true
		}
		rest = after
	}
}

func decodeParam(pair string) (Param, bool) {
	name, value, hasValue := cutByte(pair, '=')
	if !hasValue {
		name = pair
		value = ""
	}
	name, ok := percentDecode(name, true)
	if !ok {
		return Param{}, false
	}
	value, ok = percentDecode(value, true)
	if !ok {
		return Param{}, false
	}
	return Param{Name: name, Value: value}, true
}

// percentDecode replaces each "%XX" in s by the byte that it stands for, and each "+" by a space if
// plusIsSpace. It returns false if a "%" does not have two hexadecimal digits after it.
func percentDecode(s string, plusIsSpace bool) (string, bool) {
	n := uint64(len(s))
	decoded := make([]byte, 0, n)
	i := uint64(0)
	for i < n {
		b := s[i]
		i++
		if b == '%' {
			if n-i < 2 {
				return "", false
			}
			high, okHigh := hexDigit(s[i])
			low, okLow := hexDigit(s[i+1])
			if !okHigh || !okLow {
				return "", false
			}
			b = high*16 + low
			i += 2
		} else if plusIsSpace && b == '+' {
			b = ' '
		}
		decoded = append(decoded, b)
	}
	return string(decoded), true
}

// PercentEncode returns s with "%XX" in the place of each byte that is not a letter, a digit, "-", ".", "_" or
// "~". So a program can put any s into the target of a request to another server (Ask), as one segment of the
// path, or as a name or a value in the query. Servers decode it, and get s. But they may take the segments "."
// and ".." for steps in the path, encoded or not (RFC 3986, section 6.2.2).
func PercentEncode(s string) string {
	n := uint64(len(s))
	encoded := make([]byte, 0, n)
	for i := uint64(0); i < n; i++ {
		b := s[i]
		if isUnreserved(b) {
			encoded = append(encoded, b)
		} else {
			encoded = append(encoded, '%', upperHexDigit(b/16), upperHexDigit(b%16))
		}
	}
	return string(encoded)
}

func upperHexDigit(n byte) byte {
	if n < 10 {
		return '0' + n
	}
	return 'A' + (n - 10)
}

// hexDigit returns the value of a hexadecimal digit.
func hexDigit(b byte) (byte, bool) {
	if '0' <= b && b <= '9' {
		return b - '0', true
	}
	if 'A' <= b && b <= 'F' {
		return b - 'A' + 10, true
	}
	if 'a' <= b && b <= 'f' {
		return b - 'a' + 10, true
	}
	return 0, false
}

// isFormType says whether contentType is that of a form, whatever its parameters are.
func isFormType(contentType string) bool {
	mediaType, _, hasParams := cutByte(contentType, ';')
	if !hasParams {
		mediaType = contentType
	}
	return equalLower(trim(mediaType), "application/x-www-form-urlencoded")
}

// lowerCase returns s in lower case.
func lowerCase(s string) string {
	n := uint64(len(s))
	lower := make([]byte, 0, n)
	for i := uint64(0); i < n; i++ {
		lower = append(lower, toLower(s[i]))
	}
	return string(lower)
}
