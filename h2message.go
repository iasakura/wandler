package wandler

import "github.com/iasakura/wandler/hpack"

// The messages of HTTP/2 (RFC 9113, section 8). What a request is is defined in
// Wandler/Http/H2/Message.lean, and readH2Request and h2ResponseFields are proved to follow it
// (Wandler/Proof/H2Message.lean).

// readH2Request returns complete and the request that a header section and content are, or the verdict
// that refuses them, as requestReader does for HTTP/1.1. fields and long are what hpack.Decoder.Decode
// returns for the header section with the limit MaxHead.
//
// The time is proportional to the size of the fields. The content is not read or copied.
func readH2Request(fields []hpack.Field, long bool, content string, maxBody uint64) (uint64, *Request) {
	if long {
		return headTooLong, nil
	}
	if uint64(len(content)) > maxBody {
		return bodyTooLong, nil
	}
	r, ok := h2Request(fields, content)
	if !ok {
		return malformed, nil
	}
	return complete, r
}

// h2Request returns the request that a header section and content are (section 8.3.1). It returns false
// if they are none, or one that this server does not support: CONNECT, or a request with another scheme
// than http and https, without exactly one host that is not empty, or with more than one Content-Length.
//
// A handler gets the same fields as with HTTP/1.1. So it gets the authority as the field host, in
// place of those that the client sent.
func h2Request(fields []hpack.Field, content string) (*Request, bool) {
	return h2RequestOf(fields, content, uint64(len(content)))
}

// h2RequestOf is h2Request if the whole content has length octets, and content is what has arrived of it.
func h2RequestOf(fields []hpack.Field, content string, length uint64) (*Request, bool) {
	pseudo, regular, ok := cutPseudo(fields)
	if !ok {
		return nil, false
	}
	method, hasMethod := pseudoValue(pseudo, ":method")
	scheme, hasScheme := pseudoValue(pseudo, ":scheme")
	path, hasPath := pseudoValue(pseudo, ":path")
	if !hasMethod || !hasScheme || !hasPath {
		return nil, false
	}
	// There are no others but the authority, and none is there twice.
	authority, hasAuthority := pseudoValue(pseudo, ":authority")
	count := uint64(3)
	if hasAuthority {
		count = 4
	}
	if uint64(len(pseudo)) != count {
		return nil, false
	}
	if !isToken(method) || !isHTTPScheme(scheme) || !isH2Path(method, path) {
		return nil, false
	}
	_, lengths := lookup(regular, "content-length")
	if lengths > 1 || !agreesWithLength(regular, length) {
		return nil, false
	}
	if hasAuthority {
		if !agreesWithHost(regular, authority) {
			return nil, false
		}
		regular = withHost(authority, regular)
	}
	host, hosts := lookup(regular, "host")
	if hosts != 1 || !hasHost(host) {
		return nil, false
	}
	return &Request{
		Method: method,
		Target: path,
		Fields: joinCookies(regular),
		Body:   content,
		Proto:  "HTTP/2.0",
	}, true
}

// h2Head returns the request whose header section has these fields, without its content, which may still
// arrive. Otherwise the verdict refuses it: whatever the content is, it is none, or is longer than maxBody.
// sized says that the client has said the length of the content, and length is that.
func h2Head(fields []hpack.Field, maxBody uint64) (verdict uint64, r *Request, sized bool, length uint64) {
	sized, length, ok := h2Length(fields, maxBody)
	if !ok {
		return bodyTooLong, nil, false, 0
	}
	r, ok = h2RequestOf(fields, "", length)
	if !ok {
		return malformed, nil, false, 0
	}
	return complete, r, sized, length
}

// h2Length reads the first Content-Length of fields, if there is one. It returns false as ok if that is more than
// limit. If it is no number, h2RequestOf refuses the request.
func h2Length(fields []hpack.Field, limit uint64) (sized bool, length uint64, ok bool) {
	for _, f := range fields {
		if equalLower(f.Name, "content-length") {
			if !isDigits(f.Value) {
				return true, 0, true
			}
			n, ok := parseLength(f.Value, limit)
			return true, n, ok
		}
	}
	return false, 0, true
}

// cutPseudo cuts a header section into the pseudo-header fields, whose names begin with a colon, and
// the fields after them. It returns false if one of these is no field of a request.
func cutPseudo(fields []hpack.Field) ([]Field, []Field, bool) {
	var pseudo, regular []Field
	for _, f := range fields {
		if f.Name != "" && f.Name[0] == ':' {
			if uint64(len(regular)) != 0 {
				return nil, nil, false
			}
			pseudo = append(pseudo, Field{Name: f.Name, Value: f.Value})
		} else {
			if !isH2Field(f.Name, f.Value) {
				return nil, nil, false
			}
			regular = append(regular, Field{Name: f.Name, Value: f.Value})
		}
	}
	return pseudo, regular, true
}

// isLowerField says whether HTTP/2 allows a field with this name and value: its name is in lower case
// (section 8.2.1).
func isLowerField(name string, value string) bool {
	return isToken(name) && equalLower(name, name) && isFieldValue(value) && trim(value) == value
}

// isH2Field says whether a request may have this field after the pseudo-header fields: it is not about
// the connection (section 8.2.2).
func isH2Field(name string, value string) bool {
	if !isLowerField(name, value) {
		return false
	}
	if name == "te" {
		return value == "trailers"
	}
	return name != "connection" && name != "proxy-connection" && name != "keep-alive" &&
		name != "transfer-encoding" && name != "upgrade"
}

// pseudoValue returns the first value with this name, and whether there is one.
func pseudoValue(fields []Field, name string) (string, bool) {
	for _, f := range fields {
		if f.Name == name {
			return f.Value, true
		}
	}
	return "", false
}

// isH2Path says whether s is the path of a request with this method: "*" for OPTIONS, or a path with or
// without a query. A request with CONNECT has none.
func isH2Path(method string, s string) bool {
	if method == "OPTIONS" && s == "*" {
		return true
	}
	return method != "CONNECT" && isOriginForm(s)
}

// agreesWithLength says whether each Content-Length is the length of the content (section 8.1.1).
func agreesWithLength(fields []Field, length uint64) bool {
	for _, f := range fields {
		if equalLower(f.Name, "content-length") {
			if f.Value == "" || !isDigits(f.Value) {
				return false
			}
			n, ok := parseLength(f.Value, length)
			if !ok || n != length {
				return false
			}
		}
	}
	return true
}

// agreesWithHost says whether each Host is the authority, without the case of the letters.
func agreesWithHost(fields []Field, authority string) bool {
	expected := lower(authority)
	for _, f := range fields {
		if equalLower(f.Name, "host") && !equalLower(f.Value, expected) {
			return false
		}
	}
	return true
}

// withHost returns fields with the authority as the field host, in place of those that are there.
func withHost(authority string, fields []Field) []Field {
	out := []Field{{Name: "host", Value: authority}}
	for _, f := range fields {
		if !equalLower(f.Name, "host") {
			out = append(out, f)
		}
	}
	return out
}

// joinCookies puts all cookies into the first field of them (section 8.2.3): a client may send them in
// several fields, which HTTP/1.1 does not allow.
func joinCookies(fields []Field) []Field {
	cookies := allCookies(fields)
	var out []Field
	found := false
	for _, f := range fields {
		if f.Name != "cookie" {
			out = append(out, f)
		} else if !found {
			found = true
			out = append(out, Field{Name: "cookie", Value: cookies})
		}
	}
	return out
}

// allCookies is the values of the fields called cookie, with "; " between them.
func allCookies(fields []Field) string {
	var value []byte
	found := false
	for _, f := range fields {
		if f.Name == "cookie" {
			if found {
				value = append(value, "; "...)
			}
			found = true
			value = append(value, f.Value...)
		}
	}
	return string(value)
}

// h2ExpectsContinue says whether the client may wait for 100 Continue before it sends the content of the
// request with these fields, as expectsContinue does for HTTP/1.1.
func h2ExpectsContinue(fields []hpack.Field) bool {
	for _, f := range fields {
		if equalLower(f.Name, "expect") && equalLower(f.Value, "100-continue") {
			return true
		}
	}
	return false
}

// isH2Trailer says whether fields are a trailer section (section 8.1): none of them is a pseudo-header
// field. The server drops them.
func isH2Trailer(fields []hpack.Field) bool {
	for _, f := range fields {
		if !isLowerField(f.Name, f.Value) {
			return false
		}
	}
	return true
}

// h2ResponseFields is the header section of a response (section 8.3.2). length is the length of the
// body that the handler wrote, also if it is not sent, in the response to a HEAD request. If sized is
// false, the section does not say the length. date is the line of Date, as dateLine gives it. The
// fields are the same as those of renderResponse.
func h2ResponseFields(status uint64, fields []Field, length uint64, sized bool, date string) []hpack.Field {
	out := []hpack.Field{{Name: ":status", Value: decimal(status)}}
	if sized && !noBody(status) {
		out = append(out, hpack.Field{Name: "content-length", Value: decimal(length)})
	}
	if date != "" {
		out = append(out, hpack.Field{Name: "date", Value: date[uint64(len("\r\nDate: ")):]})
	}
	for _, f := range fields {
		out = append(out, hpack.Field{Name: lower(f.Name), Value: f.Value})
	}
	_, types := lookup(fields, "content-type")
	if !noBody(status) && types == 0 {
		out = append(out, hpack.Field{Name: "content-type", Value: defaultType})
	}
	return out
}
