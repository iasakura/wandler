package wandler

// Limits on a request; larger ones are refused. They are maxHead, maxBody and maxOverhead in
// Wandler/Http/Message.lean.
const (
	maxHead     uint64 = 65536
	maxBody     uint64 = 1048576
	maxOverhead uint64 = 1048576 // the bytes of a chunked body that are not its data
)

// A Field is a header field.
type Field struct {
	Name  string
	Value string
}

// A Request is an HTTP request. Proto is the version that the client speaks, "HTTP/1.1" or
// "HTTP/1.0".
type Request struct {
	Method string
	Target string
	Fields []Field
	Body   string
	Proto  string
	// RemoteAddr is the address of the client ("host:port"), or of the last proxy before the server.
	// It is not in the message, so requestReader leaves it empty, and serveConn sets it.
	RemoteAddr string
}

// Verdicts of requestReader.
const (
	needMore uint64 = 0 // undecided: a prefix of a request
	refused  uint64 = 1 // not a request, whatever follows
	complete uint64 = 2
)

// parseHead reads the start line and the fields. It returns a request without a body, and how
// the body is delimited: by its length, or by the chunked transfer coding.
func parseHead(head string) (*Request, uint64, bool, bool) {
	line, rest, more, ok := cutLine(head)
	if !ok {
		return nil, 0, false, false
	}
	method, target, proto, ok := parseRequestLine(line)
	if !ok {
		return nil, 0, false, false
	}
	var fields []Field
	for more {
		line, rest, more, ok = cutLine(rest)
		if !ok {
			return nil, 0, false, false
		}
		f, ok := parseField(line)
		if !ok {
			return nil, 0, false, false
		}
		fields = append(fields, f)
	}
	// Only HTTP/1.1 has transfer codings.
	length, chunked, ok := bodyLength(fields)
	if !ok || chunked && proto != "HTTP/1.1" {
		return nil, 0, false, false
	}
	// One Host at most, and in HTTP/1.1 one at least. Without a Host, host is "", which is valid.
	host, hosts := lookup(fields, "host")
	if hosts > 1 || !isHostPort(host) || hosts == 0 && proto != "HTTP/1.0" {
		return nil, 0, false, false
	}
	return &Request{Method: method, Target: target, Fields: fields, Proto: proto}, length, chunked, true
}

// cutLine cuts s at the first CRLF. more says whether there was one; ok is false if the line
// holds a CR or LF that is not part of a CRLF.
func cutLine(s string) (line string, rest string, more bool, ok bool) {
	n := uint64(len(s))
	for i := uint64(0); i < n; i++ {
		if s[i] == '\r' {
			if i+1 < n && s[i+1] == '\n' {
				return s[:i], s[i+2:], true, true
			}
			return "", "", false, false
		}
		if s[i] == '\n' {
			return "", "", false, false
		}
	}
	return s, "", false, true
}

// parseRequestLine reads "METHOD target HTTP/1.1" or "METHOD target HTTP/1.0": the method, the
// target and the version. CONNECT is refused: after its response the connection is a tunnel.
func parseRequestLine(line string) (string, string, string, bool) {
	method, rest, ok := cutByte(line, ' ')
	if !ok || !isToken(method) || method == "CONNECT" {
		return "", "", "", false
	}
	target, version, ok := cutByte(rest, ' ')
	if !ok || !isTarget(method, target) || version != "HTTP/1.1" && version != "HTTP/1.0" {
		return "", "", "", false
	}
	return method, target, version, true
}

// cutByte cuts s around the first b.
func cutByte(s string, b byte) (string, string, bool) {
	n := uint64(len(s))
	for i := uint64(0); i < n; i++ {
		if s[i] == b {
			return s[:i], s[i+1:], true
		}
	}
	return "", "", false
}

func parseField(line string) (Field, bool) {
	name, value, ok := cutByte(line, ':')
	if !ok || !isToken(name) {
		return Field{}, false
	}
	value = trim(value)
	if !isFieldValue(value) {
		return Field{}, false
	}
	return Field{Name: name, Value: value}, true
}

// trim drops leading and trailing spaces and tabs.
func trim(s string) string {
	start := uint64(0)
	end := uint64(len(s))
	for start < end && isBlank(s[start]) {
		start++
	}
	for start < end && isBlank(s[end-1]) {
		end--
	}
	return s[start:end]
}

// lookup returns the first value of the fields called name (in lower case), and how many
// there are.
func lookup(fields []Field, name string) (string, uint64) {
	value := ""
	count := uint64(0)
	for _, f := range fields {
		if equalLower(f.Name, name) {
			if count == 0 {
				value = f.Value
			}
			count++
		}
	}
	return value, count
}

// bodyLength says how the body is delimited: by its length, from Content-Length, or, if chunked
// is true, by the one transfer coding "chunked". Fields that could disagree are refused, not
// reconciled: two Content-Length fields, or a Content-Length with a Transfer-Encoding.
func bodyLength(fields []Field) (uint64, bool, bool) {
	coding, codings := lookup(fields, "transfer-encoding")
	value, lengths := lookup(fields, "content-length")
	if codings != 0 {
		if codings != 1 || !equalLower(coding, "chunked") || lengths != 0 {
			return 0, false, false
		}
		return 0, true, true
	}
	if lengths == 0 {
		return 0, false, true
	}
	if lengths != 1 || value == "" {
		return 0, false, false
	}
	n := uint64(0)
	for i := uint64(0); i < uint64(len(value)); i++ {
		if value[i] < '0' || value[i] > '9' {
			return 0, false, false
		}
		n = n*10 + uint64(value[i]-'0')
		if n > maxBody {
			return 0, false, false
		}
	}
	return n, false, true
}

// chunkSize returns the size in the first line of a chunk (RFC 9112, section 7.1): hexadecimal
// digits, possibly with chunk extensions after them. It returns false if the line is not valid, or
// the size is more than maxBody.
func chunkSize(line string) (uint64, bool) {
	end := uint64(len(line))
	n := uint64(0)
	i := uint64(0)
	for i < end && isHex(line[i]) {
		n = n*16 + hexValue(line[i])
		if n > maxBody {
			return 0, false
		}
		i++
	}
	if i == 0 || !isChunkExt(line[i:]) {
		return 0, false
	}
	return n, true
}

// hexValue is the value of a hexadecimal digit.
func hexValue(b byte) uint64 {
	if b <= '9' {
		return uint64(b - '0')
	}
	if b <= 'F' {
		return uint64(b - 'A' + 10)
	}
	return uint64(b - 'a' + 10)
}

// wantsClose says whether the connection is closed after the response: the client speaks
// HTTP/1.0, where a connection is closed unless both ends agree to keep it, or it asks for it.
func wantsClose(r *Request) bool {
	if r.Proto == "HTTP/1.0" {
		return true
	}
	for _, f := range r.Fields {
		if equalLower(f.Name, "connection") && equalLower(f.Value, "close") {
			return true
		}
	}
	return false
}

// equalLower says whether s in lower case is lower.
func equalLower(s string, lower string) bool {
	if len(s) != len(lower) {
		return false
	}
	for i := uint64(0); i < uint64(len(s)); i++ {
		if toLower(s[i]) != lower[i] {
			return false
		}
	}
	return true
}

func toLower(b byte) byte {
	if 'A' <= b && b <= 'Z' {
		return b + 32
	}
	return b
}

// lower is s with its upper-case letters in lower case.
func lower(s string) string {
	out := []byte("")
	for i := uint64(0); i < uint64(len(s)); i++ {
		out = append(out, toLower(s[i]))
	}
	return string(out)
}

func isBlank(b byte) bool {
	return b == ' ' || b == '\t'
}

// isToken says whether s is a method or a field name: RFC 9110's token.
func isToken(s string) bool {
	for i := uint64(0); i < uint64(len(s)); i++ {
		if !isTokenByte(s[i]) {
			return false
		}
	}
	return s != ""
}

func isTokenByte(b byte) bool {
	if '0' <= b && b <= '9' || 'A' <= b && b <= 'Z' || 'a' <= b && b <= 'z' {
		return true
	}
	return b == '!' || b == '#' || b == '$' || b == '%' || b == '&' || b == '\'' || b == '*' ||
		b == '+' || b == '-' || b == '.' || b == '^' || b == '_' || b == '`' || b == '|' || b == '~'
}

// isTarget says whether s is the target of a request with this method, which is not CONNECT:
// "*" for OPTIONS, a path with or without a query, or an absolute URI (RFC 9112, section 3.2).
func isTarget(method string, s string) bool {
	if method == "OPTIONS" && s == "*" {
		return true
	}
	return isOriginForm(s) || isAbsoluteURI(s)
}

// isOriginForm says whether s is a path that starts with "/", with or without a query.
func isOriginForm(s string) bool {
	if s == "" || s[0] != '/' {
		return false
	}
	path, query, found := cutByte(s, '?')
	if !found {
		return isEncoded(s, ":@/")
	}
	return isEncoded(path, ":@/") && isEncoded(query, ":@/?")
}

// isAbsoluteURI says whether s is an absolute URI (RFC 3986, section 4.3).
func isAbsoluteURI(s string) bool {
	scheme, rest, found := cutByte(s, ':')
	if !found || !isScheme(scheme) {
		return false
	}
	hier, query, found := cutByte(rest, '?')
	if !found {
		return isHierPart(rest)
	}
	return isHierPart(hier) && isEncoded(query, ":@/?")
}

// isHierPart says whether s is what an absolute URI has between its scheme and its query: "//",
// an authority and a path, or a path alone.
func isHierPart(s string) bool {
	if uint64(len(s)) >= 2 && s[0] == '/' && s[1] == '/' {
		authority, path, found := cutByte(s[2:], '/')
		if !found {
			return isAuthority(s[2:])
		}
		return isAuthority(authority) && isEncoded(path, ":@/")
	}
	return isEncoded(s, ":@/")
}

// isAuthority says whether s is user information, a host and a port, of which only the host is
// required.
func isAuthority(s string) bool {
	userinfo, rest, found := cutByte(s, '@')
	if !found {
		return isHostPort(s)
	}
	return isEncoded(userinfo, ":") && isHostPort(rest)
}

// isHostPort says whether s is a host with or without a port: a valid value of Host (RFC 9110,
// section 7.2). The host may be an address in brackets.
func isHostPort(s string) bool {
	if s != "" && s[0] == '[' {
		address, rest, found := cutByte(s[1:], ']')
		if !found || !isIPv6(address) && !isIPvFuture(address) {
			return false
		}
		return rest == "" || rest[0] == ':' && isDigits(rest[1:])
	}
	host, port, found := cutByte(s, ':')
	if !found {
		return isEncoded(s, "")
	}
	return isEncoded(host, "") && isDigits(port)
}

// isScheme says whether s is the scheme of a URI: a letter, then letters, digits, "+", "-" and ".".
func isScheme(s string) bool {
	if s == "" || !isAlpha(s[0]) {
		return false
	}
	for i := uint64(1); i < uint64(len(s)); i++ {
		if !isSchemeByte(s[i]) {
			return false
		}
	}
	return true
}

func isSchemeByte(b byte) bool {
	return isDigit(b) || isAlpha(b) || b == '+' || b == '-' || b == '.'
}

func isDigits(s string) bool {
	for i := uint64(0); i < uint64(len(s)); i++ {
		if !isDigit(s[i]) {
			return false
		}
	}
	return true
}

// isEncoded says whether s is made of unreserved bytes, sub-delims, bytes of extra, and
// percent-encoded bytes ("%" and two hexadecimal digits). The parts of a URI are such strings
// (RFC 3986).
func isEncoded(s string, extra string) bool {
	n := uint64(len(s))
	i := uint64(0)
	for i < n {
		b := s[i]
		if b == '%' {
			if n-i < 3 || !isHex(s[i+1]) || !isHex(s[i+2]) {
				return false
			}
			i += 3
			continue
		}
		if !isUnreserved(b) && !isSubDelim(b) && !hasByte(extra, b) {
			return false
		}
		i++
	}
	return true
}

func hasByte(s string, b byte) bool {
	for i := uint64(0); i < uint64(len(s)); i++ {
		if s[i] == b {
			return true
		}
	}
	return false
}

func isDigit(b byte) bool {
	return '0' <= b && b <= '9'
}

func isAlpha(b byte) bool {
	return 'A' <= b && b <= 'Z' || 'a' <= b && b <= 'z'
}

func isHex(b byte) bool {
	return isDigit(b) || 'A' <= b && b <= 'F' || 'a' <= b && b <= 'f'
}

// isUnreserved says whether b is an unreserved byte of a URI.
func isUnreserved(b byte) bool {
	return isDigit(b) || isAlpha(b) || b == '-' || b == '.' || b == '_' || b == '~'
}

// isSubDelim says whether b is a sub-delim of a URI.
func isSubDelim(b byte) bool {
	return b == '!' || b == '$' || b == '&' || b == '\'' || b == '(' || b == ')' || b == '*' ||
		b == '+' || b == ',' || b == ';' || b == '='
}

func isFieldValue(s string) bool {
	for i := uint64(0); i < uint64(len(s)); i++ {
		if s[i] != '\t' && (s[i] < 32 || s[i] == 127) {
			return false
		}
	}
	return true
}

// isReserved says whether name is a field that the server writes itself: one that delimits messages
// or manages the connection, or the date.
func isReserved(name string) bool {
	return equalLower(name, "content-length") || equalLower(name, "transfer-encoding") ||
		equalLower(name, "connection") || equalLower(name, "date")
}

// isOfConnection says whether name is another field about one connection, which the server does not
// write. HTTP/2 forbids these fields in a response (RFC 9113, section 8.2.2).
func isOfConnection(name string) bool {
	return equalLower(name, "keep-alive") || equalLower(name, "proxy-connection") ||
		equalLower(name, "te") || equalLower(name, "upgrade")
}

// isAddable says whether a handler may add f to its response: the client reads back the same
// field, it does not change where the response ends, and every version of HTTP allows it.
func isAddable(f Field) bool {
	return isToken(f.Name) && !isReserved(f.Name) && !isOfConnection(f.Name) &&
		isFieldValue(f.Value) && trim(f.Value) == f.Value
}

// noBody says whether a response with this status has no body, whatever the handler wrote
// (RFC 9112, section 6.3).
func noBody(status uint64) bool {
	return status == 204 || status == 304
}

// defaultType is the type of a body when the handler has not said one. A browser that gets no type
// guesses, and may take text from a user for a page, and run a script in it.
const defaultType = "text/plain; charset=utf-8"

// renderResponse is the bytes of a response. closing announces that the server closes the
// connection after it. A response that has no body has no Content-Length either. With headOnly,
// the bytes answer a HEAD request: the body is not sent, and Content-Length is its length. date is
// the line of Date, as dateLine gives it.
//
// If the handler has not added a Content-Type, a response that has a body gets defaultType.
func renderResponse(status uint64, fields []Field, body []byte, closing bool, headOnly bool, date string) string {
	head := []byte("HTTP/1.1 " + decimal(status) + " ")
	if !noBody(status) {
		head = append(head, "\r\nContent-Length: "+decimal(uint64(len(body)))...)
	}
	head = append(head, date...)
	for _, f := range fields {
		head = append(head, "\r\n"+f.Name+": "+f.Value...)
	}
	_, types := lookup(fields, "content-type")
	if !noBody(status) && types == 0 {
		head = append(head, "\r\ncontent-type: "+defaultType...)
	}
	if closing {
		head = append(head, "\r\nConnection: close"...)
	}
	if noBody(status) || headOnly {
		return string(head) + "\r\n\r\n"
	}
	return string(head) + "\r\n\r\n" + string(body)
}

// decimal writes n in decimal.
func decimal(n uint64) string {
	digits := "0123456789"
	if n < 10 {
		return digits[n : n+1]
	}
	return decimal(n/10) + digits[n%10:n%10+1]
}
