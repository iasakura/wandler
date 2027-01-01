package wandler

// A Field is a header field.
type Field struct {
	Name  string
	Value string
}

// A Request is an HTTP request. Proto is the version that the client speaks, "HTTP/1.1" or
// "HTTP/1.0".
type Request struct {
	Method string
	// Target is a path with or without a query, or "*". If the client sent a URL, its host is in the
	// field host, in place of what the client sent there.
	Target string
	Fields []Field
	Body   string
	Proto  string
	// RemoteAddr is the address of the client ("host:port"), or of the last proxy before the server.
	// It is not in the message, so requestReader leaves it empty, and serveConn sets it.
	RemoteAddr string
}

// Verdicts of requestReader. Those that refuse what has arrived, whatever follows it, are the status
// of the response.
const (
	needMore    uint64 = 0 // undecided: a prefix of a request
	complete    uint64 = 2
	malformed   uint64 = 400 // not a request
	bodyTooLong uint64 = 413 // the body exceeds MaxBody or MaxOverhead
	headTooLong uint64 = 431 // the head exceeds MaxHead
)

// refusal is the body of the response with this verdict as its status.
func refusal(verdict uint64) string {
	if verdict == headTooLong {
		return "Request Header Fields Too Large\n"
	}
	if verdict == bodyTooLong {
		return "Content Too Large\n"
	}
	return "Bad Request\n"
}

// parseHead reads the start line and the fields. It returns a request without a body, and how
// the body is delimited, as bodyLength does.
func parseHead(head string) (*Request, string, bool, bool) {
	line, rest, more, ok := cutLine(head)
	if !ok {
		return nil, "", false, false
	}
	method, target, proto, ok := parseRequestLine(line)
	if !ok {
		return nil, "", false, false
	}
	var fields []Field
	for more {
		line, rest, more, ok = cutLine(rest)
		if !ok {
			return nil, "", false, false
		}
		f, ok := parseField(line)
		if !ok {
			return nil, "", false, false
		}
		fields = append(fields, f)
	}
	// Only HTTP/1.1 has transfer codings.
	digits, chunked, ok := bodyLength(fields)
	if !ok || chunked && proto != "HTTP/1.1" {
		return nil, "", false, false
	}
	// One Host at most, and in HTTP/1.1 one at least. Without a Host, host is "", which is valid.
	host, hosts := lookup(fields, "host")
	if hosts > 1 || !isHostPort(host) || hosts == 0 && proto != "HTTP/1.0" {
		return nil, "", false, false
	}
	target, fields, ok = resolveTarget(method, target, fields)
	if !ok {
		return nil, "", false, false
	}
	return &Request{Method: method, Target: target, Fields: fields, Proto: proto}, digits, chunked, true
}

// resolveTarget returns the target and the fields that a handler gets, for a request with a valid
// target. A URL stands for its path and query, and its host replaces the field Host (RFC 9112, section
// 3.2.2). This is what the same request has in HTTP/2. It returns false for a URL with another scheme
// than http and https, without a host, or with user information.
func resolveTarget(method string, target string, fields []Field) (string, []Field, bool) {
	if target == "*" || target != "" && target[0] == '/' {
		return target, fields, true
	}
	authority, resource, ok := cutURL(target)
	if !ok || !hasHost(authority) {
		return "", nil, false
	}
	if resource == "" && method == "OPTIONS" {
		resource = "*" // the server as a whole (section 3.2.4)
	} else if resource == "" || resource[0] != '/' {
		resource = "/" + resource
	}
	return resource, withHost(authority, fields), true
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
// is true, by the one transfer coding "chunked". The length is in decimal digits, and "" if there is
// no body. Fields that could disagree are refused, not reconciled: two Content-Length fields, or a
// Content-Length with a Transfer-Encoding.
func bodyLength(fields []Field) (string, bool, bool) {
	coding, codings := lookup(fields, "transfer-encoding")
	value, lengths := lookup(fields, "content-length")
	if codings != 0 {
		if codings != 1 || !equalLower(coding, "chunked") || lengths != 0 {
			return "", false, false
		}
		return "", true, true
	}
	if lengths == 0 {
		return "", false, true
	}
	if lengths != 1 || value == "" || !isDigits(value) {
		return "", false, false
	}
	return value, false, true
}

// parseLength returns the number with these decimal digits, or false if it is more than limit.
func parseLength(digits string, limit uint64) (uint64, bool) {
	n := uint64(0)
	for i := uint64(0); i < uint64(len(digits)); i++ {
		digit := uint64(digits[i] - '0')
		if digit > limit || n > (limit-digit)/10 {
			return 0, false // n*10 + digit is more than limit, and may be more than a uint64 can hold
		}
		n = n*10 + digit
	}
	return n, true
}

// chunkSize returns the size in the first line of a chunk (RFC 9112, section 7.1), in hexadecimal
// digits. Chunk extensions may follow it. It returns false if the line is not valid.
func chunkSize(line string) (string, bool) {
	end := uint64(len(line))
	i := uint64(0)
	for i < end && isHex(line[i]) {
		i++
	}
	if i == 0 || !isChunkExt(line[i:]) {
		return "", false
	}
	return line[:i], true
}

// parseSize returns the number with these hexadecimal digits, or false if it is more than limit.
func parseSize(digits string, limit uint64) (uint64, bool) {
	n := uint64(0)
	for i := uint64(0); i < uint64(len(digits)); i++ {
		digit := hexValue(digits[i])
		if digit > limit || n > (limit-digit)/16 {
			return 0, false // as in parseLength
		}
		n = n*16 + digit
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

// expectsContinue says whether the client may wait for continueResponse before it sends the body of
// r. In HTTP/1.0 no client may, whatever its fields say (RFC 9110, section 10.1.1).
func expectsContinue(r *Request) bool {
	if r.Proto != "HTTP/1.1" {
		return false
	}
	for _, f := range r.Fields {
		if equalLower(f.Name, "expect") && equalLower(f.Value, "100-continue") {
			return true
		}
	}
	return false
}

// continueResponse asks the client for the body of its request. The response comes after it.
const continueResponse = "HTTP/1.1 100 Continue\r\n\r\n"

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

// renderResponse returns the bytes of a response in two parts, to be sent one after the other: its head with
// the empty line, and its body as it is. A response that has no body has no Content-Length
// either. With headOnly, the bytes answer a HEAD request: the body is not sent, and Content-Length is
// its length. If the handler has not written one, there is no Content-Length, because the answer to GET
// may have a body. The other arguments are those of renderHead.
func renderResponse(status uint64, fields []Field, body string, closing bool, headOnly bool, date string) (string, string) {
	if noBody(status) || headOnly && len(body) == 0 {
		return renderHead(status, fields, "", closing, date) + "\r\n\r\n", ""
	}
	head := renderHead(status, fields, "\r\nContent-Length: "+decimal(uint64(len(body))), closing, date)
	if headOnly {
		return head + "\r\n\r\n", ""
	}
	return head + "\r\n\r\n", body
}

// renderHead is the head of a response, without the empty line after it. delimiter is the line that
// says where the body ends, after the line before it, or "" if there is no body. closing announces that
// the server closes the connection after the response. date is the line of Date, as dateLine gives it.
//
// If the handler has not added a Content-Type, a response that has a body gets defaultType.
func renderHead(status uint64, fields []Field, delimiter string, closing bool, date string) string {
	head := []byte("HTTP/1.1 " + decimal(status) + " " + delimiter + date)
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
	return string(head)
}

// decimal writes n in decimal.
func decimal(n uint64) string {
	digits := "0123456789"
	if n < 10 {
		return digits[n : n+1]
	}
	return decimal(n/10) + digits[n%10:n%10+1]
}
