package wandler

// Limits on a request; larger ones are refused. They are maxHead and maxBody in
// Wandler/Http/Message.lean.
const (
	maxHead uint64 = 65536
	maxBody uint64 = 1048576
)

// A Field is a header field.
type Field struct {
	Name  string
	Value string
}

// A Request is an HTTP request.
type Request struct {
	Method string
	Target string
	Fields []Field
	Body   string
}

// Verdicts of parseRequest.
const (
	needMore uint64 = 0 // undecided: a prefix of a request
	refused  uint64 = 1 // not a request, whatever follows
	complete uint64 = 2
)

// parseRequest reads the request at the start of buf. When the verdict is complete it returns
// the request and the bytes after it. It computes parseRequest of Wandler/Http/Message.lean.
func parseRequest(buf string) (uint64, *Request, string) {
	end, found := headEnd(buf)
	if !found {
		if uint64(len(buf)) >= maxHead {
			return refused, nil, ""
		}
		return needMore, nil, ""
	}
	if end+4 > maxHead {
		return refused, nil, ""
	}
	r, length, ok := parseHead(buf[:end])
	if !ok {
		return refused, nil, ""
	}
	rest := buf[end+4:]
	if uint64(len(rest)) < length {
		return needMore, nil, ""
	}
	r.Body = rest[:length]
	return complete, r, rest[length:]
}

// headEnd finds the first empty line (CRLF CRLF) of buf.
func headEnd(buf string) (uint64, bool) {
	n := uint64(len(buf))
	for i := uint64(0); i+4 <= n; i++ {
		if buf[i] == '\r' && buf[i+1] == '\n' && buf[i+2] == '\r' && buf[i+3] == '\n' {
			return i, true
		}
	}
	return 0, false
}

// parseHead reads the start line and the fields. It returns a request without a body and the
// length of the body.
func parseHead(head string) (*Request, uint64, bool) {
	line, rest, more, ok := cutLine(head)
	if !ok {
		return nil, 0, false
	}
	method, target, ok := parseRequestLine(line)
	if !ok {
		return nil, 0, false
	}
	var fields []Field
	for more {
		line, rest, more, ok = cutLine(rest)
		if !ok {
			return nil, 0, false
		}
		f, ok := parseField(line)
		if !ok {
			return nil, 0, false
		}
		fields = append(fields, f)
	}
	length, ok := bodyLength(fields)
	if !ok {
		return nil, 0, false
	}
	_, hosts := lookup(fields, "host")
	if hosts != 1 {
		return nil, 0, false
	}
	return &Request{Method: method, Target: target, Fields: fields}, length, true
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

// parseRequestLine reads "METHOD target HTTP/1.1". HEAD and CONNECT are refused: their
// responses are delimited differently.
func parseRequestLine(line string) (string, string, bool) {
	method, rest, ok := cutByte(line, ' ')
	if !ok || !isToken(method) || method == "HEAD" || method == "CONNECT" {
		return "", "", false
	}
	target, version, ok := cutByte(rest, ' ')
	if !ok || !isTarget(target) || version != "HTTP/1.1" {
		return "", "", false
	}
	return method, target, true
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

// bodyLength is the length of the body, from Content-Length only. Two fields that could
// disagree about it are refused, not reconciled.
func bodyLength(fields []Field) (uint64, bool) {
	_, encodings := lookup(fields, "transfer-encoding")
	if encodings != 0 {
		return 0, false
	}
	value, lengths := lookup(fields, "content-length")
	if lengths == 0 {
		return 0, true
	}
	if lengths != 1 || value == "" {
		return 0, false
	}
	n := uint64(0)
	for i := uint64(0); i < uint64(len(value)); i++ {
		if value[i] < '0' || value[i] > '9' {
			return 0, false
		}
		n = n*10 + uint64(value[i]-'0')
		if n > maxBody {
			return 0, false
		}
	}
	return n, true
}

// wantsClose says whether the client asks for the connection to be closed after the response.
func wantsClose(r *Request) bool {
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

func isTarget(s string) bool {
	for i := uint64(0); i < uint64(len(s)); i++ {
		if s[i] < 33 || s[i] > 126 {
			return false
		}
	}
	return s != ""
}

func isFieldValue(s string) bool {
	for i := uint64(0); i < uint64(len(s)); i++ {
		if s[i] != '\t' && (s[i] < 32 || s[i] == 127) {
			return false
		}
	}
	return true
}

// isFraming says whether name is a field that delimits messages or manages the connection. The
// server writes those itself.
func isFraming(name string) bool {
	return equalLower(name, "content-length") || equalLower(name, "transfer-encoding") ||
		equalLower(name, "connection")
}

// isAddable says whether a handler may add f to its response: the client reads back the same
// field, and it does not change where the response ends.
func isAddable(f Field) bool {
	return isToken(f.Name) && !isFraming(f.Name) && isFieldValue(f.Value) && trim(f.Value) == f.Value
}

// renderResponse is the bytes of a response. closing announces that the server closes the
// connection after it.
func renderResponse(status uint64, fields []Field, body []byte, closing bool) string {
	head := []byte("HTTP/1.1 " + decimal(status) + " \r\nContent-Length: " + decimal(uint64(len(body))))
	for _, f := range fields {
		head = append(head, "\r\n"+f.Name+": "+f.Value...)
	}
	if closing {
		head = append(head, "\r\nConnection: close"...)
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
