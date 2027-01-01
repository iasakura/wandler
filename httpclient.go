package wandler

import "github.com/iasakura/wandler/tcp"

// An AskConfig holds what a program chooses for a request to another server. A field that is 0 stands
// for its default, so AskConfig{} has all defaults.
type AskConfig struct {
	// TLS says that the other server speaks TLS, as one whose URL starts with https does. Then Ask sends
	// nothing unless the server has a certificate for the host of the address that the computer trusts
	// (tcp.DialTLS). If it is false, others on the way can read and change what is sent, and answer in the
	// place of the server.
	TLS bool
	// MaxHead is the length of the longest head of a response, in bytes: the status line, the header
	// fields and the empty line after them. Interim responses, such as 103 (Early Hints), count with the
	// response that comes after them. The default is 65536 (64 KiB).
	MaxHead uint64
	// MaxBody is the length of the longest body of a response, in bytes, without its transfer coding.
	// The default is 1048576 (1 MiB).
	MaxBody uint64
	// MaxOverhead is the largest number of bytes of a chunked body that are not its data. The default is
	// 1048576 (1 MiB).
	MaxOverhead uint64
	// Seconds is how many seconds Ask waits for a whole response, from when it has connected. It waits
	// for a connection for a minute at most, and for each piece of the response too. If it sends the
	// request a second time, it waits as long again. The default is 60.
	Seconds uint64
}

const defaultAskSeconds uint64 = 60

// withDefaults returns config with each 0 replaced by the default that it stands for.
func (config AskConfig) withDefaults() AskConfig {
	return AskConfig{
		TLS:         config.TLS,
		MaxHead:     orDefault(config.MaxHead, defaultMaxHead),
		MaxBody:     orDefault(config.MaxBody, defaultMaxBody),
		MaxOverhead: orDefault(config.MaxOverhead, defaultMaxOverhead),
		Seconds:     orDefault(config.Seconds, defaultAskSeconds),
	}
}

// An Answer is what another server answered. Status is at most 999, and can be any such number
// outside 100 to 199. Fields has the header fields in their order, without Content-Length,
// Transfer-Encoding, Connection and Date. Body has no transfer coding.
type Answer struct {
	Status uint64
	Fields []Field
	Body   string
}

// Header returns the value of the first header field of a with this name, in upper or lower case, and
// how many there are. If there is none it returns "".
func (a *Answer) Header(name string) (string, uint64) {
	return lookup(a.Fields, lowerCase(name))
}

// Ask sends r to the server at the TCP address ("host:port") and returns the response. It returns false if
// there is none: there is no connection, or the server takes too long, or the response is not valid, or is
// cut off, or is larger than config allows. Then the other server may have got the request and acted on
// it, or not.
//
// Target is a path with or without a query, or "*" for OPTIONS. Ask adds the field host, with address as
// its value, if r has none, and content-length, if there is a body or the method is POST, PUT or PATCH. So
// r may not have content-length, nor the others that AddHeader refuses. It may not be a CONNECT request. If
// r is not such a request, Ask returns false and sends nothing. Proto and RemoteAddr do not matter: the
// version is HTTP/1.1.
//
// A response with any status is a response: Ask follows no redirects.
//
// Ask keeps the connection for the next request to the same address, unless the server closes it
// (tcp.KeepDialed says for how long). If a connection that was kept turns out to be closed, and nothing came
// back on it, Ask sends the request again on a new one, but only if doing it twice is the same as doing it
// once (isIdempotent). Any other request may fail for that reason, though the server is there.
func Ask(address string, r *Request, config AskConfig) (*Answer, bool) {
	if !isAskable(address, r) {
		return nil, false
	}
	message, chosen := renderRequest(address, r), config.withDefaults()
	c, ok := tcp.DialKept(address, config.TLS)
	if !ok {
		return askNew(address, message, r.Method, chosen)
	}
	response, ok, lost := askOn(c, message, r.Method, chosen)
	if lost && isIdempotent(r.Method) {
		return askNew(address, message, r.Method, chosen)
	}
	return response, ok
}

// isIdempotent says whether the effect of several requests with this method is meant to be that of one
// (RFC 9110, section 9.2.2).
func isIdempotent(method string) bool {
	return method == "GET" || method == "HEAD" || method == "OPTIONS" || method == "TRACE" ||
		method == "PUT" || method == "DELETE"
}

// askNew is askOn on a new connection to the server at address.
func askNew(address string, message string, method string, config AskConfig) (*Answer, bool) {
	c, ok := connect(address, config.TLS)
	if !ok {
		return nil, false
	}
	response, ok, _ := askOn(c, message, method, config)
	return response, ok
}

// connect opens a connection to the server at address, inside TLS or not.
func connect(address string, tls bool) (uint64, bool) {
	if tls {
		return tcp.DialTLS(address)
	}
	return tcp.Dial(address)
}

// askOn sends message, a request with this method, on c, and reads the response. Then it ends c, and keeps
// its TCP connection if that can be used again. The second result says whether there is a response. The
// last one says whether there is none because the connection was closed or broken, and nothing came back.
func askOn(c uint64, message string, method string, config AskConfig) (*Answer, bool, bool) {
	tcp.LimitDialed(c, config.Seconds)
	if !tcp.WriteDialed(c, message) {
		lost := tcp.LostDialed(c)
		tcp.CloseDialed(c)
		return nil, false, lost
	}
	in := &answerReader{conn: c}
	response, open, ok := in.readAnswer(method, config)
	if open {
		tcp.KeepDialed(c)
		return response, true, false
	}
	lost := !ok && tcp.LostDialed(c)
	tcp.CloseDialed(c)
	return response, ok, lost
}

// isAskable says whether r can be sent to the server at address: a server reads back the same request.
func isAskable(address string, r *Request) bool {
	if !isToken(r.Method) || r.Method == "CONNECT" {
		return false
	}
	if !isOriginForm(r.Target) && (r.Method != "OPTIONS" || r.Target != "*") {
		return false
	}
	host, hosts := lookup(r.Fields, "host")
	if hosts == 0 {
		host = address
	}
	if hosts > 1 || !isHostPort(host) {
		return false
	}
	for _, f := range r.Fields {
		if !isAddable(f) {
			return false
		}
	}
	return true
}

// renderRequest is the bytes of r, as Ask sends it to the server at address.
func renderRequest(address string, r *Request) string {
	head := []byte(r.Method + " " + r.Target + " HTTP/1.1")
	_, hosts := lookup(r.Fields, "host")
	if hosts == 0 {
		head = append(head, "\r\nhost: "+address...)
	}
	for _, f := range r.Fields {
		head = append(head, "\r\n"+f.Name+": "+f.Value...)
	}
	if r.Body != "" || r.Method == "POST" || r.Method == "PUT" || r.Method == "PATCH" {
		head = append(head, "\r\ncontent-length: "+decimal(uint64(len(r.Body)))...)
	}
	return string(head) + "\r\n\r\n" + r.Body
}
