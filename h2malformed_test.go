package wandler

import (
	"encoding/binary"
	"io"
	"log"
	"net"
	"strings"
	"testing"
	"time"
)

// The tests in this file send the server of net/http what a client may not send, or sends rarely, and
// check that the specification of HTTP/2 says the same of it as this server does. The client is
// written by hand: that of net/http sends nothing of the kind. See h2interop_test.go.

// h2Frame is a frame (RFC 9113, 4.1). h2message_test.go and the package h2 have others like it: this one
// belongs to what the specification is compared with.
func h2Frame(kind, flags byte, stream uint32, payload string) string {
	head := []byte{byte(len(payload) >> 16), byte(len(payload) >> 8), byte(len(payload)), kind, flags}
	return string(binary.BigEndian.AppendUint32(head, stream)) + payload
}

// h2Block is a field block that does not use the table (RFC 7541, 6.2.2), with names and values that are
// not long.
func h2Block(namesAndValues ...string) string {
	var block strings.Builder
	for i, s := range namesAndValues {
		if i%2 == 0 {
			block.WriteByte(0)
		}
		block.WriteByte(byte(len(s)))
		block.WriteString(s)
	}
	return block.String()
}

// What becomes of a request on the stream 1, and of the connection.
const (
	served    = "served"
	notServed = "not served"
	ended     = "the connection ends"
)

// malformedCase is what a client sends after its preface.
type malformedCase struct {
	name string
	sent string
	// What the specification says of it, and what net/http does too, in all its versions or in some, or
	// else other. The comment says what the RFC asks for then.
	want, other string
}

// with is the fields of a request with these fields after them.
func with(namesAndValues ...string) string {
	return h2Block(append([]string{":method", "POST", ":scheme", "http", ":path", "/", ":authority", "h", "x-id", "1"},
		namesAndValues...)...)
}

// pseudo is a field block with these fields, and one that tells the handler which request it is.
func pseudo(namesAndValues ...string) string {
	return h2Block(append(namesAndValues, "x-id", "1")...)
}

// open and whole are the HEADERS frame of a request with this field block: with content after it, and
// without.
func open(block string) string  { return h2Frame(1, 4, 1, block) }
func whole(block string) string { return h2Frame(1, 5, 1, block) }

func data(stream uint32, content string) string { return h2Frame(0, 1, stream, content) }

var malformedCases = []malformedCase{
	// 8.2.1
	{"a request", whole(with()), served, ""},
	{"upper case", whole(with("X-A", "b")), notServed, ""},
	{"space in a name", whole(with("x a", "b")), notServed, ""},
	{"colon in a name", whole(with("x:a", "b")), notServed, ""},
	{"no name", whole(with("", "b")), notServed, ""},
	{"octet of a name", whole(with("x\x80", "b")), notServed, ""},
	{"CR in a value", whole(with("a", "b\rc")), notServed, ""},
	{"LF in a value", whole(with("a", "b\nc")), notServed, ""},
	{"NUL in a value", whole(with("a", "b\x00c")), notServed, ""},
	{"DEL in a value", whole(with("a", "b\x7fc")), notServed, ""},
	// "A field value MUST NOT start or end with an ASCII whitespace character". net/http does not check.
	{"space before a value", whole(with("a", " b")), notServed, served},
	{"tab after a value", whole(with("a", "b\t")), notServed, served},
	// 8.2.2
	{"connection", whole(with("connection", "close")), notServed, ""},
	{"keep-alive", whole(with("keep-alive", "1")), notServed, ""},
	{"proxy-connection", whole(with("proxy-connection", "close")), notServed, ""},
	{"transfer-encoding", open(with("transfer-encoding", "chunked")) + data(1, ""), notServed, ""},
	{"upgrade", whole(with("upgrade", "h2c")), notServed, ""},
	{"te: trailers", whole(with("te", "trailers")), served, ""},
	{"te: gzip", whole(with("te", "gzip")), notServed, ""},
	// 8.2.3
	{"cookies", whole(with("cookie", "a=b", "x", "y", "cookie", "c=d", "cookie", "")), served, ""},
	// 8.3, 8.3.1
	{"no method", whole(pseudo(":scheme", "http", ":path", "/", ":authority", "h")), notServed, ""},
	{"no scheme", whole(pseudo(":method", "GET", ":path", "/", ":authority", "h")), notServed, ""},
	{"no path", whole(pseudo(":method", "GET", ":scheme", "http", ":authority", "h")), notServed, ""},
	{"two paths", whole(pseudo(":method", "GET", ":scheme", "http", ":path", "/", ":path", "/", ":authority", "h")), notServed, ""},
	{"two methods", whole(pseudo(":method", "GET", ":method", "GET", ":scheme", "http", ":path", "/", ":authority", "h")), notServed, ""},
	{"unknown pseudo", whole(pseudo(":method", "GET", ":scheme", "http", ":path", "/", ":authority", "h", ":a", "b")), notServed, ""},
	{"status", whole(pseudo(":method", "GET", ":scheme", "http", ":path", "/", ":authority", "h", ":status", "200")), notServed, ""},
	{"protocol", whole(pseudo(":method", "GET", ":scheme", "http", ":path", "/", ":authority", "h", ":protocol", "a")), notServed, ""},
	{"pseudo after regular", whole(h2Block(":method", "GET", ":scheme", "http", ":path", "/", "x-id", "1", ":authority", "h")), notServed, ""},
	{"other order", whole(pseudo(":authority", "h", ":path", "/", ":scheme", "https", ":method", "GET")), served, ""},
	{"empty path", whole(pseudo(":method", "GET", ":scheme", "http", ":path", "", ":authority", "h")), notServed, ""},
	{"no slash", whole(pseudo(":method", "GET", ":scheme", "http", ":path", "a", ":authority", "h")), notServed, ""},
	// 8.3.1: the path has no scheme. Go 1.26 does not check.
	{"absolute path", whole(pseudo(":method", "GET", ":scheme", "http", ":path", "http://h/", ":authority", "h")), notServed, served},
	// 8.3.1: the path is the absolute-path and the query of RFC 3986. net/http takes what its own parser of
	// URLs takes, which is more.
	{"fragment", whole(pseudo(":method", "GET", ":scheme", "http", ":path", "/a#b", ":authority", "h")), notServed, served},
	{"space in a path", whole(pseudo(":method", "GET", ":scheme", "http", ":path", "/a b", ":authority", "h")), notServed, served},
	{"percent in a path", whole(pseudo(":method", "GET", ":scheme", "http", ":path", "/a%zz", ":authority", "h")), notServed, ""},
	{"bar in a query", whole(pseudo(":method", "GET", ":scheme", "http", ":path", "/?a|b", ":authority", "h")), notServed, served},
	// Only OPTIONS has the asterisk-form (RFC 9112, 3.2.4). net/http does not check.
	{"GET *", whole(pseudo(":method", "GET", ":scheme", "http", ":path", "*", ":authority", "h")), notServed, served},
	{"OPTIONS *", whole(pseudo(":method", "OPTIONS", ":scheme", "http", ":path", "*", ":authority", "h")), served, ""},
	{"empty method", whole(pseudo(":method", "", ":scheme", "http", ":path", "/", ":authority", "h")), notServed, ""},
	// A method is a token (RFC 9110, 9.1). net/http does not check.
	{"no token as a method", whole(pseudo(":method", "G T", ":scheme", "http", ":path", "/", ":authority", "h")), notServed, served},
	// HTTP/2 allows other schemes than "http" and "https". Wandler does not support them.
	{"other scheme", whole(pseudo(":method", "GET", ":scheme", "ftp", ":path", "/", ":authority", "h")), notServed, ""},
	// The case of a scheme does not matter (RFC 3986, 3.1). It does in net/http.
	{"upper case scheme", whole(pseudo(":method", "GET", ":scheme", "HTTPS", ":path", "/", ":authority", "h")), served, notServed},
	{"no scheme at all", whole(pseudo(":method", "GET", ":scheme", "1:", ":path", "/", ":authority", "h")), notServed, ""},
	{"user", whole(pseudo(":method", "GET", ":scheme", "http", ":path", "/", ":authority", "u@h")), notServed, ""},
	// A server must reject an http URI without a host (RFC 9110, 4.2.1). net/http does not.
	{"empty authority", whole(pseudo(":method", "GET", ":scheme", "http", ":path", "/", ":authority", "")), notServed, served},
	{"port without a host", whole(pseudo(":method", "GET", ":scheme", "http", ":path", "/", ":authority", ":80")), notServed, served},
	{"empty host in place of an authority", whole(pseudo(":method", "GET", ":scheme", "http", ":path", "/", "host", "")), notServed, served},
	// An authority has no slash (RFC 3986, 3.2). net/http does not check.
	{"slash in an authority", whole(pseudo(":method", "GET", ":scheme", "http", ":path", "/", ":authority", "h/a")), notServed, served},
	{"host in place of an authority", whole(pseudo(":method", "GET", ":scheme", "http", ":path", "/", "host", "h")), served, ""},
	// HTTP/2 allows this request. Wandler does not support it, so that a handler always gets a host.
	{"no host", whole(pseudo(":method", "GET", ":scheme", "http", ":path", "/")), notServed, served},
	{"the same host", whole(with("host", "H")), served, ""},
	// "A server SHOULD treat a request as malformed if it contains a Host header field that identifies an
	// entity that differs". net/http does not.
	{"another host", whole(with("host", "a")), notServed, served},
	// HTTP/2 allows this request, and Wandler does not support it.
	{"CONNECT", whole(pseudo(":method", "CONNECT", ":authority", "h:80")), notServed, served},
	{"CONNECT with a path", whole(pseudo(":method", "CONNECT", ":authority", "h:80", ":scheme", "http", ":path", "/")), notServed, ""},
	// 8.1, 8.1.1
	{"content", open(with("content-length", "2")) + data(1, "ab"), served, ""},
	{"less content", open(with("content-length", "2")) + data(1, "a"), notServed, ""},
	{"more content", open(with("content-length", "2")) + data(1, "abc"), notServed, ""},
	// The content is not as long as the length says. Go 1.26 does not check this frame.
	{"no content", whole(with("content-length", "2")), notServed, served},
	{"length 0", whole(with("content-length", "0")), served, ""},
	// RFC 9110, 8.6: a recipient may refuse this request, or leave one of the two. net/http serves it, as
	// HTTP/2 allows. Wandler does not support it, so that a handler gets at most one.
	{"a length twice", open(with("content-length", "2", "content-length", "2")) + data(1, "ab"), notServed, served},
	// They cannot both be the length of the content. Go 1.26 does not compare them.
	{"two lengths", open(with("content-length", "2", "content-length", "3")) + data(1, "ab"), notServed, served},
	{"no number as a length", open(with("content-length", "+2")) + data(1, "ab"), notServed, ""},
	{"trailers", open(with()) + h2Frame(0, 0, 1, "ab") + whole(h2Block("a", "b")), served, ""},
	{"trailers without END_STREAM", open(with()) + open(h2Block("a", "b")), notServed, ""},
	{"pseudo in trailers", open(with()) + whole(h2Block(":path", "/")), notServed, ""},
	// 8.2.2 is about "connection-specific header fields". Both take it to say nothing of trailer fields,
	// which both drop.
	{"connection in trailers", open(with()) + whole(h2Block("connection", "close")), served, ""},
	{"length of content and trailers", open(with("content-length", "2")) + h2Frame(0, 0, 1, "a") + whole(h2Block("a", "b")), notServed, ""},
	// 3.4, 5.1.1
	{"stream 0", h2Frame(1, 5, 0, with()), ended, ""},
	{"stream 2", h2Frame(1, 5, 2, with()), ended, ""},
	{"stream 1 after 3", h2Frame(1, 5, 3, with()) + whole(with()), ended, ""},
	{"reserved bit", h2Frame(1, 5, 1<<31|1, with()), served, ""},
	// 5.1, 6
	{"DATA on an idle stream", data(1, "ab"), ended, ""},
	{"DATA on stream 0", data(0, "ab"), ended, ""},
	{"RST_STREAM on an idle stream", h2Frame(3, 0, 1, "\x00\x00\x00\x08"), ended, ""},
	{"RST_STREAM", open(with()) + h2Frame(3, 0, 1, "\x00\x00\x00\x08") + data(1, "ab"), notServed, ""},
	{"RST_STREAM with 3 octets", open(with()) + h2Frame(3, 0, 1, "\x00\x00\x00"), ended, ""},
	{"WINDOW_UPDATE on an idle stream", h2Frame(8, 0, 1, "\x00\x00\x00\x01"), ended, ""},
	{"WINDOW_UPDATE of 0", h2Frame(8, 0, 0, "\x00\x00\x00\x00"), ended, ""},
	{"WINDOW_UPDATE of 0 on a stream", open(with()) + h2Frame(8, 0, 1, "\x00\x00\x00\x00") + data(1, ""), notServed, ""},
	{"WINDOW_UPDATE with 3 octets", h2Frame(8, 0, 0, "\x00\x00\x01"), ended, ""},
	{"PRIORITY", h2Frame(2, 0, 1, "\x00\x00\x00\x03\x10") + whole(with()), served, ""},
	// 6.3: "a stream error (Section 5.4.2) of type FRAME_SIZE_ERROR". net/http ends the connection.
	{"PRIORITY with 4 octets", open(with()) + h2Frame(2, 0, 1, "\x00\x00\x00\x03") + data(1, ""), notServed, ended},
	{"PRIORITY on stream 0", h2Frame(2, 0, 0, "\x00\x00\x00\x03\x10"), ended, ""},
	{"PING", h2Frame(6, 0, 0, "12345678") + whole(with()), served, ""},
	{"PING with 7 octets", h2Frame(6, 0, 0, "1234567"), ended, ""},
	{"PING on a stream", h2Frame(6, 0, 1, "12345678"), ended, ""},
	{"PING that nobody asked for", h2Frame(6, 1, 0, "12345678") + whole(with()), served, ""},
	{"GOAWAY with 7 octets", h2Frame(7, 0, 0, "1234567"), ended, ""},
	{"PUSH_PROMISE", open(with()) + h2Frame(5, 4, 1, "\x00\x00\x00\x02"+with()), ended, ""},
	{"unknown type", h2Frame(0xbe, 0xff, 7, "abc") + whole(with()), served, ""},
	{"SETTINGS with 5 octets", h2Frame(4, 0, 0, "\x00\x03\x00\x00\x00"), ended, ""},
	{"SETTINGS on a stream", h2Frame(4, 0, 1, ""), ended, ""},
	{"ACK with a setting", h2Frame(4, 1, 0, "\x00\x03\x00\x00\x00\x01"), ended, ""},
	// The RFC does not say what this is. For net/http it is an error.
	{"ACK that nobody asked for", h2Frame(4, 1, 0, "") + h2Frame(4, 1, 0, "") + whole(with()), served, ended},
	{"unknown setting", h2Frame(4, 0, 0, "\xff\x03\x00\x00\x00\x01") + whole(with()), served, ""},
	{"ENABLE_PUSH = 2", h2Frame(4, 0, 0, "\x00\x02\x00\x00\x00\x02"), ended, ""},
	{"large INITIAL_WINDOW_SIZE", h2Frame(4, 0, 0, "\x00\x04\x80\x00\x00\x00"), ended, ""},
	{"small MAX_FRAME_SIZE", h2Frame(4, 0, 0, "\x00\x05\x00\x00\x3f\xff"), ended, ""},
	{"large MAX_FRAME_SIZE", h2Frame(4, 0, 0, "\x00\x05\x01\x00\x00\x00"), ended, ""},
	// 6.5.3: "The values in the SETTINGS frame MUST be processed in the order they appear". For net/http
	// it is an error, which "isn't actually in the spec", as a comment there says.
	{"a setting twice", h2Frame(4, 0, 0, strings.Repeat("\x00\x03\x00\x00\x00\x01", 2)) + whole(with()), served, ended},
	// 4.2
	{"DATA as long as it may be", open(with()) + data(1, strings.Repeat("a", 1<<14)), served, ""},
	// This does not change the state of the connection, so it is a stream error. net/http ends the
	// connection.
	{"DATA that is too long", open(with()) + data(1, strings.Repeat("a", 1<<14+1)), notServed, ended},
	{"HEADERS that are too long", whole(with() + strings.Repeat(h2Block("a", "b"), 4000)), ended, ""},
	// 6.1, 6.2
	{"padding", h2Frame(1, 0x0c, 1, "\x03"+with()+"\x00\x00\x00") + h2Frame(0, 9, 1, "\x02ab\x00\x00"), served, ""},
	{"only padding", open(with()) + h2Frame(0, 9, 1, "\x02\x00\x00"), served, ""},
	{"padding longer than DATA", open(with()) + h2Frame(0, 9, 1, "\x03ab"), ended, ""},
	// "The recipient MUST treat this as a connection error": the field block is lost, and so is the state of
	// the header compression. For net/http it is a stream error.
	{"padding longer than HEADERS", h2Frame(1, 0x0d, 1, "\xff"+with()), ended, notServed},
	// 4.2: the frame "is too small to contain mandatory frame data", which is a stream error for DATA.
	// net/http ends the connection.
	{"no length of the padding", open(with()) + h2Frame(0, 9, 1, ""), notServed, ended},
	// "A receiver is not obligated to verify padding".
	{"padding that is not 0", open(with()) + h2Frame(0, 9, 1, "\x02ab\x00\x01"), served, ""},
	{"priority in HEADERS", h2Frame(1, 0x25, 1, "\x80\x00\x00\x00\x10"+with()), served, ""},
	{"half a priority in HEADERS", h2Frame(1, 0x25, 1, "\x80\x00\x00"), ended, ""},
	// 4.3, 6.10
	{"CONTINUATION", h2Frame(1, 1, 1, with()[:9]) + h2Frame(9, 0, 1, "") + h2Frame(9, 4, 1, with()[9:]), served, ""},
	{"CONTINUATION alone", h2Frame(9, 4, 1, with()), ended, ""},
	{"CONTINUATION after the end", whole(with()) + h2Frame(9, 4, 1, ""), ended, ""},
	{"CONTINUATION of another stream", h2Frame(1, 1, 1, with()) + h2Frame(9, 4, 3, ""), ended, ""},
	{"PING in a field block", h2Frame(1, 1, 1, with()) + h2Frame(6, 0, 0, "12345678") + h2Frame(9, 4, 1, ""), ended, ""},
	{"unknown type in a field block", h2Frame(1, 1, 1, with()) + h2Frame(0xbe, 0, 1, "") + h2Frame(9, 4, 1, ""), ended, ""},
	// RFC 7541
	{"index 0", whole(with() + "\x80"), ended, ""},
	{"index of no entry", whole(with() + "\xbe"), ended, ""},
	{"index of an entry", whole(with() + "\x40\x01a\x01b" + "\xbe"), served, ""},
	{"half a field", whole(with() + "\x00\x01a"), ended, ""},
	{"table of 4096 octets", whole("\x3f\xe1\x1f" + with()), served, ""},
	{"table of 4097 octets", whole("\x3f\xe2\x1f" + with()), ended, ""},
	// RFC 7541, 4.2: a new size "MUST occur at the beginning of the first header block following the change".
	// net/http checks this only if the table has an entry.
	{"new size after a field", whole(with() + "\x20"), ended, served},
	{"new size after an entry", whole(with() + "\x40\x01a\x01b" + "\x20"), ended, ""},
	{"Huffman code", whole(with() + "\x00\x01a\x81\x1f"), served, ""},
	{"padding of a Huffman code", whole(with() + "\x00\x01a\x81\x18"), ended, ""},
	{"8 bits of padding", whole(with() + "\x00\x01a\x82\x1f\xff"), ended, ""},
	{"EOS in a Huffman code", whole(with() + "\x00\x01a\x84\xff\xff\xff\xff"), ended, ""},
	{"large integer", whole(with() + "\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\x01"), ended, ""},
}

// sendRaw sends octets that are about the stream 1, and a good request after them. It returns all that it
// has sent, and says what the server does. It waits for patience after the response to the good request, if the server has said
// nothing of the stream 1.
func (x *h2Exchange) sendRaw(octets string, patience time.Duration) (sent string, does string) {
	client, err := net.Dial("tcp", x.front.Addr().String())
	if err != nil {
		x.t.Fatal(err)
	}
	defer client.Close()
	const last = 101
	block := h2Block(":method", "GET", ":scheme", "http", ":path", "/", ":authority", "h", "x-id", "last")
	sent = "PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n" + h2Frame(4, 0, 0, "") + octets + h2Frame(1, 5, last, block)
	io.WriteString(client, sent)
	client.SetReadDeadline(time.Now().Add(10 * time.Second))
	outcome, lastServed := "", false
	for outcome == "" || !lastServed {
		frame := make([]byte, 9)
		if _, err := io.ReadFull(client, frame); err != nil {
			if lastServed {
				return sent, notServed // and the server has not said so
			}
			return sent, ended
		}
		payload := make([]byte, int(frame[1])<<8|int(frame[2]))
		if _, err := io.ReadFull(client, payload); err != nil {
			return sent, ended
		}
		stream := binary.BigEndian.Uint32(frame[5:])
		answers := frame[3] == 1 && payload[0] == 0x88 // :status 200 (RFC 7541, appendix A)
		switch {
		case frame[3] == 7: // GOAWAY
			return sent, ended
		case stream == 1 && answers:
			outcome = served
		case stream == 1 && (frame[3] == 1 || frame[3] == 3):
			outcome = notServed
		case stream == last && answers:
			lastServed = true
			client.SetReadDeadline(time.Now().Add(patience))
		}
	}
	return sent, outcome
}

// withoutNoError returns the octets that a server has sent, without RST_STREAM with NO_ERROR on the stream 1 after a
// response on it. net/http sends this frame after each response that its handler ends before all of the request has
// arrived, also after its 400 to a malformed request. The specification does not allow it then (Sends.reset), since a
// malformed request "MUST be treated as a stream error (Section 5.4.2) of type PROTOCOL_ERROR" (RFC 9113, 8.1.1).
// Whether net/http sends it depends on which is earlier, the end of the handler or the last frame of the request.
func withoutNoError(sent string) string {
	kept, hasAnswer := "", false
	for len(sent) >= 9 {
		size := 9 + int(sent[0])<<16 + int(sent[1])<<8 + int(sent[2])
		if size > len(sent) {
			break
		}
		frame := sent[:size]
		sent = sent[size:]
		if hasAnswer && frame == h2Frame(3, 0, 1, "\x00\x00\x00\x00") {
			continue
		}
		if frame[3] == 1 && binary.BigEndian.Uint32([]byte(frame[5:9])) == 1 {
			hasAnswer = true
		}
		kept += frame
	}
	return kept + sent
}

func TestH2Malformed(t *testing.T) {
	modelPath(t)
	for _, c := range malformedCases {
		t.Run(c.name, func(t *testing.T) {
			x := startH2(t, nil)
			x.server.ErrorLog = log.New(io.Discard, "", 0)
			x.handlers["1"], x.handlers["last"] = answer(200, ""), answer(200, "")
			patience := 20 * time.Millisecond
			if c.want == served {
				patience = 10 * time.Second
			}
			sent, does := x.sendRaw(c.sent, patience)
			said, read, lastServed := notServed, "", false
			// A server that ends the connection may do so before x has passed on all that the client has sent.
			// The specification is asked about all of it. See record: the server may have known less.
			answers := ""
			for _, e := range x.stop() {
				if e.sent {
					answers += string(e.octets)
				}
			}
			asked := answers
			if c.want == notServed {
				asked = withoutNoError(answers)
			}
			history := []h2Event{{connection: 1, octets: []byte(sent)}, {connection: 1, sent: true, octets: []byte(asked)}}
			for _, e := range askHistories(t, large, history)[0] {
				switch {
				case e.kind == "junk" && c.want != ended:
					t.Errorf("the server has sent what it may not send: %x", answers)
				case e.kind == "req" && e.id == "1":
					said, read = served, e.text
				case e.kind == "req" && e.id == "last":
					lastServed = true
				}
			}
			if !lastServed {
				said = ended
			}
			x.mu.Lock() // stop does not wait for the handlers.
			got, whole := x.requests["1"]
			x.mu.Unlock()
			if does == served && !whole {
				does = notServed // The handler could not read all of the request.
			} else if does == served && read != "" && got != read {
				t.Error("the requests are not the same")
			}
			if said != c.want || does != c.want && does != c.other {
				t.Errorf("the specification: %s, want %s\nnet/http: %s, want that or %q\nas the specification reads it:\n%s\nas net/http does:\n%s",
					said, c.want, does, c.other, read, got)
			}
		})
	}
}
