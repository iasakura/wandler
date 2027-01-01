package wandler

import (
	"bufio"
	"encoding/hex"
	"fmt"
	"math/rand"
	"os"
	"os/exec"
	"strings"
	"testing"
)

// parseRequest reads the first request of a stream that arrives in these pieces. It returns the
// verdict, the request if there is one, and the bytes after it.
func parseRequest(pieces ...string) (uint64, *Request, string) {
	in := &requestReader{}
	for i, piece := range pieces {
		in.add(piece)
		verdict, r := in.next()
		if verdict != needMore {
			return verdict, r, string(in.buf) + strings.Join(pieces[i+1:], "")
		}
	}
	return needMore, nil, ""
}

// The same cases as Wandler/Http/Tests.lean.
func TestParseRequest(t *testing.T) {
	const get = "GET /a HTTP/1.1\r\nHost: x\r\n\r\n"
	const chunked = "POST / HTTP/1.1\r\nHost: x\r\nTransfer-Encoding: Chunked\r\n\r\n"
	for _, c := range []struct {
		in      string
		verdict uint64
		rest    string
	}{
		{get, complete, ""},
		{get + "GET", complete, "GET"},
		{"GET /a HTTP/1.1\r\nHost: x\r\n", needMore, ""},
		{"POST / HTTP/1.1\r\nHost: x\r\nContent-Length: 3\r\n\r\nab", needMore, ""},
		{"POST / HTTP/1.1\r\nHost: x\r\nContent-Length: 3\r\n\r\nabcd", complete, "d"},
		{"POST / HTTP/1.1\r\nHost: x\r\nContent-Length: 3\r\nContent-Length: 4\r\n\r\n", refused, ""},
		{"POST / HTTP/1.1\r\nHost: x\r\nContent-Length: 3\r\nTransfer-Encoding: chunked\r\n\r\n", refused, ""},
		{chunked + "3\r\nabc\r\n0\r\n\r\nrest", complete, "rest"},
		{chunked + "3\r\nabc\r\nA\r\n0123456789\r\n000\r\n\r\n", complete, ""},
		{chunked + "0\r\n\r\n", complete, ""},
		{chunked + "3\r\nabc\r\n0\r\n", needMore, ""},
		{chunked + "3\r\nab", needMore, ""},
		{chunked + "3", needMore, ""},
		{chunked + "3\r\nabcd\r\n0\r\n\r\n", refused, ""},
		{chunked + "3;a=b\r\nabc\r\n0\r\n\r\n", refused, ""},
		{chunked + "0\r\nX: y\r\n\r\n", refused, ""},
		{chunked + "g\r\n", refused, ""},
		{chunked + "\r\n", refused, ""},
		{chunked + "00000000000000003\r\nabc\r\n0\r\n\r\n", refused, ""},
		{"POST / HTTP/1.1\r\nHost: x\r\nTransfer-Encoding: gzip, chunked\r\n\r\n0\r\n\r\n", refused, ""},
		{"POST / HTTP/1.0\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n", refused, ""},
		{"POST / HTTP/1.1\r\nHost: x\r\nContent-Length: +3\r\n\r\n", refused, ""},
		{"GET / HTTP/1.1\r\nHost: x\nX: y\r\n\r\n", refused, ""},
		{"GET / HTTP/1.1\r\nHost : x\r\n\r\n", refused, ""},
		{"GET / HTTP/1.1\r\n\r\n", refused, ""},
		{"GET / HTTP/1.1\r\nHost: x\r\nhost: y\r\n\r\n", refused, ""},
		{"GET / HTTP/1.0\r\nHost: x\r\n\r\n", complete, ""},
		{"GET / HTTP/1.0\r\n\r\n", complete, ""},
		{"GET / HTTP/1.0\r\nHost: x\r\nHost: x\r\n\r\n", refused, ""},
		{"GET / HTTP/1.2\r\nHost: x\r\n\r\n", refused, ""},
		{"GET  HTTP/1.1\r\nHost: x\r\n\r\n", refused, ""},
		{"HEAD / HTTP/1.1\r\nHost: x\r\n\r\n", complete, ""},
		{"CONNECT x:443 HTTP/1.1\r\nHost: x\r\n\r\n", refused, ""},
		{"GET / HTTP/1.1\r\nHost: a b/c@@\r\n\r\n", refused, ""},
		{"GET / HTTP/1.1\r\nHost: x:port\r\n\r\n", refused, ""},
		{"GET foo HTTP/1.1\r\nHost: x\r\n\r\n", refused, ""},
		{"GET /%zz HTTP/1.1\r\nHost: x\r\n\r\n", refused, ""},
		{"GET * HTTP/1.1\r\nHost: x\r\n\r\n", refused, ""},
		{"GET / HTTP/1.1\r\nHost: [::1]:8080\r\n\r\n", refused, ""},
		{"OPTIONS * HTTP/1.1\r\nHost: x\r\n\r\n", complete, ""},
		{"GET /a/b;c=1?d=%20e&f HTTP/1.1\r\nHost: example.com:8080\r\n\r\n", complete, ""},
		{"GET http://user@example.com:8080/a?b=c HTTP/1.1\r\nHost: example.com:8080\r\n\r\n", complete, ""},
		{"GET / HTTP/1.1\r\nHost:\r\n\r\n", complete, ""},
		{"GET / HTTP/1.1\r\nHost: 127.0.0.1\r\n\r\n", complete, ""},
	} {
		verdict, _, rest := parseRequest(c.in)
		if verdict == refused {
			rest = ""
		}
		if verdict != c.verdict || rest != c.rest {
			t.Errorf("parseRequest(%q) = %d, rest %q; want %d, rest %q", c.in, verdict, rest, c.verdict, c.rest)
		}
	}
}

func TestLimits(t *testing.T) {
	head := "GET / HTTP/1.1\r\nHost: x\r\nX: "
	atLimit := head + strings.Repeat("a", int(maxHead)-len(head)-4) + "\r\n\r\n"
	if v, _, _ := parseRequest(atLimit); v != complete {
		t.Errorf("a head of maxHead bytes: verdict %d", v)
	}
	if v, _, _ := parseRequest(atLimit[:len(atLimit)-4] + "a\r\n\r\n"); v != refused {
		t.Errorf("a head of maxHead+1 bytes: verdict %d", v)
	}
	if v, _, _ := parseRequest(strings.Repeat("a", int(maxHead))); v != refused {
		t.Errorf("maxHead bytes without an empty line: verdict %d", v)
	}
	post := "POST / HTTP/1.1\r\nHost: x\r\nContent-Length: %d\r\n\r\n"
	if v, _, _ := parseRequest(fmt.Sprintf(post, maxBody)); v != needMore {
		t.Errorf("a body of maxBody bytes: verdict %d", v)
	}
	if v, _, _ := parseRequest(fmt.Sprintf(post, maxBody+1)); v != refused {
		t.Errorf("a body of maxBody+1 bytes: verdict %d", v)
	}
	if v, _, _ := parseRequest(strings.Replace(post, "%d", "18446744073709551617", 1)); v != refused {
		t.Errorf("a length that overflows 64 bits: verdict %d", v)
	}
	chunked := "POST / HTTP/1.1\r\nHost: x\r\nTransfer-Encoding: chunked\r\n\r\n"
	half := fmt.Sprintf("%x\r\n%s\r\n", maxBody/2, strings.Repeat("a", int(maxBody/2)))
	if v, r, _ := parseRequest(chunked + half + half + "0\r\n\r\n"); v != complete || uint64(len(r.Body)) != maxBody {
		t.Errorf("chunks of maxBody bytes: verdict %d", v)
	}
	if v, _, _ := parseRequest(chunked + half + half + "1\r\n"); v != refused {
		t.Errorf("chunks of maxBody+1 bytes: verdict %d", v)
	}
	if v, _, _ := parseRequest(chunked + "ffffffffffffffff\r\n"); v != refused {
		t.Errorf("a chunk of 2^64-1 bytes: verdict %d", v)
	}
}

// askModel sends queries to the Lean definitions (lake build model) and returns the answers.
func askModel(t *testing.T, queries []string) []string {
	path := os.Getenv("WANDLER_MODEL")
	if path == "" {
		t.Skip("set WANDLER_MODEL to .lake/build/bin/model to compare with the Lean definitions")
	}
	cmd := exec.Command(path)
	cmd.Stdin = strings.NewReader(strings.Join(queries, "\n") + "\n")
	out, err := cmd.Output()
	if err != nil {
		t.Fatal(err)
	}
	var answers []string
	s := bufio.NewScanner(strings.NewReader(string(out)))
	s.Buffer(nil, 1<<24)
	for s.Scan() {
		answers = append(answers, s.Text())
	}
	if len(answers) != len(queries) {
		t.Fatalf("%d answers to %d queries", len(answers), len(queries))
	}
	return answers
}

func hx(s string) string { return hex.EncodeToString([]byte(s)) }

func describe(pieces ...string) string {
	verdict, r, rest := parseRequest(pieces...)
	switch verdict {
	case needMore:
		return "more"
	case refused:
		return "bad"
	}
	var fields []string
	for _, f := range r.Fields {
		fields = append(fields, hx(f.Name)+":"+hx(f.Value))
	}
	return fmt.Sprintf("done %s %s %s %s %s %t %s",
		hx(r.Method), hx(r.Target), strings.Join(fields, ","), hx(r.Body), hx(rest), wantsClose(r), hx(r.Proto))
}

// randomRequest is a request made of pieces, then damaged a little. In half of them most pieces
// are the first choice, which is a right one.
func randomRequest(rng *rand.Rand) string {
	tame := rng.Intn(2) == 0
	pick := func(s ...string) string {
		if tame && rng.Intn(20) > 0 {
			return s[0]
		}
		return s[rng.Intn(len(s))]
	}
	var b strings.Builder
	b.WriteString(pick("GET", "GET", "POST", "PUT", "M-SEARCH", "HEAD", "CONNECT", "", "G T"))
	b.WriteString(pick(" ", " ", " ", " ", "  ", "\t"))
	b.WriteString(pick("/", "/a/b?c=d", "*", "http://x/", "", "/\x7f", "/\xc3\xa9", "/%41%zz", "/a?b?c#d",
		"http://u:p@x:80/a?b", "http://[::1]/", "foo", "//x/y", "a:b", "http:", "http://x:y/", "/%4"))
	b.WriteString(pick(" HTTP/1.1", " HTTP/1.1", " HTTP/1.1", " HTTP/1.1", " HTTP/1.0", " HTTP/1.1 ", ""))
	b.WriteString(pick("\r\n", "\r\n", "\r\n", "\r\n", "\n"))
	if rng.Intn(10) > 0 {
		b.WriteString(pick("Host: x\r\n", "host:x\r\n", "HOST: \t x \r\n", "Host: x:80\r\n", "Host:\r\n",
			"Host: a b\r\n", "Host: x:y\r\n", "Host: [::1]\r\n", "Host: a@b\r\n", "Host: %41.b\r\n", "Host: x:\r\n"))
	}
	if rng.Intn(2) == 0 {
		b.WriteString(pick("Content-Length: 3\r\n", "CONTENT-LENGTH:0\r\n", "Content-Length: 1 \t\r\n"))
	}
	if rng.Intn(4) == 0 {
		b.WriteString(pick("Connection: close\r\n", "connection: CLOSE\r\n", "Connection: closed\r\n"))
	}
	for range rng.Intn(4) {
		b.WriteString(pick("X-Y", "Content-Length", "content-length", "Transfer-Encoding", "Connection",
			"Connection", "X-Y", "X Y", "", "Host", "X\x00"))
		b.WriteString(pick(":", ":", ": ", ": ", ":\t ", " :", ""))
		b.WriteString(pick("a b", "0", "1", "3", "007", "10", "", "-1", "1 ", "close", "Close", "keep-alive",
			"chunked", "a:b", "\xff", "\x01", "1048577"))
		b.WriteString(pick("\r\n", "\r\n", "\r\n", "\r\n", "\r\n", "\r\n", "\n", "\r", "\r\r\n", "\r\n "))
	}
	if rng.Intn(4) == 0 {
		b.WriteString(pick("Transfer-Encoding: chunked\r\n", "transfer-encoding:CHUNKED\r\n",
			"Transfer-Encoding: chunked \r\n", "Transfer-Encoding: gzip\r\n", "Transfer-Encoding: chunked, chunked\r\n"))
	}
	b.WriteString("\r\n")
	for range rng.Intn(3) {
		b.WriteString(pick("3\r\nabc\r\n", "3\r\nabc\r\n", "A\r\n0123456789\r\n", "a\r\n0123456789\r\n", "003\r\nabc\r\n",
			"3\r\nabcd\r\n", "3;x\r\nabc\r\n", "3\nabc\r\n", "g\r\n", "\r\n", "11111111111111111\r\n", "3\r\nab"))
	}
	b.WriteString(pick("0\r\n\r\n", "0\r\n\r\n", "000\r\n\r\n", "", "0\r\n", "0\r\nX: y\r\n\r\n", "0\r\r\n", "0;x\r\n\r\n"))
	b.WriteString(pick("abc", "", "a", "abcdefghijklmnop", "GET / HTTP/1.1\r\nHost: x\r\n\r\n"))
	s := []byte(b.String())
	switch rng.Intn(9) {
	case 0:
		s = s[:rng.Intn(len(s)+1)]
	case 1:
		s[rng.Intn(len(s))] = byte(rng.Intn(256))
	case 2:
		i := rng.Intn(len(s))
		s = append(s[:i], s[i+1:]...)
	}
	return string(s)
}

// randomPieces cuts s at up to three places.
func randomPieces(rng *rand.Rand, s string) []string {
	var pieces []string
	for range rng.Intn(4) {
		i := rng.Intn(len(s) + 1)
		pieces = append(pieces, s[:i])
		s = s[i:]
	}
	return append(pieces, s)
}

func TestParseAgreesWithModel(t *testing.T) {
	rng := rand.New(rand.NewSource(1))
	inputs := make([]string, 200000)
	queries := make([]string, len(inputs))
	for i := range inputs {
		inputs[i] = randomRequest(rng)
		queries[i] = "parse " + hx(inputs[i])
	}
	verdicts := map[string]int{}
	for i, want := range askModel(t, queries) {
		pieces := randomPieces(rng, inputs[i])
		got := describe(pieces...)
		if got != want {
			t.Fatalf("parseRequest(%q)\n   Go: %s\n Lean: %s", pieces, got, want)
		}
		verdicts[strings.Fields(want)[0]]++
	}
	t.Log("verdicts:", verdicts)
	for _, v := range []string{"more", "bad", "done"} {
		if verdicts[v] < len(inputs)/50 {
			t.Errorf("only %d inputs are %q: the comparison says little about it", verdicts[v], v)
		}
	}
}

// randomField is a field that a handler may try to add. About half of them are refused.
func randomField(rng *rand.Rand) Field {
	names := []string{"Set-Cookie", "X-Y", "WWW-Authenticate", "x", "content-length", "Content-Length",
		"TRANSFER-ENCODING", "Connection", "Connections", "", "X Y", "X:", "\r\nX"}
	values := []string{"a=1; Path=/", "", "Basic realm=\"x\"", "a:b", "\xff", "a\tb", " a", "a ", "\t", "a\r\nX: b",
		"a\nb", "\x7f"}
	pick := func(s []string) string {
		if rng.Intn(2) == 0 {
			return s[rng.Intn(4)]
		}
		return s[rng.Intn(len(s))]
	}
	return Field{Name: pick(names), Value: pick(values)}
}

func TestLower(t *testing.T) {
	for _, test := range [][2]string{
		{"", ""}, {"Set-Cookie", "set-cookie"}, {"WWW-Authenticate", "www-authenticate"},
		{"AZ@[`az{0-9", "az@[`az{0-9"}, {"\xc9\x00 \r\n", "\xc9\x00 \r\n"},
	} {
		if got := lower(test[0]); got != test[1] {
			t.Errorf("lower(%q) = %q", test[0], got)
		}
	}
}

func TestRenderAgreesWithModel(t *testing.T) {
	rng := rand.New(rand.NewSource(2))
	var got, queries []string
	for range 20000 {
		status := uint64(200 + rng.Intn(400))
		if rng.Intn(4) == 0 {
			status = []uint64{204, 304}[rng.Intn(2)]
		}
		body := strings.Repeat("x", rng.Intn(1200))
		if rng.Intn(4) == 0 {
			body = ""
		}
		closing := rng.Intn(2) == 0
		headOnly := rng.Intn(4) == 0
		var fields []Field
		var hexed []string
		valid := !noBody(status) || body == ""
		for range rng.Intn(4) {
			f := randomField(rng)
			// AddHeader keeps a name in lower case. Some names stay as they are here, to
			// compare what the model says of them.
			if rng.Intn(4) != 0 {
				f.Name = lower(f.Name)
			}
			fields = append(fields, f)
			hexed = append(hexed, hx(f.Name)+":"+hx(f.Value))
			valid = valid && isAddable(f) && lower(f.Name) == f.Name
		}
		answer := "invalid"
		if valid {
			answer = hx(renderResponse(status, fields, []byte(body), closing, headOnly))
		}
		got = append(got, answer)
		queries = append(queries, fmt.Sprintf("render %d %s %s %t %t", status, strings.Join(hexed, ","), hx(body), closing, headOnly))
	}
	invalid := 0
	for i, want := range askModel(t, queries) {
		if got[i] != want {
			t.Fatalf("%s\n   Go: %s\n Lean: %s", queries[i], got[i], want)
		}
		if want == "invalid" {
			invalid++
		}
	}
	t.Log("invalid:", invalid)
	if invalid < len(queries)/10 || invalid > len(queries)*9/10 {
		t.Errorf("%d of %d responses are invalid: the comparison says little about the others", invalid, len(queries))
	}
}
