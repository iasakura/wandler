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
	return parseWith(Config{}, pieces...)
}

// parseWith is parseRequest for a server with this Config.
func parseWith(config Config, pieces ...string) (uint64, *Request, string) {
	in := newReader(config.withDefaults())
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
		{"POST / HTTP/1.1\r\nHost: x\r\nContent-Length: 3\r\nContent-Length: 4\r\n\r\n", malformed, ""},
		{"POST / HTTP/1.1\r\nHost: x\r\nContent-Length: 3\r\nTransfer-Encoding: chunked\r\n\r\n", malformed, ""},
		{chunked + "3\r\nabc\r\n0\r\n\r\nrest", complete, "rest"},
		{chunked + "3\r\nabc\r\nA\r\n0123456789\r\n000\r\n\r\n", complete, ""},
		{chunked + "0\r\n\r\n", complete, ""},
		{chunked + "3\r\nabc\r\n0\r\n", needMore, ""},
		{chunked + "3\r\nab", needMore, ""},
		{chunked + "3", needMore, ""},
		{chunked + "3\r\nabcd\r\n0\r\n\r\n", malformed, ""},
		{chunked + "3;a=b\r\nabc\r\n0\r\n\r\n", complete, ""},
		{chunked + "3 ;\ta = \"b;\\\"\" ;c\r\nabc\r\n0;d\r\n\r\nrest", complete, "rest"},
		{chunked + "3;\r\nabc\r\n0\r\n\r\n", malformed, ""},
		{chunked + "3 \r\nabc\r\n0\r\n\r\n", malformed, ""},
		{chunked + "3;a=\"b\r\nabc\r\n0\r\n\r\n", malformed, ""},
		{chunked + "3;a=b", needMore, ""},
		{chunked + "0\r\nX: y\r\n\r\n", complete, ""},
		{chunked + "0\r\nX: y\r\nContent-Length: 9\r\n\r\nrest", complete, "rest"},
		{chunked + "0\r\nX: y\r\n", needMore, ""},
		{chunked + "0\r\nX y\r\n\r\n", malformed, ""},
		{chunked + "g\r\n", malformed, ""},
		{chunked + "\r\n", malformed, ""},
		{chunked + "00000000000000003\r\nabc\r\n0\r\n\r\n", complete, ""},
		{"POST / HTTP/1.1\r\nHost: x\r\nTransfer-Encoding: gzip, chunked\r\n\r\n0\r\n\r\n", malformed, ""},
		{"POST / HTTP/1.0\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n", malformed, ""},
		{"POST / HTTP/1.1\r\nHost: x\r\nContent-Length: +3\r\n\r\n", malformed, ""},
		{"GET / HTTP/1.1\r\nHost: x\nX: y\r\n\r\n", malformed, ""},
		{"GET / HTTP/1.1\r\nHost : x\r\n\r\n", malformed, ""},
		{"GET / HTTP/1.1\r\n\r\n", malformed, ""},
		{"GET / HTTP/1.1\r\nHost: x\r\nhost: y\r\n\r\n", malformed, ""},
		{"GET / HTTP/1.0\r\nHost: x\r\n\r\n", complete, ""},
		{"GET / HTTP/1.0\r\n\r\n", complete, ""},
		{"GET / HTTP/1.0\r\nHost: x\r\nHost: x\r\n\r\n", malformed, ""},
		{"GET / HTTP/1.2\r\nHost: x\r\n\r\n", malformed, ""},
		{"GET  HTTP/1.1\r\nHost: x\r\n\r\n", malformed, ""},
		{"HEAD / HTTP/1.1\r\nHost: x\r\n\r\n", complete, ""},
		{"CONNECT x:443 HTTP/1.1\r\nHost: x\r\n\r\n", malformed, ""},
		{"GET / HTTP/1.1\r\nHost: a b/c@@\r\n\r\n", malformed, ""},
		{"GET / HTTP/1.1\r\nHost: x:port\r\n\r\n", malformed, ""},
		{"GET foo HTTP/1.1\r\nHost: x\r\n\r\n", malformed, ""},
		{"GET /%zz HTTP/1.1\r\nHost: x\r\n\r\n", malformed, ""},
		{"GET * HTTP/1.1\r\nHost: x\r\n\r\n", malformed, ""},
		{"GET / HTTP/1.1\r\nHost: [::1]:8080\r\n\r\n", complete, ""},
		{"GET http://[2001:db8::1]:80/a HTTP/1.1\r\nHost: [2001:db8::1]:80\r\n\r\n", complete, ""},
		{"GET / HTTP/1.1\r\nHost: [::1\r\n\r\n", malformed, ""},
		{"GET / HTTP/1.1\r\nHost: [1::2::3]\r\n\r\n", malformed, ""},
		{"GET http://[::1]x/ HTTP/1.1\r\nHost: x\r\n\r\n", malformed, ""},
		{"GET /[::1] HTTP/1.1\r\nHost: x\r\n\r\n", malformed, ""},
		{"OPTIONS * HTTP/1.1\r\nHost: x\r\n\r\n", complete, ""},
		{"GET /a/b;c=1?d=%20e&f HTTP/1.1\r\nHost: example.com:8080\r\n\r\n", complete, ""},
		{"GET http://user@example.com:8080/a?b=c HTTP/1.1\r\nHost: example.com:8080\r\n\r\n", malformed, ""},
		{"GET http://x/ HTTP/1.1\r\n\r\n", malformed, ""},
		{"GET http://x/ HTTP/1.1\r\nHost: a b\r\n\r\n", malformed, ""},
		{"GET http://x/ HTTP/1.1\r\nHost: x\r\nHost: x\r\n\r\n", malformed, ""},
		{"GET / HTTP/1.1\r\nHost:\r\n\r\n", complete, ""},
		{"GET / HTTP/1.1\r\nHost: 127.0.0.1\r\n\r\n", complete, ""},
	} {
		verdict, _, rest := parseRequest(c.in)
		if verdict != needMore && verdict != complete {
			rest = ""
		}
		if verdict != c.verdict || rest != c.rest {
			t.Errorf("parseRequest(%q) = %d, rest %q; want %d, rest %q", c.in, verdict, rest, c.verdict, c.rest)
		}
	}
}

func TestIsHostPort(t *testing.T) {
	for _, s := range []string{
		"[::1]:8080", "[::]", "[1:2:3:4:5:6:7:8]", "[1:2:3:4:5:6:1.2.3.4]", "[::ffff:127.0.0.1]:", "[1::]",
		"[1:2:3:4:5:6:7::]", "[::2:3:4:5:6:7:8]", "[ABCD::ef01]", "[v1.a:b]", "[VF.x]",
	} {
		if !isHostPort(s) {
			t.Errorf("isHostPort(%q) = false", s)
		}
	}
	for _, s := range []string{
		"[", "[]", "[:]", "[:::]", "[1::2::3]", "[1:2:3:4:5:6:7]", "[1:2:3:4:5:6:7:8:9]",
		"[1:2:3:4::5:6:7:8]", "[1.2.3.4]", "[1.2.3.4::]", "[::1.2.3.256]", "[::01.2.3.4]", "[::1.2.3]",
		"[::12345]", "[::g]", "[::1]x", "[::1]:x", "[v.a]", "[v1.]", "[v1.%41]", "[fe80::1%25en0]", "x[::1]",
	} {
		if isHostPort(s) {
			t.Errorf("isHostPort(%q) = true", s)
		}
	}
}

func TestLimits(t *testing.T) {
	head := "GET / HTTP/1.1\r\nHost: x\r\nX: "
	atLimit := head + strings.Repeat("a", int(defaultMaxHead)-len(head)-4) + "\r\n\r\n"
	if v, _, _ := parseRequest(atLimit); v != complete {
		t.Errorf("a head of defaultMaxHead bytes: verdict %d", v)
	}
	if v, _, _ := parseRequest(atLimit[:len(atLimit)-4] + "a\r\n\r\n"); v != headTooLong {
		t.Errorf("a head of defaultMaxHead+1 bytes: verdict %d", v)
	}
	if v, _, _ := parseRequest(strings.Repeat("a", int(defaultMaxHead))); v != needMore {
		t.Errorf("defaultMaxHead bytes without an empty line: verdict %d", v)
	}
	if v, _, _ := parseRequest(strings.Repeat("a", int(defaultMaxHead)+1)); v != headTooLong {
		t.Errorf("defaultMaxHead+1 bytes without an empty line: verdict %d", v)
	}
	post := "POST / HTTP/1.1\r\nHost: x\r\nContent-Length: %d\r\n\r\n"
	if v, _, _ := parseRequest(fmt.Sprintf(post, defaultMaxBody)); v != needMore {
		t.Errorf("a body of defaultMaxBody bytes: verdict %d", v)
	}
	if v, _, _ := parseRequest(fmt.Sprintf(post, defaultMaxBody+1)); v != bodyTooLong {
		t.Errorf("a body of defaultMaxBody+1 bytes: verdict %d", v)
	}
	if v, _, _ := parseRequest(strings.Replace(post, "%d", "18446744073709551617", 1)); v != bodyTooLong {
		t.Errorf("a length that overflows 64 bits: verdict %d", v)
	}
	// A limit near 2^64 does not overflow.
	most := Config{MaxBody: 1<<64 - 1}
	if v, _, _ := parseWith(most, strings.Replace(post, "%d", "18446744073709551615", 1)); v != needMore {
		t.Errorf("a body of 2^64-1 bytes, which are allowed: verdict %d", v)
	}
	if v, _, _ := parseWith(most, strings.Replace(post, "%d", "18446744073709551616", 1)); v != bodyTooLong {
		t.Errorf("a body of 2^64 bytes: verdict %d", v)
	}
	if v, _, _ := parseWith(Config{MaxBody: 5}, strings.Replace(post, "%d", "7", 1)); v != bodyTooLong {
		t.Errorf("a body of 7 bytes, where 5 are allowed: verdict %d", v)
	}
	chunked := "POST / HTTP/1.1\r\nHost: x\r\nTransfer-Encoding: chunked\r\n\r\n"
	half := fmt.Sprintf("%x\r\n%s\r\n", defaultMaxBody/2, strings.Repeat("a", int(defaultMaxBody/2)))
	if v, r, _ := parseRequest(chunked + half + half + "0\r\n\r\n"); v != complete || uint64(len(r.Body)) != defaultMaxBody {
		t.Errorf("chunks of defaultMaxBody bytes: verdict %d", v)
	}
	if v, _, _ := parseRequest(chunked + half + half + "1\r\n"); v != bodyTooLong {
		t.Errorf("chunks of defaultMaxBody+1 bytes: verdict %d", v)
	}
	if v, _, _ := parseRequest(chunked + "ffffffffffffffff\r\n"); v != bodyTooLong {
		t.Errorf("a chunk of 2^64-1 bytes: verdict %d", v)
	}
	for _, size := range []string{"fffffffffffffffe", "ffffffffffffffff"} {
		if v, _, _ := parseWith(most, chunked+size+"\r\nabc"); v != needMore {
			t.Errorf("a chunk of 0x%s bytes, which are allowed: verdict %d", size, v)
		}
	}
	if v, _, _ := parseWith(most, chunked+"1\r\na\r\nffffffffffffffff\r\n"); v != bodyTooLong {
		t.Errorf("chunks of 2^64 bytes: verdict %d", v)
	}
	if v, _, _ := parseWith(most, chunked+"10000000000000000\r\n"); v != bodyTooLong {
		t.Errorf("a chunk of 2^64 bytes: verdict %d", v)
	}
	if v, _, _ := parseRequest(chunked + "10000000000000003\r\nabc\r\n0\r\n\r\n"); v != bodyTooLong {
		t.Errorf("a chunk of 2^64+3 bytes: verdict %d", v)
	}
	// A head or a line that is no part of a request is malformed, if it is not too long.
	if v, _, _ := parseWith(Config{MaxHead: 10}, "nonsense\r\n\r\n"); v != headTooLong {
		t.Errorf("nonsense of 12 bytes, where 10 are allowed: verdict %d", v)
	}
	if v, _, _ := parseRequest(strings.Replace(post, "%d", "9999999\r\nX y", 1)); v != malformed {
		t.Errorf("a malformed head that says that the body is too long: verdict %d", v)
	}
	if v, _, _ := parseWith(Config{MaxOverhead: 4}, chunked+"1\r\nabc"); v != malformed {
		t.Errorf("a chunk without its CRLF, and no room for it: verdict %d", v)
	}
	if v, _, _ := parseWith(Config{MaxOverhead: 4}, chunked+"1\r\na\r\n"); v != bodyTooLong {
		t.Errorf("5 bytes that are not data, where 4 are allowed: verdict %d", v)
	}
	// each body has overhead bytes that are not data
	for _, body := range []func(overhead int) string{
		func(overhead int) string { return "0;" + strings.Repeat("a", overhead-6) + "\r\n\r\n" },
		func(overhead int) string { return "0\r\n" + strings.Repeat("a", overhead-8) + ":\r\n\r\n" },
		func(overhead int) string { return strings.Repeat("0", overhead-4) + "\r\n\r\n" },
		func(overhead int) string {
			n := (overhead - 20) / 5
			return strings.Repeat("1\r\na\r\n", n) + "0;" + strings.Repeat("a", overhead-6-5*n) + "\r\n\r\n"
		},
		func(overhead int) string { return "1;" + strings.Repeat("a", overhead-11) + "\r\na\r\n0\r\n\r\n" },
	} {
		if v, _, rest := parseRequest(chunked + body(int(defaultMaxOverhead)) + "rest"); v != complete || rest != "rest" {
			t.Errorf("a body with defaultMaxOverhead bytes that are not data: verdict %d", v)
		}
		if v, _, _ := parseRequest(chunked + body(int(defaultMaxOverhead)+1)); v != bodyTooLong {
			t.Errorf("a body with defaultMaxOverhead+1 bytes that are not data: verdict %d", v)
		}
	}
	if v, _, _ := parseRequest(chunked + "0;" + strings.Repeat("a", int(defaultMaxOverhead)-3)); v != needMore {
		t.Errorf("a line of defaultMaxOverhead-1 bytes that has not ended: verdict %d", v)
	}
	if v, _, _ := parseRequest(chunked + "0;" + strings.Repeat("a", int(defaultMaxOverhead)-2)); v != bodyTooLong {
		t.Errorf("a line of defaultMaxOverhead bytes that has not ended: verdict %d", v)
	}
}

// The trailer fields of a request are not among its fields.
func TestTrailersAreDropped(t *testing.T) {
	_, r, _ := parseRequest("POST / HTTP/1.1\r\nHost: x\r\nTransfer-Encoding: chunked\r\n\r\n" +
		"3;a=b\r\nabc\r\n0\r\nHost: y\r\nX: z\r\n\r\n")
	if r == nil || len(r.Fields) != 2 || r.Fields[0].Value != "x" || r.Body != "abc" {
		t.Errorf("the request is %+v", r)
	}
}

func TestIsChunkExt(t *testing.T) {
	for _, s := range []string{
		"", ";a", ";a=b", " ; a = b", ";a;b;c=1", ";a=\"x y;\\\" z\"", ";a=\"\"", ";a=\"\";b", ";a=b \t;c",
		";a=\"\\\\\"", ";a=\"\xff\"",
	} {
		if !isChunkExt(s) {
			t.Errorf("isChunkExt(%q) = false", s)
		}
	}
	for _, s := range []string{
		" ", ";", ";a ", ";a=", ";=b", ";a=\"", ";a=\"x", ";a=\"x\"y", ";a=b c", "a", ";a b", ";a=\"\\",
		";a=\"\x01\"", ";a=\"\\\x01\"", ";a;", ";a=b ", ";a=\"\" ", ";a=\xff",
	} {
		if isChunkExt(s) {
			t.Errorf("isChunkExt(%q) = true", s)
		}
	}
}

// modelPath is the program with the Lean definitions (lake build model). Without one the test is skipped.
func modelPath(t *testing.T) string {
	path := os.Getenv("WANDLER_MODEL")
	if path == "" {
		t.Skip("set WANDLER_MODEL to .lake/build/bin/model to compare with the Lean definitions")
	}
	return path
}

// askModel sends queries to the Lean definitions and returns the answers.
func askModel(t *testing.T, queries []string) []string {
	cmd := exec.Command(modelPath(t))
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

// parseQuery asks the model for what describe computes.
func parseQuery(config Config, s string) string {
	return fmt.Sprintf("parse %d %d %d %s", config.MaxHead, config.MaxBody, config.MaxOverhead, hx(s))
}

// verdictOf is the verdict in an answer of the model. A refusal has its status.
func verdictOf(answer string) string {
	words := strings.Fields(answer)
	if words[0] == "bad" {
		return answer
	}
	return words[0]
}

func describe(config Config, pieces ...string) string {
	verdict, r, rest := parseWith(config, pieces...)
	if verdict == needMore {
		return "more"
	}
	if verdict != complete {
		return fmt.Sprintf("bad %d", verdict)
	}
	var fields []string
	for _, f := range r.Fields {
		fields = append(fields, hx(f.Name)+":"+hx(f.Value))
	}
	return fmt.Sprintf("done %s %s %s %s %s %t %s",
		hx(r.Method), hx(r.Target), strings.Join(fields, ","), hx(r.Body), hx(rest), wantsClose(r), hx(r.Proto))
}

// randomAddress is the address of a host in brackets, valid or nearly so: groups of a right or
// wrong number, with colons between them.
func randomAddress(rng *rand.Rand) string {
	groups := []string{"0", "1", "ab", "CDEF", "12ab", "ffff"}
	n := rng.Intn(9)
	if rng.Intn(3) == 0 {
		n = 8
	}
	empty := -1
	if n < 8 && rng.Intn(8) > 0 {
		empty = rng.Intn(n + 1)
	}
	var b strings.Builder
	for i := range n {
		if i == empty {
			b.WriteString("::")
		} else if i > 0 {
			b.WriteString(":")
		}
		switch rng.Intn(40) {
		case 0:
			b.WriteString([]string{"", "12345", "g", "%25", "1.2.3.4"}[rng.Intn(5)])
		default:
			b.WriteString(groups[rng.Intn(len(groups))])
		}
	}
	if empty == n {
		b.WriteString("::")
	}
	s := b.String()
	if i := strings.LastIndex(s, ":"); i >= 0 && rng.Intn(3) == 0 {
		s = s[:i+1] + []string{"1.2.3.4", "10.0.0.255", "192.168.99.100", "249.250.199.0", "1.2.3.256",
			"01.2.3.4", "1.2.3", "1.2.3.4.5", "300.1.1.1"}[rng.Intn(9)]
	}
	switch rng.Intn(16) {
	case 0:
		return []string{"v1.x:y", "V1f.a", "v.a", "v1.", "v1", "v1.%41", "vg.a", "v1.a/b"}[rng.Intn(8)]
	case 1:
		i := rng.Intn(len(s) + 1)
		return s[:i] + []string{":", "0", "f", ".", "%", "]"}[rng.Intn(6)] + s[i:]
	}
	return s
}

// randomHost is a host in brackets, valid or nearly so, with or without a port.
func randomHost(rng *rand.Rand) string {
	host := "[" + randomAddress(rng) + "]"
	if rng.Intn(20) == 0 {
		host = host[1:]
	}
	if rng.Intn(20) == 0 {
		host = host[:len(host)-1]
	}
	return host + []string{"", "", "", ":80", ":", ":8080", ":x", "80"}[rng.Intn(8)]
}

// TestHostsAgreeWithModel compares the checks of hosts in brackets, in requests that are valid
// but for the host, which is in Host or in the target.
func TestHostsAgreeWithModel(t *testing.T) {
	rng := rand.New(rand.NewSource(3))
	inputs := make([]string, 50000)
	queries := make([]string, len(inputs))
	for i := range inputs {
		target, host := "/", randomHost(rng)
		if rng.Intn(2) == 0 {
			target, host = "http://"+[]string{"", "", "", "", "u@", "u:p@"}[rng.Intn(6)]+host+[]string{"", "/", "/a?b"}[rng.Intn(3)], "x"
		}
		inputs[i] = "GET " + target + " HTTP/1.1\r\nHost: " + host + "\r\n\r\n"
		queries[i] = parseQuery(Config{}, inputs[i])
	}
	verdicts := map[string]int{}
	for i, want := range askModel(t, queries) {
		if got := describe(Config{}, inputs[i]); got != want {
			t.Fatalf("parseRequest(%q)\n   Go: %s\n Lean: %s", inputs[i], got, want)
		}
		verdicts[verdictOf(want)]++
	}
	t.Log("verdicts:", verdicts)
	for _, v := range []string{"bad 400", "done"} {
		if verdicts[v] < len(inputs)/5 {
			t.Errorf("only %d inputs are %q: the comparison says little about it", verdicts[v], v)
		}
	}
}

// randomExtension is what may follow the size of a chunk, valid or nearly so.
func randomExtension(rng *rand.Rand) string {
	pick := func(s ...string) string {
		if rng.Intn(12) > 0 {
			return s[rng.Intn((len(s)+1)/2)]
		}
		return s[rng.Intn(len(s))]
	}
	var b strings.Builder
	for range rng.Intn(4) {
		b.WriteString(pick("", "", " ", "\t ", "a", "\r"))
		b.WriteString(pick(";", ";", ";;", "", ":"))
		b.WriteString(pick("", "", " ", " \t", "\x00"))
		b.WriteString(pick("a", "ieof", "x-y", "", "a b", "\"a\"", "="))
		if rng.Intn(2) == 0 {
			b.WriteString(pick("=", "=", " =", "= ", "\t=\t", "==", "", " "))
			b.WriteString(pick("b", "1", "\"\"", "\"b c\"", "\"b\\\"c\"", "\"\\\\\"", "\"=;\xff\"", "", "\"", "\"b",
				"\"\\\"", "\"b\"c", "\"\x01\"", "\"\\\x7f\"", "b\""))
		}
	}
	return b.String()
}

// randomTrailers is a trailer section, valid or nearly so, with the empty line after it.
func randomTrailers(rng *rand.Rand) string {
	var b strings.Builder
	for range rng.Intn(3) {
		b.WriteString([]string{"X", "Host", "Content-Length", "Transfer-Encoding", "x-checksum"}[rng.Intn(5)])
		b.WriteString([]string{":", ":", ": ", ":\t"}[rng.Intn(4)])
		b.WriteString([]string{"", "a b", "chunked", "1 ", "\xff"}[rng.Intn(5)])
		b.WriteString("\r\n")
		if rng.Intn(12) == 0 {
			b.WriteString([]string{"X\r\n", ":a\r\n", " X: a\r\n", "X : a\r\n", "X: \x01\r\n", "X: a\n", "\r"}[rng.Intn(7)])
		}
	}
	return b.String() + "\r\n"
}

// TestChunksAgreeWithModel compares the reading of chunked bodies with chunk extensions and trailer
// fields, in requests that are valid but for those.
func TestChunksAgreeWithModel(t *testing.T) {
	rng := rand.New(rand.NewSource(4))
	inputs := make([]string, 50000)
	queries := make([]string, len(inputs))
	for i := range inputs {
		var b strings.Builder
		b.WriteString("POST / HTTP/1.1\r\nHost: x\r\nTransfer-Encoding: chunked\r\n\r\n")
		for range rng.Intn(3) {
			n := 1 + rng.Intn(20)
			b.WriteString(fmt.Sprintf([]string{"%x", "%X", "%020x"}[rng.Intn(3)], n))
			b.WriteString(randomExtension(rng) + "\r\n" + strings.Repeat("a", n) + "\r\n")
		}
		b.WriteString([]string{"0", "0", "00", "00000000000000000000"}[rng.Intn(4)])
		b.WriteString(randomExtension(rng) + "\r\n" + randomTrailers(rng) + []string{"", "GET "}[rng.Intn(2)])
		inputs[i] = b.String()
		if rng.Intn(8) == 0 {
			inputs[i] = inputs[i][:rng.Intn(len(inputs[i])+1)]
		}
		queries[i] = parseQuery(Config{}, inputs[i])
	}
	verdicts := map[string]int{}
	for i, want := range askModel(t, queries) {
		if got := describe(Config{}, inputs[i]); got != want {
			t.Fatalf("parseRequest(%q)\n   Go: %s\n Lean: %s", inputs[i], got, want)
		}
		verdicts[verdictOf(want)]++
	}
	t.Log("verdicts:", verdicts)
	for _, v := range []string{"more", "bad 400", "done"} {
		if verdicts[v] < len(inputs)/20 {
			t.Errorf("only %d inputs are %q: the comparison says little about it", verdicts[v], v)
		}
	}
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
		"http://u:p@x:80/a?b", "http://[::1]/", "http://"+randomHost(rng)+"/", "foo", "//x/y", "a:b", "http:", "http://x:y/", "/%4"))
	b.WriteString(pick(" HTTP/1.1", " HTTP/1.1", " HTTP/1.1", " HTTP/1.1", " HTTP/1.0", " HTTP/1.1 ", ""))
	b.WriteString(pick("\r\n", "\r\n", "\r\n", "\r\n", "\n"))
	if rng.Intn(10) > 0 {
		b.WriteString(pick("Host: x\r\n", "host:x\r\n", "HOST: \t x \r\n", "Host: x:80\r\n", "Host:\r\n",
			"Host: a b\r\n", "Host: x:y\r\n", "Host: [::1]\r\n", "Host: "+randomHost(rng)+"\r\n", "Host: a@b\r\n", "Host: %41.b\r\n", "Host: x:\r\n"))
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
			"3\r\nabcd\r\n", "3;x\r\nabc\r\n", "3"+randomExtension(rng)+"\r\nabc\r\n", "3\nabc\r\n", "g\r\n", "\r\n", "11111111111111111\r\n", "3\r\nab"))
	}
	b.WriteString(pick("0\r\n\r\n", "0\r\n\r\n", "000\r\n\r\n", "", "0\r\n", "0\r\nX: y\r\n\r\n", "0\r\r\n", "0;x\r\n\r\n",
		"0\r\n"+randomTrailers(rng)))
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

// randomConfig has some defaults, and otherwise limits that requests of randomRequest may reach. The
// limit on the head has its default more often, because a body counts only after a head that is allowed.
func randomConfig(rng *rand.Rand) Config {
	var config Config
	if rng.Intn(6) == 0 {
		config.MaxHead = uint64(rng.Intn(150))
	}
	if rng.Intn(2) == 0 {
		config.MaxBody = uint64(rng.Intn(6))
	}
	if rng.Intn(2) == 0 {
		config.MaxOverhead = uint64(rng.Intn(20))
	}
	return config
}

func TestParseAgreesWithModel(t *testing.T) {
	rng := rand.New(rand.NewSource(1))
	inputs := make([]string, 200000)
	configs := make([]Config, len(inputs))
	queries := make([]string, len(inputs))
	for i := range inputs {
		inputs[i] = randomRequest(rng)
		configs[i] = randomConfig(rng)
		queries[i] = parseQuery(configs[i], inputs[i])
	}
	verdicts := map[string]int{}
	for i, want := range askModel(t, queries) {
		pieces := randomPieces(rng, inputs[i])
		got := describe(configs[i], pieces...)
		if got != want {
			t.Fatalf("parseWith(%+v, %q)\n   Go: %s\n Lean: %s", configs[i], pieces, got, want)
		}
		verdicts[verdictOf(want)]++
	}
	t.Log("verdicts:", verdicts)
	for _, v := range []string{"more", "bad 400", "bad 413", "bad 431", "done"} {
		if verdicts[v] < len(inputs)/50 {
			t.Errorf("only %d inputs are %q: the comparison says little about it", verdicts[v], v)
		}
	}
}

// randomField is a field that a handler may try to add. About half of them are refused.
func randomField(rng *rand.Rand) Field {
	names := []string{"Set-Cookie", "X-Y", "Content-Type", "x", "content-length", "Content-Length",
		"WWW-Authenticate", "Date", "Keep-Alive", "proxy-connection", "TE", "Upgrade",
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
		// the model counts the days one by one, so most times are soon after 1970
		now := uint64(rng.Int63n(10 * 366 * 86400))
		if rng.Intn(400) == 0 {
			now = uint64(rng.Int63n(2 * int64(endOfDates)))
		}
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
			head, content := renderResponse(status, fields, body, closing, headOnly, dateLine(now))
			answer = hx(head + content)
		}
		got = append(got, answer)
		queries = append(queries, fmt.Sprintf("render %d %d %s %s %t %t", now, status, strings.Join(hexed, ","), hx(body), closing, headOnly))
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
