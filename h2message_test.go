package wandler

import (
	"fmt"
	"math/rand"
	"runtime"
	"slices"
	"strings"
	"testing"
	"time"

	"github.com/iasakura/wandler/hpack"
)

// h2Fields makes a header section of names and values.
func h2Fields(namesAndValues ...string) []hpack.Field {
	var fields []hpack.Field
	for i := 0; i < len(namesAndValues); i += 2 {
		fields = append(fields, hpack.Field{Name: namesAndValues[i], Value: namesAndValues[i+1]})
	}
	return fields
}

// getWith is the header section of a GET request with more fields.
func getWith(namesAndValues ...string) []hpack.Field {
	return append(h2Fields(":method", "GET", ":scheme", "http", ":path", "/a?b", ":authority", "h:80"),
		h2Fields(namesAndValues...)...)
}

// fieldsText writes fields as in a head of HTTP/1.1.
func fieldsText(fields []Field) string {
	var b strings.Builder
	for _, f := range fields {
		b.WriteString(f.Name + ": " + f.Value + "\n")
	}
	return b.String()
}

func TestReadH2Request(t *testing.T) {
	for _, c := range []struct {
		name           string
		fields         []hpack.Field
		content        string
		method, target string
		requestFields  string
	}{
		{name: "no other fields", fields: getWith(), method: "GET", target: "/a?b", requestFields: "host: h:80\n"},
		{
			name:   "the pseudo-header fields in another order",
			fields: h2Fields(":path", "/", ":authority", "h", ":scheme", "https", ":method", "GET", "accept", "*/*"),
			method: "GET", target: "/", requestFields: "host: h\naccept: */*\n",
		},
		{
			name: "content",
			fields: h2Fields(":method", "POST", ":scheme", "http", ":path", "/", ":authority", "h",
				"content-length", "003"),
			content: "abc", method: "POST", target: "/", requestFields: "host: h\ncontent-length: 003\n",
		},
		{
			name:   "a host and no authority",
			fields: h2Fields(":method", "GET", ":scheme", "http", ":path", "/", "accept", "*/*", "host", "h"),
			method: "GET", target: "/", requestFields: "accept: */*\nhost: h\n",
		},
		{
			name:   "hosts that agree with the authority",
			fields: getWith("host", "H:80", "x", "y", "host", "h:80"),
			method: "GET", target: "/a?b", requestFields: "host: h:80\nx: y\n",
		},
		{
			name:   "cookies",
			fields: getWith("cookie", "a=1", "x", "y", "cookie", "", "cookie", "b=2; c=3", "z", ""),
			method: "GET", target: "/a?b", requestFields: "host: h:80\ncookie: a=1; ; b=2; c=3\nx: y\nz: \n",
		},
		{
			name: "one cookie", fields: getWith("x", "y", "cookie", "a=1"),
			method: "GET", target: "/a?b", requestFields: "host: h:80\nx: y\ncookie: a=1\n",
		},
		{
			name: "te", fields: getWith("te", "trailers"),
			method: "GET", target: "/a?b", requestFields: "host: h:80\nte: trailers\n",
		},
		{
			name:   "the server",
			fields: h2Fields(":method", "OPTIONS", ":scheme", "http", ":path", "*", ":authority", "h"),
			method: "OPTIONS", target: "*", requestFields: "host: h\n",
		},
	} {
		verdict, r := readH2Request(c.fields, false, c.content, 100)
		if verdict != complete {
			t.Errorf("%s: verdict %d", c.name, verdict)
			continue
		}
		if r.Method != c.method || r.Target != c.target || fieldsText(r.Fields) != c.requestFields ||
			r.Body != c.content || r.Proto != "HTTP/2.0" || r.RemoteAddr != "" {
			t.Errorf("%s: %+v", c.name, r)
		}
	}
}

func TestMalformedH2Requests(t *testing.T) {
	// section has the values of the pseudo-header fields of a request.
	section := func(method, scheme, path, authority string) []hpack.Field {
		return h2Fields(":method", method, ":scheme", scheme, ":path", path, ":authority", authority)
	}
	for _, c := range []struct {
		name    string
		fields  []hpack.Field
		content string
	}{
		{"no fields", nil, ""},
		{"no method", h2Fields(":scheme", "http", ":path", "/", ":authority", "h"), ""},
		{"no scheme", h2Fields(":method", "GET", ":path", "/", ":authority", "h"), ""},
		{"no path", h2Fields(":method", "GET", ":scheme", "http", ":authority", "h"), ""},
		{"no host", h2Fields(":method", "GET", ":scheme", "http", ":path", "/"), ""},
		{"two hosts", h2Fields(":method", "GET", ":scheme", "http", ":path", "/", "host", "h", "host", "h"), ""},
		{"two methods", append(h2Fields(":method", "GET"), getWith()...), ""},
		{"two authorities", append(h2Fields(":authority", "h:80"), getWith()...), ""},
		{"another pseudo-header field", append(h2Fields(":status", "200"), getWith()...), ""},
		{"a pseudo-header field after another field", append(h2Fields("x", "y"), getWith()...), ""},
		{"a method that is no token", section("G T", "http", "/", "h"), ""},
		{"an empty method", section("", "http", "/", "h"), ""},
		{"a wrong scheme", section("GET", "1", "/", "h"), ""},
		{"another scheme", section("GET", "ftp", "/", "h"), ""},
		{"an empty path", section("GET", "http", "", "h"), ""},
		{"a URI as the path", section("GET", "http", "http://h/", "h"), ""},
		{"GET *", section("GET", "http", "*", "h"), ""},
		{"CONNECT", h2Fields(":method", "CONNECT", ":authority", "h:80"), ""},
		{"CONNECT with a path", section("CONNECT", "http", "/", "h"), ""},
		{"an authority that is no host", section("GET", "http", "/", "u@h"), ""},
		{"an empty authority", section("GET", "http", "/", ""), ""},
		{"an authority without a host", section("GET", "https", "/", ":80"), ""},
		{"an empty authority and a host", append(section("GET", "http", "/", ""), h2Fields("host", "h")...), ""},
		{"an empty host", h2Fields(":method", "GET", ":scheme", "http", ":path", "/", "host", ""), ""},
		{"a host that is not the authority", getWith("host", "h"), ""},
		{"a name in upper case", getWith("X", "y"), ""},
		{"an empty name", getWith("", "y"), ""},
		{"a name that is no token", getWith("x y", "z"), ""},
		{"a line break in a value", getWith("x", "y\r\nz: 1"), ""},
		{"a space after a value", getWith("x", "y "), ""},
		{"connection", getWith("connection", "close"), ""},
		{"proxy-connection", getWith("proxy-connection", "close"), ""},
		{"keep-alive", getWith("keep-alive", "1"), ""},
		{"transfer-encoding", getWith("transfer-encoding", "chunked"), ""},
		{"upgrade", getWith("upgrade", "h2c"), ""},
		{"te", getWith("te", "gzip"), ""},
		{"a content-length without content", getWith("content-length", "1"), ""},
		{"content that is too long", getWith("content-length", "1"), "ab"},
		{"an empty content-length", getWith("content-length", ""), ""},
		{"a content-length with a sign", getWith("content-length", "+1"), "a"},
		{"a content-length of 2^64 + 1", getWith("content-length", "18446744073709551617"), "a"},
		{"content-lengths that differ", getWith("content-length", "1", "content-length", "2"), "a"},
		{"a content-length twice", getWith("content-length", "1", "content-length", "1"), "a"},
	} {
		if verdict, r := readH2Request(c.fields, false, c.content, 100); verdict != malformed || r != nil {
			t.Errorf("%s: verdict %d, %+v", c.name, verdict, r)
		}
	}
}

// A request that is too large gets that as the reason, also if it is malformed. The fields come
// before the content.
func TestH2Limits(t *testing.T) {
	ten := strings.Repeat("x", 10)
	for _, c := range []struct {
		fields  []hpack.Field
		long    bool
		content string
		verdict uint64
	}{
		{getWith(), false, ten, complete},
		{getWith(), false, ten + "x", bodyTooLong},
		{getWith("connection", "close"), false, ten + "x", bodyTooLong},
		{nil, true, ten, headTooLong},
		{nil, true, ten + "x", headTooLong},
		{nil, false, ten, malformed},
	} {
		if verdict, r := readH2Request(c.fields, c.long, c.content, 10); verdict != c.verdict ||
			(r != nil) != (verdict == complete) {
			t.Errorf("%v, %t, %q: verdict %d, %+v", c.fields, c.long, c.content, verdict, r)
		}
	}
}

func TestH2ResponseFields(t *testing.T) {
	const now = 784111777
	line := dateLine(now)
	date := strings.TrimPrefix(line, "\r\nDate: ")
	for _, c := range []struct {
		status uint64
		fields []Field
		length uint64
		date   string
		want   []hpack.Field
	}{
		{200, nil, 5, line, h2Fields(":status", "200", "content-length", "5", "date", date,
			"content-type", "text/plain; charset=utf-8")},
		{404, []Field{{"Content-Type", "text/html"}, {"set-cookie", "a=1"}, {"set-cookie", "b=2"}}, 0, line,
			h2Fields(":status", "404", "content-length", "0", "date", date, "content-type", "text/html",
				"set-cookie", "a=1", "set-cookie", "b=2")},
		{204, nil, 0, line, h2Fields(":status", "204", "date", date)},
		{304, []Field{{"etag", "x"}}, 0, line, h2Fields(":status", "304", "date", date, "etag", "x")},
		// A server without a clock sends no date.
		{204, nil, 0, dateLine(endOfDates), h2Fields(":status", "204")},
	} {
		if got := h2ResponseFields(c.status, c.fields, c.length, true, c.date); !slices.Equal(got, c.want) {
			t.Errorf("h2ResponseFields(%d, %v, %d, %q)\n got: %v\nwant: %v", c.status, c.fields, c.length, c.date,
				got, c.want)
		}
	}
	want := h2Fields(":status", "200", "date", date, "content-type", "text/plain; charset=utf-8")
	if got := h2ResponseFields(200, nil, 0, false, line); !slices.Equal(got, want) {
		t.Errorf("without the length\n got: %v\nwant: %v", got, want)
	}
}

func TestH2ExpectsContinue(t *testing.T) {
	for _, c := range []struct {
		fields []hpack.Field
		want   bool
	}{
		{nil, false},
		{getWith("x", "y", "expect", "100-continue", "x", "y"), true},
		{getWith("expect", "100-Continue"), true},
		{getWith("expect", "x", "expect", "100-continue"), true},
		{getWith("expect", "100-continu"), false},
		{getWith("expect", ""), false},
		{getWith("x", "100-continue"), false},
	} {
		if got := h2ExpectsContinue(c.fields); got != c.want {
			t.Errorf("h2ExpectsContinue(%v) = %t", c.fields, got)
		}
	}
}

func TestIsH2Trailer(t *testing.T) {
	for _, c := range []struct {
		fields []hpack.Field
		want   bool
	}{
		{nil, true},
		{h2Fields("x", "y", "connection", "close"), true},
		{h2Fields("x", "y", ":path", "/"), false},
		{h2Fields("X", "y"), false},
		{h2Fields("x", "y\n"), false},
	} {
		if got := isH2Trailer(c.fields); got != c.want {
			t.Errorf("isH2Trailer(%v) = %t", c.fields, got)
		}
	}
}

// listSize is the size of fields, which the limit MaxHead is about (RFC 7541, section 4.1).
func listSize(fields []hpack.Field) int {
	size := 0
	for _, f := range fields {
		size += len(f.Name) + len(f.Value) + 32
	}
	return size
}

// randomSection is a header section and content that are valid or nearly so.
func randomSection(rng *rand.Rand) ([]hpack.Field, string) {
	// The first of the strings is the usual one.
	pick := func(often int, s ...string) string {
		if rng.Intn(often) > 0 {
			return s[0]
		}
		return s[rng.Intn(len(s))]
	}
	content := strings.Repeat("c", rng.Intn(12))
	hosts := []string{"h", "H", "h:80", "[::1]", "", "u@h", ":80"}
	authority := pick(3, hosts...)
	fields := h2Fields(":method", pick(6, "GET", "OPTIONS", "CONNECT", "", "G\tT", "post"),
		":scheme", pick(12, "http", "HTTPS", "", "1a", "ftp", "https"), ":path", pick(6, "/", "*", "/a?b=%41", "", "/%4", "x"))
	if rng.Intn(6) > 0 {
		fields = append(fields, hpack.Field{Name: ":authority", Value: authority})
	}
	rng.Shuffle(len(fields), func(i, j int) { fields[i], fields[j] = fields[j], fields[i] })
	for range rng.Intn(6) {
		name := []string{"x", "cookie", "cookie", "host", "content-length", "te", "accept"}[rng.Intn(7)]
		value := ""
		switch name {
		case "host":
			value = pick(4, append([]string{authority}, hosts...)...)
		case "content-length":
			value = pick(6, fmt.Sprint(len(content)), "0"+fmt.Sprint(len(content)), "", "3", "1x")
		case "te":
			value = pick(6, "trailers", "gzip")
		default:
			value = pick(6, "a=1", "", "b", " c", "d\t", "e\x01", "f\xff")
		}
		fields = append(fields, hpack.Field{Name: name, Value: value})
	}
	switch i := rng.Intn(len(fields)); rng.Intn(16) {
	case 0:
		fields[i].Name = pick(1, "", "X", "a b", ":status", ":path", "connection", "upgrade", "keep-alive",
			"proxy-connection", "transfer-encoding", "Cookie", "Host", "hos")
	case 1:
		fields = append(fields, fields[i])
	case 2:
		fields = slices.Delete(fields, i, i+1)
	case 3:
		j := rng.Intn(len(fields))
		fields[i], fields[j] = fields[j], fields[i]
	}
	return fields, content
}

func hpackText(fields []hpack.Field) string {
	var words []string
	for _, f := range fields {
		words = append(words, hx(f.Name)+":"+hx(f.Value))
	}
	return strings.Join(words, ",")
}

// TestH2RequestsAgreeWithModel compares readH2Request and isH2Trailer with the definitions in
// Wandler/Http/H2.
func TestH2RequestsAgreeWithModel(t *testing.T) {
	rng := rand.New(rand.NewSource(5))
	var queries, answers []string
	for range 40000 {
		fields, content := randomSection(rng)
		maxHead, maxBody := 500, 10
		if rng.Intn(4) == 0 {
			maxHead = listSize(fields) - 2 + rng.Intn(4)
		}
		given, long := fields, listSize(fields) > maxHead
		if long {
			given = nil
		}
		verdict, r := readH2Request(given, long, content, uint64(maxBody))
		answer := fmt.Sprintf("bad %d", verdict)
		if verdict == complete {
			var words []string
			for _, f := range r.Fields {
				words = append(words, hx(f.Name)+":"+hx(f.Value))
			}
			answer = fmt.Sprintf("done %s %s %s %s %s", hx(r.Method), hx(r.Target), strings.Join(words, ","),
				hx(r.Body), hx(r.Proto))
		}
		queries = append(queries,
			fmt.Sprintf("h2-request %d %d %s %s", maxHead, maxBody, hpackText(fields), hx(content)))
		answers = append(answers, answer)
		regular := fields[min(rng.Intn(6), len(fields)):]
		queries = append(queries, "h2-trailer "+hpackText(regular))
		answers = append(answers, fmt.Sprint(isH2Trailer(regular)))
	}
	verdicts := map[string]int{}
	for i, want := range askModel(t, queries) {
		if answers[i] != want {
			t.Fatalf("%s\n   Go: %s\n Lean: %s", queries[i], answers[i], want)
		}
		verdicts[verdictOf(want)]++
	}
	t.Log("verdicts:", verdicts)
	for _, v := range []string{"bad 400", "bad 413", "bad 431", "done", "true", "false"} {
		if verdicts[v] < 2000 {
			t.Errorf("only %d answers are %q: the comparison says little about it", verdicts[v], v)
		}
	}
}

// TestH2ExpectsAgreesWithModel compares h2ExpectsContinue with ExpectsContinue.
func TestH2ExpectsAgreesWithModel(t *testing.T) {
	rng := rand.New(rand.NewSource(7))
	names := []string{"expect", "expect", "Expect", "x", "expec", ""}
	values := []string{"100-continue", "100-CONTINUE", "100-continue ", "", "101-continue"}
	var queries []string
	var answers []bool
	for range 5000 {
		var fields []hpack.Field
		for range rng.Intn(4) {
			name, value := names[rng.Intn(len(names))], values[rng.Intn(len(values))]
			fields = append(fields, hpack.Field{Name: name, Value: value})
		}
		queries = append(queries, "h2-expects "+hpackText(fields))
		answers = append(answers, h2ExpectsContinue(fields))
	}
	expecting := 0
	for i, want := range askModel(t, queries) {
		if fmt.Sprint(answers[i]) != want {
			t.Fatalf("%s\n   Go: %t\n Lean: %s", queries[i], answers[i], want)
		}
		if answers[i] {
			expecting++
		}
	}
	if expecting < 1000 || expecting > 4000 {
		t.Errorf("%d of %d requests expect 100 Continue: the comparison says little", expecting, len(queries))
	}
}

// TestH2ResponsesAgreeWithModel compares h2ResponseFields with datedSection.
func TestH2ResponsesAgreeWithModel(t *testing.T) {
	rng := rand.New(rand.NewSource(6))
	var queries, answers []string
	for range 5000 {
		now := uint64(rng.Int63n(1 << 32))
		if rng.Intn(8) == 0 { // no date; TestDate has the last ones, for which the model takes long
			now = endOfDates + uint64(rng.Intn(1000))
		}
		status := []uint64{200, 204, 304, 404, 599}[rng.Intn(5)]
		body := strings.Repeat("b", rng.Intn(20))
		sized := rng.Intn(4) != 0
		var fields []Field
		for range rng.Intn(4) {
			name := []string{"x", "Set-Cookie", "content-type", "Content-Type"}[rng.Intn(4)]
			fields = append(fields, Field{Name: name, Value: []string{"", "a", "text/html"}[rng.Intn(3)]})
		}
		var words []string
		for _, f := range fields {
			words = append(words, hx(f.Name)+":"+hx(f.Value))
		}
		queries = append(queries,
			fmt.Sprintf("h2-response %d %d %s %s %t", now, status, strings.Join(words, ","), hx(body), sized))
		answers = append(answers,
			hpackText(h2ResponseFields(status, fields, uint64(len(body)), sized, dateLine(now))))
	}
	for i, want := range askModel(t, queries) {
		if answers[i] != want {
			t.Fatalf("%s\n   Go: %s\n Lean: %s", queries[i], answers[i], want)
		}
	}
}

// largeSections are requests of which one part is large. The size of each is about 64*n.
var largeSections = []struct {
	name   string
	fields func(n int) []hpack.Field
}{
	{"fields", func(n int) []hpack.Field { return repeated(n, "x", "y") }},
	{"cookies", func(n int) []hpack.Field { return repeated(n, "cookie", "a=1") }},
	{"hosts", func(n int) []hpack.Field { return repeated(n, "host", "h:80") }},
	{"lengths", func(n int) []hpack.Field { return repeated(n, "content-length", "0") }},
	{"a long name", func(n int) []hpack.Field { return getWith(strings.Repeat("n", 64*n), "") }},
	{"a long value", func(n int) []hpack.Field { return getWith("x", strings.Repeat("v", 64*n)) }},
	{"a long cookie", func(n int) []hpack.Field {
		return getWith("cookie", strings.Repeat("v", 64*n), "cookie", "")
	}},
	{"a long length", func(n int) []hpack.Field { return getWith("content-length", strings.Repeat("0", 64*n)) }},
	{"a long path", func(n int) []hpack.Field {
		path := "/" + strings.Repeat("p", 64*n)
		return h2Fields(":method", "GET", ":scheme", "http", ":path", path, ":authority", "h")
	}},
	{"a long authority", func(n int) []hpack.Field {
		host := strings.Repeat("h", 32*n)
		return h2Fields(":method", "GET", ":scheme", "http", ":path", "/", ":authority", host, "host", host)
	}},
}

func repeated(n int, name string, value string) []hpack.Field {
	fields := getWith()
	for range n {
		fields = append(fields, hpack.Field{Name: name, Value: value})
	}
	return fields
}

// checkTime checks that the time is proportional to the size: one large input takes about as long as
// factor small ones, of which each has 1/factor of its size.
func checkTime(t *testing.T, name string, factor int, small func(), large func()) {
	const most = 20
	measure := func(f func(), times int) time.Duration {
		start := cpuTime(t)
		for range times {
			f()
		}
		return cpuTime(t) - start
	}
	var shorts, one time.Duration
	for range 3 { // again if it is too long: a virtual machine may count a pause as CPU time
		shorts, one = measure(small, factor), measure(large, 1)
		if one <= most*shorts {
			break
		}
	}
	t.Logf("%s: %v for %d small ones, %v for a large one", name, shorts, factor, one)
	if one > most*shorts {
		t.Errorf("%s: a large one takes more than %d times as long as %d small ones", name, most, factor)
	}
}

func TestH2RequestTime(t *testing.T) {
	const factor = 128
	for _, c := range largeSections {
		want := complete
		if c.name == "lengths" { // refused, once they are counted
			want = malformed
		}
		read := func(fields []hpack.Field) func() {
			return func() {
				if verdict, _ := readH2Request(fields, false, "", 0); verdict != want {
					t.Fatalf("%s: verdict %d", c.name, verdict)
				}
				if h2ExpectsContinue(fields) {
					t.Fatalf("%s: the client waits for 100 Continue", c.name)
				}
			}
		}
		checkTime(t, c.name, factor, read(c.fields(256)), read(c.fields(factor*256)))
	}
}

func TestH2ResponseTime(t *testing.T) {
	const factor = 128
	for _, c := range []struct {
		name   string
		fields func(n int) []Field
	}{
		{"fields", func(n int) []Field { return slices.Repeat([]Field{{"Set-Cookie", "a=1"}}, n) }},
		{"a long name", func(n int) []Field { return []Field{{strings.Repeat("N", 64*n), ""}} }},
		{"a long value", func(n int) []Field { return []Field{{"x", strings.Repeat("v", 64*n)}} }},
	} {
		write := func(fields []Field) func() {
			return func() {
				if got := h2ResponseFields(200, fields, 1<<40, true, ""); len(got) != len(fields)+3 {
					t.Fatalf("%s: %d fields", c.name, len(got))
				}
			}
		}
		checkTime(t, c.name, factor, write(c.fields(256)), write(c.fields(factor*256)))
	}
}

// TestH2RequestMemory checks that the memory is proportional to the size of the fields, too.
func TestH2RequestMemory(t *testing.T) {
	for _, c := range largeSections {
		fields := c.fields(1024)
		var before, after runtime.MemStats
		runtime.ReadMemStats(&before)
		readH2Request(fields, false, "", 0)
		runtime.ReadMemStats(&after)
		allocated, size := int(after.TotalAlloc-before.TotalAlloc), listSize(fields)
		t.Logf("%s: %.1f bytes for each of the fields", c.name, float64(allocated)/float64(size))
		if allocated > 16*size {
			t.Errorf("%s: %d bytes for fields of the size %d", c.name, allocated, size)
		}
	}
}
