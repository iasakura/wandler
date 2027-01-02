package wandler

import (
	"fmt"
	"math/rand"
	"net/url"
	"reflect"
	"slices"
	"strings"
	"testing"
)

func param(name, value string) Param { return Param{Name: name, Value: value} }

// The same cases as Wandler/Http/UrlTests.lean. A nil want is a target that is refused.
func TestPathSegments(t *testing.T) {
	for target, want := range map[string][]string{
		"/":                          {""},
		"/docs":                      {"docs"},
		"/docs/":                     {"docs", ""},
		"//docs":                     {"", "docs"},
		"/docs/plan?x=/1":            {"docs", "plan"},
		"/a%20b/%7e+%7E":             {"a b", "~+~"},
		"/a%2Fb/c":                   {"a/b", "c"},
		"/%252F":                     {"%2F"},
		"/a/../%2e%2E":               {"a", "..", ".."},
		"/%00%ff":                    {"\x00\xff"},
		"http://host:80/a%20b/c?x=1": {"a b", "c"},
		"HTTPS://host":               {""},
		"http://host?x=/1":           {""},
		"/%":                         nil,
		"/a%2":                       nil,
		"/a%2/b":                     nil,
		"/a%2g":                      nil,
		"/a#b":                       nil,
		"*":                          nil,
		"docs":                       nil,
		"host:80":                    nil,
		"http:///a":                  nil,
		"ftp://host/a":               nil,
	} {
		got, ok := (&Request{Target: target}).PathSegments()
		if ok != (want != nil) || !slices.Equal(got, want) {
			t.Errorf("%s: %q, %t, not %q", target, got, ok, want)
		}
	}
}

func TestQuery(t *testing.T) {
	for target, want := range map[string][]Param{
		"/a":                   {},
		"/a?":                  {},
		"/a?x=1&y=2&x=3":       {param("x", "1"), param("y", "2"), param("x", "3")},
		"http://host?x=1":      {param("x", "1")},
		"/a?x=a+b%2Bc%20d":     {param("x", "a b+c d")},
		"/a?x%3D=%26%3d":       {param("x=", "&=")},
		"/a?x&=y&x=&&x=a=b?c&": {param("x", ""), param("", "y"), param("x", ""), param("x", "a=b?c")},
		"/a?x=1;y=2":           {param("x", "1;y=2")},
		"/a?x=1&y=%":           nil,
		"/a?%x=1":              nil,
		"*":                    nil,
	} {
		got, ok := (&Request{Target: target}).Query()
		if ok != (want != nil) || !slices.Equal(got, want) {
			t.Errorf("%s: %q, %t, not %q", target, got, ok, want)
		}
	}
}

func TestForm(t *testing.T) {
	const form = "application/x-www-form-urlencoded"
	for _, c := range []struct {
		contentTypes []string
		body         string
		want         []Param
		ok           bool
	}{
		{[]string{form}, "a=1&b=x+y", []Param{param("a", "1"), param("b", "x y")}, true},
		{[]string{"Application/X-WWW-Form-Urlencoded ; charset=UTF-8"}, "", nil, true},
		{[]string{form}, "a=%", nil, false},
		{[]string{"text/plain"}, "a=1", nil, false},
		{[]string{form + "-2"}, "a=1", nil, false},
		{nil, "a=1", nil, false},
		{[]string{form, form}, "a=1", nil, false},
	} {
		r := &Request{Method: "POST", Target: "/", Body: c.body}
		for _, contentType := range c.contentTypes {
			r.Fields = append(r.Fields, Field{Name: "content-TYPE", Value: contentType})
		}
		if got, ok := r.Form(); ok != c.ok || !slices.Equal(got, c.want) {
			t.Errorf("%q %q: %q, %t", c.contentTypes, c.body, got, ok)
		}
	}
}

func TestLookup(t *testing.T) {
	params := []Param{param("x", "1"), param("X", "2"), param("x", "3")}
	if value, count := Lookup(params, "x"); value != "1" || count != 2 {
		t.Errorf("x: %q, %d", value, count)
	}
	if value, count := Lookup(params, "y"); value != "" || count != 0 {
		t.Errorf("y: %q, %d", value, count)
	}
}

func TestHeader(t *testing.T) {
	r := &Request{Fields: []Field{{"Accept", "a"}, {"accept", "b"}, {"Host", "h"}}}
	if value, count := r.Header("ACCEPT"); value != "a" || count != 2 {
		t.Errorf("Accept: %q, %d", value, count)
	}
	if value, count := r.Header("Accep"); value != "" || count != 0 {
		t.Errorf("Accep: %q, %d", value, count)
	}
}

// randomText is made of the pieces that matter to the decoding.
func randomText(rng *rand.Rand, pieces ...string) string {
	pieces = append(pieces, "a", "B", "0", "%20", "%2F", "%2b", "%25", "%C3%A9", "+", "=", "&", "?", ";", ".", "..", "~")
	if rng.Intn(4) == 0 {
		pieces = append(pieces, "%", "%2", "%zz", "%2G", "#")
	}
	var b strings.Builder
	for range rng.Intn(8) {
		b.WriteString(pieces[rng.Intn(len(pieces))])
	}
	return b.String()
}

func randomTarget(rng *rand.Rand) string {
	starts := []string{"/", "/", "/", "/", "http://host/", "HTTPS://host:8080", "https://", "http:/", "*", ""}
	return starts[rng.Intn(len(starts))] + randomText(rng, "/", "/")
}

// ofURL is what net/url reads of an encoded text.
func ofURL(query string) ([]Param, bool) {
	var params []Param
	for pair := range strings.SplitSeq(query, "&") {
		if pair == "" {
			continue
		}
		name, value, _ := strings.Cut(pair, "=")
		name, err := url.QueryUnescape(name)
		if err != nil {
			return nil, false
		}
		value, err = url.QueryUnescape(value)
		if err != nil {
			return nil, false
		}
		params = append(params, param(name, value))
	}
	return params, true
}

// net/url reads every target that it accepts in the same way.
func TestTargetAgreesWithNetURL(t *testing.T) {
	rng := rand.New(rand.NewSource(3))
	accepted := 0
	for range 100000 {
		target := randomTarget(rng)
		u, err := url.ParseRequestURI(target)
		// net/url leaves a "#" in the path, and reads "https://" and "*", which have no host and path.
		if err != nil || strings.Contains(target, "#") || target[0] != '/' && u.Host == "" {
			continue
		}
		accepted++
		var want []string
		for segment := range strings.SplitSeq(strings.TrimPrefix(u.EscapedPath(), "/"), "/") {
			decoded, err := url.PathUnescape(segment)
			if err != nil {
				t.Fatal(err)
			}
			want = append(want, decoded)
		}
		r := &Request{Target: target}
		if got, ok := r.PathSegments(); !ok || !slices.Equal(got, want) {
			t.Fatalf("segments of %q: %q, %t, not %q", target, got, ok, want)
		}
		wantQuery, wantOK := ofURL(u.RawQuery)
		if got, ok := r.Query(); ok != wantOK || !slices.Equal(got, wantQuery) {
			t.Fatalf("query of %q: %q, %t, not %q, %t", target, got, ok, wantQuery, wantOK)
		}
	}
	t.Log("accepted:", accepted)
	if accepted < 30000 {
		t.Errorf("only %d targets are accepted: the comparison says little", accepted)
	}
}

// What net/url encodes is read as it was.
func TestReadsWhatNetURLEncodes(t *testing.T) {
	rng := rand.New(rand.NewSource(4))
	for range 10000 {
		bytes := make([]byte, rng.Intn(6))
		rng.Read(bytes)
		text := string(bytes)
		values := url.Values{text: {text, "b"}, "a": {text}}
		r := &Request{Target: "/" + url.PathEscape(text) + "/x?" + values.Encode()}
		if got, ok := r.PathSegments(); !ok || !slices.Equal(got, []string{text, "x"}) {
			t.Fatalf("%s: %q, %t", r.Target, got, ok)
		}
		params, ok := r.Query()
		got := url.Values{}
		for _, p := range params {
			got.Add(p.Name, p.Value)
		}
		if !ok || !reflect.DeepEqual(got, values) {
			t.Fatalf("%s: %q, %t", r.Target, params, ok)
		}
	}
}

// PercentEncode writes what net/url does, but for the space, and every server reads it as what it was.
func TestPercentEncode(t *testing.T) {
	rng := rand.New(rand.NewSource(6))
	texts := []string{"", "north", "a b", "a/b?c#d", "100%", "Zürich", "-._~", "+&=;:@"}
	for b := range 256 {
		texts = append(texts, string([]byte{byte(b)}))
	}
	for range 10000 {
		bytes := make([]byte, rng.Intn(20))
		rng.Read(bytes)
		texts = append(texts, string(bytes))
	}
	for _, text := range texts {
		got := PercentEncode(text)
		if want := strings.ReplaceAll(url.QueryEscape(text), "+", "%20"); got != want {
			t.Fatalf("%q: %s, not %s", text, got, want)
		}
		r := &Request{Target: "/" + got + "/x?" + got + "=" + got}
		if segments, ok := r.PathSegments(); !ok || !slices.Equal(segments, []string{text, "x"}) {
			t.Fatalf("%s: %q, %t", r.Target, segments, ok)
		}
		if params, ok := r.Query(); !ok || !slices.Equal(params, []Param{{text, text}}) {
			t.Fatalf("%s: %q, %t", r.Target, params, ok)
		}
	}
}

func describeParams(params []Param, ok bool) string {
	if !ok {
		return "none"
	}
	var hexed []string
	for _, p := range params {
		hexed = append(hexed, hx(p.Name)+":"+hx(p.Value))
	}
	return "some " + strings.Join(hexed, ",")
}

func TestUrlAgreesWithModel(t *testing.T) {
	rng := rand.New(rand.NewSource(5))
	var got, queries []string
	for range 20000 {
		target := randomTarget(rng)
		r := &Request{Target: target}
		segments, ok := r.PathSegments()
		answer := "none"
		if ok {
			var hexed []string
			for _, segment := range segments {
				hexed = append(hexed, hx(segment))
			}
			answer = "some " + strings.Join(hexed, ",")
		}
		got = append(got, answer, describeParams(r.Query()))
		queries = append(queries, "segments "+hx(target), "query "+hx(target))

		types := []string{"application/x-www-form-urlencoded", "APPLICATION/x-www-form-urlencoded; a=b", "text/plain", ""}
		contentType, body := types[rng.Intn(len(types))], randomText(rng, "&", "=", "\x00", "\xff")
		form := &Request{Fields: []Field{{"Content-Type", contentType}}, Body: body}
		got = append(got, describeParams(form.Form()))
		queries = append(queries, fmt.Sprintf("form %s %s", hx(contentType), hx(body)))
	}
	refused := 0
	for i, want := range askModel(t, queries) {
		if got[i] != want {
			t.Fatalf("%s\n   Go: %s\n Lean: %s", queries[i], got[i], want)
		}
		if want == "none" {
			refused++
		}
	}
	t.Log("refused:", refused)
	if refused < len(queries)/10 || refused > len(queries)*9/10 {
		t.Errorf("%d of %d are refused: the comparison says little about the others", refused, len(queries))
	}
}
