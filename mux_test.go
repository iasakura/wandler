package wandler

import (
	"fmt"
	"math/rand"
	"net/http"
	"slices"
	"strings"
	"testing"
)

type testRoute struct{ method, pattern string }

// newTestMux makes a Mux whose routes write what they are called with. It returns false if Handle
// panics.
func newTestMux(routes []testRoute) (m *Mux, ok bool) {
	defer func() {
		if recover() != nil {
			m, ok = nil, false
		}
	}()
	m = NewMux()
	for _, route := range routes {
		m.Handle(route.method, route.pattern, func(w *ResponseWriter, r *Request, values []Param) {
			w.Write("found " + hx(route.method) + ":" + hx(route.pattern) + " ")
			for i, p := range values {
				if i > 0 {
					w.Write(",")
				}
				w.Write(hx(p.Name) + ":" + hx(p.Value))
			}
		})
	}
	return m, true
}

// ask says what m does with a request, in the words of Tools/Model.lean.
func ask(m *Mux, method, target string) string {
	w := &ResponseWriter{status: 200}
	m.ServeHTTP(w, &Request{Method: method, Target: target})
	if w.status == 200 {
		return string(w.body)
	}
	var values []string
	for _, f := range w.fields {
		if f.Name != "allow" {
			return "an unexpected field: " + f.Name
		}
		values = append(values, hx(f.Value))
	}
	return fmt.Sprintf("refused %d %s", w.status, strings.Join(values, ","))
}

// The same cases as Wandler/Http/RoutesTests.lean.

func TestHandlePanics(t *testing.T) {
	for pattern, want := range map[string]bool{
		"/": true, "/docs/{doc}/": true, "/a b%2F": true,
		"": false, "docs": false, "/{}": false, "/{a": false, "/a}": false, "/x{a}": false, "/{a}x": false,
		"/{{a}}": false, "/{a/b}": false,
	} {
		if _, ok := newTestMux([]testRoute{{"GET", pattern}}); ok != want {
			t.Errorf("%q: %t", pattern, ok)
		}
	}
	for _, method := range []string{"", "G T", "GET\r\n"} {
		if _, ok := newTestMux([]testRoute{{method, "/"}}); ok {
			t.Errorf("the method %q is accepted", method)
		}
	}
	for _, c := range []struct {
		first, second string
		want          bool
	}{
		{"/a/{y}", "/{x}/b", false},
		{"/{x}", "/{y}", false},
		{"/a", "/a", false},
		{"/a/b", "/{x}/b", true},
		{"/a/{y}", "/b/{y}", true},
		{"/", "/{x}", true},
	} {
		if _, ok := newTestMux([]testRoute{{"GET", c.first}, {"GET", c.second}}); ok != c.want {
			t.Errorf("%q and %q: %t", c.first, c.second, ok)
		}
		if _, ok := newTestMux([]testRoute{{"GET", c.first}, {"PUT", c.second}}); !ok {
			t.Errorf("%q and %q conflict, but have different methods", c.first, c.second)
		}
	}
}

func TestMux(t *testing.T) {
	routes := []testRoute{{"GET", "/docs/{doc}"}, {"GET", "/docs/new"}, {"POST", "/docs/{doc}"},
		{"GET", "/{kind}/{id}"}, {"DELETE", "/docs/{doc}"}, {"GET", "/"}}
	found := func(method, pattern string, values ...string) string {
		return "found " + hx(method) + ":" + hx(pattern) + " " + strings.Join(values, ",")
	}
	value := func(name, value string) string { return hx(name) + ":" + hx(value) }
	for i := range 2 {
		m, ok := newTestMux(routes)
		if !ok {
			t.Fatal("Handle panics")
		}
		for _, c := range []struct{ method, target, want string }{
			{"GET", "/docs/plan?x=1", found("GET", "/docs/{doc}", value("doc", "plan"))},
			{"GET", "/docs/a%2Fb", found("GET", "/docs/{doc}", value("doc", "a/b"))},
			{"GET", "/docs/new", found("GET", "/docs/new")},
			{"GET", "/docs/%6Eew", found("GET", "/docs/new")},
			{"POST", "/docs/new", found("POST", "/docs/{doc}", value("doc", "new"))},
			{"GET", "/users/7", found("GET", "/{kind}/{id}", value("kind", "users"), value("id", "7"))},
			{"GET", "/", found("GET", "/")},
			{"PUT", "/docs/plan", "refused 405 " + hx("DELETE, GET, POST")},
			{"DELETE", "/", "refused 405 " + hx("GET")},
			{"get", "/", "refused 405 " + hx("GET")},
			{"GET", "/docs/", "refused 404 "},
			{"GET", "/docs/a/b", "refused 404 "},
			{"GET", "/docs/%", "refused 400 "},
		} {
			if got := ask(m, c.method, c.target); got != c.want {
				t.Errorf("order %d, %s %s: %s, not %s", i, c.method, c.target, got, c.want)
			}
		}
		slices.Reverse(routes)
	}
}

func randomRoutes(rng *rand.Rand) []testRoute {
	parts := []string{"a", "a", "b", "{x}", "{x}", "{y}", ""}
	if rng.Intn(10) == 0 {
		parts = append(parts, "{", "{}", "a{x}", "}")
	}
	var routes []testRoute
	for range 1 + rng.Intn(5) {
		pattern := ""
		for range 1 + rng.Intn(3) {
			pattern += "/" + parts[rng.Intn(len(parts))]
		}
		routes = append(routes, testRoute{[]string{"GET", "GET", "POST", "PUT"}[rng.Intn(4)], pattern})
	}
	return routes
}

func randomPath(rng *rand.Rand) string {
	parts := []string{"a", "a", "b", "b", "c", "%61", ""}
	path := ""
	for range 1 + rng.Intn(3) {
		path += "/" + parts[rng.Intn(len(parts))]
	}
	return path
}

func TestMuxAgreesWithModel(t *testing.T) {
	rng := rand.New(rand.NewSource(6))
	count := map[string]int{}
	var got, queries []string
	for range 20000 {
		routes := randomRoutes(rng)
		var texts []string
		for _, route := range routes {
			texts = append(texts, hx(route.method)+":"+hx(route.pattern))
		}
		method, target := []string{"GET", "GET", "POST", "PATCH"}[rng.Intn(4)], randomPath(rng)
		queries = append(queries, fmt.Sprintf("route %s %s %s", strings.Join(texts, ","), hx(method), hx(target)))

		m, ok := newTestMux(routes)
		if !ok {
			got = append(got, "invalid")
			continue
		}
		answer := ask(m, method, target)
		got = append(got, answer)

		// The order of the routes does not matter.
		rng.Shuffle(len(routes), func(i, j int) { routes[i], routes[j] = routes[j], routes[i] })
		shuffled, ok := newTestMux(routes)
		if !ok {
			t.Fatalf("%q panics only in this order", routes)
		}
		if other := ask(shuffled, method, target); other != answer {
			t.Fatalf("%q, %s %s: %s, but before %s", routes, method, target, other, answer)
		}
	}
	for i, want := range askModel(t, queries) {
		if got[i] != want {
			t.Fatalf("%s\n   Go: %s\n Lean: %s", queries[i], got[i], want)
		}
		words := strings.Fields(want)
		if words[0] == "refused" {
			words[0] = words[1]
		}
		count[words[0]]++
	}
	t.Log(count)
	for _, kind := range []string{"invalid", "found", "404", "405"} {
		if count[kind] < 500 {
			t.Errorf("only %d answers are %s: the comparison says little about them", count[kind], kind)
		}
	}
}

// http.ServeMux accepts and refuses the same sets of routes, and chooses the same ones. Left out is what
// it does in another way: empty segments, a name that is twice in a pattern, a "}" alone, and the method
// HEAD.
func TestMuxAgreesWithServeMux(t *testing.T) {
	rng := rand.New(rand.NewSource(7))
	accepted, found := 0, 0
	for range 20000 {
		routes := randomRoutes(rng)
		if slices.ContainsFunc(routes, func(route testRoute) bool {
			p := route.pattern + "/"
			return strings.Contains(p, "//") || strings.Contains(p, "/}/") ||
				strings.Count(p, "{x}") > 1 || strings.Count(p, "{y}") > 1
		}) {
			continue
		}
		target := randomPath(rng)
		if strings.Contains(target+"/", "//") {
			continue
		}
		mux, wantOK := newServeMux(routes)
		m, ok := newTestMux(routes)
		if ok != wantOK {
			t.Fatalf("%q: %t, not %t", routes, ok, wantOK)
		}
		if !ok {
			continue
		}
		accepted++
		request, err := http.NewRequest("GET", "http://host"+target, nil)
		if err != nil {
			t.Fatal(err)
		}
		_, chosen := mux.Handler(request)
		got := ask(m, "GET", target)
		if chosen == "" {
			if !strings.HasPrefix(got, "refused 40") {
				t.Fatalf("%q, %s: %s, but none", routes, target, got)
			}
			continue
		}
		found++
		method, pattern, _ := strings.Cut(chosen, " ")
		if !strings.HasPrefix(got, "found "+hx(method)+":"+hx(pattern)+" ") {
			t.Fatalf("%q, %s: %s, not %s", routes, target, got, chosen)
		}
	}
	t.Log("accepted:", accepted, "found:", found)
	if accepted < 1000 || found < 300 {
		t.Errorf("only %d are accepted, %d find a route: the comparison says little", accepted, found)
	}
}

func newServeMux(routes []testRoute) (mux *http.ServeMux, ok bool) {
	defer func() {
		if recover() != nil {
			mux, ok = nil, false
		}
	}()
	mux = http.NewServeMux()
	for _, route := range routes {
		mux.HandleFunc(route.method+" "+route.pattern, func(http.ResponseWriter, *http.Request) {})
	}
	return mux, true
}
