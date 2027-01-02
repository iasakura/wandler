package wandler

import (
	"fmt"
	"math/rand"
	"strings"
	"testing"
)

// newTestUploadMux makes an UploadMux as newTestMux makes a Mux. Each route reads its body while it arrives, or
// does not, as isUpload says.
func newTestUploadMux(routes []testRoute, isUpload []bool) (m *UploadMux, ok bool) {
	defer func() {
		if recover() != nil {
			m, ok = nil, false
		}
	}()
	m = NewUploadMux(10)
	for i, route := range routes {
		answer := func(w *ResponseWriter, values []Param) {
			w.Write("found " + hx(route.method) + ":" + hx(route.pattern) + " ")
			for i, p := range values {
				if i > 0 {
					w.Write(",")
				}
				w.Write(hx(p.Name) + ":" + hx(p.Value))
			}
		}
		if isUpload[i] {
			m.HandleUpload(route.method, route.pattern, func(w *ResponseWriter, r *Request, values []Param, body *Upload) {
				if body == nil {
					panic("no body")
				}
				answer(w, values)
			})
		} else {
			m.Handle(route.method, route.pattern, func(w *ResponseWriter, r *Request, values []Param) { answer(w, values) })
		}
	}
	return m, true
}

// An UploadMux takes the same routes as a Mux, and a request goes to the same one.
func TestUploadMuxAgreesWithMux(t *testing.T) {
	rng := rand.New(rand.NewSource(8))
	count := map[string]int{}
	for range 20000 {
		routes := randomRoutes(rng)
		isUpload := make([]bool, len(routes))
		for i := range isUpload {
			isUpload[i] = rng.Intn(2) == 0
		}
		mux, want := newTestMux(routes)
		m, ok := newTestUploadMux(routes, isUpload)
		if ok != want {
			t.Fatalf("%q: %t, but a Mux %t", routes, ok, want)
		}
		if !ok {
			count["invalid"]++
			continue
		}
		method, target := []string{"GET", "GET", "POST", "PATCH"}[rng.Intn(4)], randomPath(rng)
		w, other := &ResponseWriter{status: 200}, &ResponseWriter{status: 200}
		m.ServeUpload(w, &Request{Method: method, Target: target}, &Upload{state: complete})
		mux.ServeHTTP(other, &Request{Method: method, Target: target})
		got, expected := fmt.Sprint(w.status, w.fields, w.content()), fmt.Sprint(other.status, other.fields, other.content())
		if got != expected {
			t.Fatalf("%q %v, %s %s: %s, but a Mux %s", routes, isUpload, method, target, got, expected)
		}
		count[strings.Fields(got)[0]]++
	}
	t.Log(count)
	for _, kind := range []string{"invalid", "200", "404", "405"} {
		if count[kind] < 500 {
			t.Errorf("only %d answers are %s: the comparison says little about them", count[kind], kind)
		}
	}
}
