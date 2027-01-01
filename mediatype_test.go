package wandler

import "testing"

// Wandler/Json/Tests.lean has the same cases.
func TestHasType(t *testing.T) {
	for _, test := range []struct {
		contentTypes []string
		want         bool
	}{
		{[]string{"application/json"}, true},
		{[]string{"Application/JSON; charset=utf-8"}, true},
		{[]string{"application/json ;x"}, true},
		{nil, false},
		{[]string{"application/json", "application/json"}, false},
		{[]string{"text/plain"}, false},
		{[]string{"text/plain; application/json"}, false},
		{[]string{"application/jsonp"}, false},
		{[]string{"application/problem+json"}, false},
	} {
		r := &Request{Method: "POST", Target: "/"}
		for _, value := range test.contentTypes {
			r.Fields = append(r.Fields, Field{Name: "Content-Type", Value: value})
		}
		if got := r.HasType("application/json"); got != test.want {
			t.Errorf("with the types %q: %t", test.contentTypes, got)
		}
	}
}
