package main

import (
	"fmt"
	"io"
	"net/http"
	"net/http/httptest"
	"strings"
	"testing"
	"time"
)

func TestCharge(t *testing.T) {
	var record strings.Builder
	p := &provider{key: "k", delay: time.Second, record: &record, orders: map[[2]string]*order{}}
	s := httptest.NewServer(p.handler())
	defer s.Close()
	says := func(id, amount, state string) string {
		return fmt.Sprintf(`{"id":%q,"amount":%q,"state":%q}`, id, amount, state)
	}
	for _, c := range []struct {
		path, key, body string
		status          int // 0 if there is no whole response
		answer          string
		late            bool
	}{
		{"north/a", "k", `{"amount":"100"}`, 201, says("ch_1", "100", "paid"), false},
		{"north/a", "k", `{"amount":"100"}`, 200, says("ch_1", "100", "paid"), false},
		{"south/a", "k", `{"amount":"7"}`, 201, says("ch_2", "7", "paid"), false},
		{"north/b", "k", `{"amount":"101"}`, 201, says("ch_3", "101", "declined"), false},
		{"north/b", "k", `{"amount":"101"}`, 200, says("ch_3", "101", "declined"), false},
		{"north/c", "k", `{"amount":"102"}`, 0, "", false},
		{"north/c", "k", `{"amount":"102"}`, 200, says("ch_4", "102", "paid"), false},
		{"north/d", "k", `{"amount":"103"}`, 503, "", false},
		{"north/d", "k", `{"amount":"103"}`, 201, says("ch_5", "103", "paid"), false},
		{"north/e", "k", `{"amount":"104"}`, 201, says("ch_6", "104", "paid"), true},
		{"north/e", "k", `{"amount":"104"}`, 200, says("ch_6", "104", "paid"), false},
		{"north/f", "k", `{"amount":"105"}`, 0, "", false},
		{"north/f", "k", `{"amount":"105"}`, 200, says("ch_7", "105", "paid"), false},
		{"a%20b%2Fc/f", "k", `{"amount":"8"}`, 201, says("ch_8", "8", "paid"), false},
		{"north/a", "k", `{"amount":"101"}`, 409, "", false},
		{"north/g", "wrong", `{"amount":"100"}`, 401, "", false},
		{"north/g", "k", `{}`, 400, "", false},
		{"north/g", "k", `100`, 400, "", false},
		{"north", "k", `{"amount":"100"}`, 404, "", false},
	} {
		r, err := http.NewRequest("PUT", s.URL+"/charges/"+c.path, strings.NewReader(c.body))
		if err != nil {
			t.Fatal(err)
		}
		r.Header.Set("Authorization", "Bearer "+c.key)
		r.Close = true // otherwise the client asks again when a connection closes without a response
		start := time.Now()
		status, answer := 0, ""
		if resp, err := http.DefaultClient.Do(r); err == nil {
			body, err := io.ReadAll(resp.Body)
			resp.Body.Close()
			if err == nil {
				status, answer = resp.StatusCode, string(body)
			}
		}
		if status != c.status || c.answer != "" && answer != c.answer {
			t.Errorf("%s %s: %d %q, not %d %q", c.path, c.body, status, answer, c.status, c.answer)
		}
		if late := time.Since(start) >= time.Second; late != c.late {
			t.Errorf("%s %s: late = %v", c.path, c.body, late)
		}
	}
	var charged, mismatches []string
	for line := range strings.Lines(record.String()) {
		if order, ok := strings.CutPrefix(line, "charged "); ok {
			charged = append(charged, strings.TrimSpace(order))
		}
		if order, ok := strings.CutPrefix(line, "mismatch "); ok {
			mismatches = append(mismatches, strings.TrimSpace(order))
		}
	}
	if got, want := strings.Join(charged, ", "),
		"north a 100, south a 7, north c 102, north d 103, north e 104, north f 105, a%20b%2Fc f 8"; got != want {
		t.Errorf("charged %s, not %s", got, want)
	}
	if got, want := strings.Join(mismatches, ", "), "north a 101"; got != want {
		t.Errorf("mismatches %s, not %s", got, want)
	}
}
