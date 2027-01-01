package shop_test

import (
	"crypto/rand"
	"io"
	"maps"
	"net"
	"net/http"
	"regexp"
	"strconv"
	"testing"

	"github.com/iasakura/wandler/kv/store"
	"github.com/iasakura/wandler/observe"
)

// The counters of observe.Event after each of some requests and searches.
func TestEvents(t *testing.T) {
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	address := l.Addr().String()
	l.Close()
	if !observe.Serve(address) {
		t.Fatal("cannot listen on " + address)
	}
	sample := regexp.MustCompile(`(?m)^wandler_events_total\{event="(.*)"\} (\d+)$`)
	counted := func() map[string]int {
		resp, err := http.Get("http://" + address + "/metrics")
		if err != nil {
			t.Fatal(err)
		}
		defer resp.Body.Close()
		text, err := io.ReadAll(resp.Body)
		if err != nil {
			t.Fatal(err)
		}
		counts := map[string]int{}
		for _, line := range sample.FindAllStringSubmatch(string(text), -1) {
			counts[line[1]], _ = strconv.Atoi(line[2])
		}
		return counts
	}

	db, p, send := start(t, rand.Text, unexpected(t))
	check := checker(t, send)
	before := counted()
	// since checks what was counted since the last call.
	since := func(what string, want map[string]int) {
		t.Helper()
		after := counted()
		got := map[string]int{}
		for event, n := range after {
			if n != before[event] {
				got[event] = n - before[event]
			}
		}
		before = after
		if !maps.Equal(got, want) {
			t.Errorf("%s: %v, not %v", what, got, want)
		}
	}
	alice := check("POST", "/login/alice", "", "alice-secret", 200, "Logged in\n")
	since("login", map[string]int{})
	check("PUT", "/orders/a", alice, "1", 200, "paid\n")
	since("an order", map[string]int{"provider_asked": 1})
	check("PUT", "/orders/a", alice, "1", 200, "paid\n")
	since("the same order", map[string]int{})

	db.failCommits(store.Failed, 0, 2)
	check("GET", "/orders/a", alice, "", 200, "paid 1\n")
	since("two failures", map[string]int{"transaction_retried": 2})
	db.failCommits(store.Failed, 0, tries)
	check("GET", "/orders/a", alice, "", 503, "Service Unavailable\n")
	since("only failures", map[string]int{"transaction_retried": tries - 1, "transaction_refused": 1})

	for _, answer := range []string{"", "maybe\n"} {
		p.answer("charge north b 2\n", answer)
		check("PUT", "/orders/b", alice, "2", 202, "pending\n")
		since("no answer", map[string]int{"provider_asked": 1, "provider_failed": 1})
	}
	s, health := server(p.address, unexpected(t))
	s.ResumeAll(0)
	since("no search", map[string]int{})
	s.ResumeAll(8)
	since("a search, and no answer",
		map[string]int{"order_resumed": 1, "provider_asked": 1, "provider_failed": 1, "search_finished": 1})
	p.answer("charge north b 2\n", "declined\n")
	s.ResumeAll(8)
	since("a search, and an answer", map[string]int{"order_resumed": 1, "provider_asked": 1, "search_finished": 1})
	s.ResumeAll(8)
	since("nothing waits", map[string]int{"search_finished": 1})
	health.Stop()
	s.ResumeAll(8)
	since("the server stops", map[string]int{})
}
