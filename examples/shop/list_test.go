package shop_test

import (
	"crypto/rand"
	"fmt"
	"slices"
	"strings"
	"sync"
	"testing"

	"github.com/iasakura/wandler/kv/store"
)

// keyOf returns the key in a line of a list.
func keyOf(line string) string {
	key, _, _ := strings.Cut(strings.TrimPrefix(line, "/orders/"), " ")
	return key
}

// readAll reads the orders of the user with this token, in pages of limit orders. It returns the lines.
func readAll(t *testing.T, send request, token string, limit int) []string {
	t.Helper()
	var all []string
	after := ""
	for {
		status, answer, _ := send("GET", fmt.Sprintf("/orders?limit=%d&after=%s", limit, after), token, "")
		if status == 503 {
			continue // orders of the page have changed each time
		}
		lines := strings.Split(answer, "\n")
		lines = lines[:len(lines)-1]
		if status != 200 || len(lines) > limit {
			t.Errorf("a page of %d after %q: %d %q", limit, after, status, answer)
			return all
		}
		all = append(all, lines...)
		if len(lines) < limit {
			return all
		}
		after = keyOf(lines[len(lines)-1])
	}
}

func TestList(t *testing.T) {
	_, p, send := start(t, rand.Text, unexpected(t))
	check := checker(t, send)
	alice := check("POST", "/login/alice", "", "alice-secret", 200, "Logged in\n")
	bob := check("POST", "/login/bob", "", "bob-secret", 200, "Logged in\n")
	carol := check("POST", "/login/carol", "", "carol-secret", 200, "Logged in\n")
	dave := check("POST", "/login/dave", "", "dave-secret", 200, "Logged in\n")

	check("GET", "/orders", alice, "", 200, "")
	p.answer("charge north b 2\n", "declined\n")
	p.answer("charge north c 3\n", "")
	check("PUT", "/orders/c", alice, "3", 202, "pending\n")
	check("PUT", "/orders/a", alice, "1", 200, "paid\n")
	check("PUT", "/orders/b", bob, "2", 402, "declined\n")
	check("PUT", "/orders/B", bob, "0", 200, "paid\n")
	check("PUT", "/orders/a", carol, "9", 200, "paid\n")
	check("PUT", "/orders/paid", carol, "8", 200, "paid\n")
	const upper, a, b, c = "/orders/B paid 0\n", "/orders/a paid 1\n", "/orders/b declined 2\n", "/orders/c placed 3\n"
	for _, token := range []string{alice, bob} {
		for query, want := range map[string]string{
			"":                        upper + a + b + c, // in the order of the bytes
			"?":                       upper + a + b + c,
			"?limit=1000":             upper + a + b + c,
			"?limit=4":                upper + a + b + c,
			"?limit=3":                upper + a + b,
			"?limit=0001":             upper,
			"?after=":                 upper + a + b + c,
			"?after=a":                b + c,
			"?after=aa&limit=1":       b,
			"?limit=1&after=a":        b,
			"?after=c":                "",
			"?after=C":                a + b + c, // no order has this key
			"?after=%61":              b + c,
			"?after=%00%FF+/":         upper + a + b + c, // nor can one have this
			"?other=1&other=2&limt=1": upper + a + b + c,
		} {
			check("GET", "/orders"+query, token, "", 200, want)
		}
	}
	check("GET", "/orders", carol, "", 200, "/orders/a paid 9\n/orders/paid paid 8\n")
	check("GET", "/orders?after=a&limit=5", carol, "", 200, "/orders/paid paid 8\n")

	for _, query := range []string{"?limit=0", "?limit=1001", "?limit=", "?limit", "?limit=-1", "?limit=x", "?limit=1%20",
		"?limit=18446744073709551617", "?limit=1&limit=1", "?after=a&after=b"} {
		check("GET", "/orders"+query, alice, "", 400, bad)
		check("GET", "/orders"+query, "", "", 403, forbidden)
	}
	for _, query := range []string{"?after=%6", "?x=%zz"} { // no request has such a target
		check("GET", "/orders"+query, alice, "", 400, bad)
	}
	for _, token := range []string{"", "unknown", dave} {
		check("GET", "/orders", token, "", 403, forbidden)
		check("GET", "/orders?after=zzz", token, "", 403, forbidden)
	}
	check("GET", "/orders/", alice, "", 404, "Not Found\n")
	check("PUT", "/orders", alice, "1", 405, "Method Not Allowed\n")
	check("POST", "/logout", alice, "", 200, "Logged out\n")
	check("GET", "/orders", alice, "", 403, forbidden)
}

// A list says nothing if its view fails. It does not depend on Commits, but that somebody may not read one does.
func TestListFails(t *testing.T) {
	db, _, send := start(t, rand.Text, unexpected(t))
	check := checker(t, send)
	alice := check("POST", "/login/alice", "", "alice-secret", 200, "Logged in\n")
	check("PUT", "/orders/k", alice, "5", 200, "paid\n")
	for _, table := range []string{"sessions", "tenants"} {
		for _, times := range []int{1, 1 + tries} { // in the view, and then in the transaction that looks again
			db.failGets(table, times)
			check("GET", "/orders", alice, "", 503, unavailable)
		}
	}
	for _, call := range []string{"View", "List", "End"} {
		db.mu.Lock()
		db.failView = call
		db.mu.Unlock()
		check("GET", "/orders", alice, "", 503, unavailable)
		check("GET", "/orders", alice, "", 200, "/orders/k paid 5\n")
	}
	db.failCommits(store.Failed, 0, tries)
	check("GET", "/orders", alice, "", 200, "/orders/k paid 5\n")
	check("GET", "/orders", "unknown", "", 503, unavailable)
	check("GET", "/orders", "unknown", "", 403, forbidden)
	// The shop writes no orders like these.
	db.Set("amounts/north", "broken", "1")
	check("GET", "/orders", alice, "", 503, unavailable)
	db.Set("states/north", "other", "paid")
	check("GET", "/orders", alice, "", 503, unavailable)
	db.Set("states/north", "broken", "sent")
	check("GET", "/orders?limit=1", alice, "", 503, unavailable)
	check("GET", "/orders?after=broken&limit=1", alice, "", 200, "/orders/k paid 5\n")
}

// While others place orders, somebody reads all pages again and again. What was there before the first page is in the
// pages once, with the right amount, and the keys are in their order.
func TestListConcurrent(t *testing.T) {
	_, p, first := start(t, rand.Text, unexpected(t))
	servers := []request{first, serve(t, p.address, rand.Text, unexpected(t))}
	const writers, orders, limit = 4, 40, 7
	var mu sync.Mutex
	var told []string // the lines of the orders that the writers were told are paid
	var wg sync.WaitGroup
	done := make(chan bool)
	for writer := range writers {
		wg.Go(func() {
			send := servers[writer%2]
			_, _, token := send("POST", "/login/alice", "", "alice-secret")
			for order := range orders {
				key := fmt.Sprintf("k%02d-%d", order*17%orders, writer)
				amount := fmt.Sprint(1000*writer + order)
				if status, answer, _ := send("PUT", "/orders/"+key, token, amount); status != 200 {
					t.Errorf("PUT %s: %d %q", key, status, answer)
				}
				mu.Lock()
				told = append(told, "/orders/"+key+" paid "+amount)
				mu.Unlock()
			}
		})
	}
	go func() { wg.Wait(); close(done) }()
	_, _, token := first("POST", "/login/bob", "", "bob-secret")
	for round, ended := 0, false; !ended; round++ {
		select {
		case <-done:
			ended = true
		default:
		}
		mu.Lock()
		before := slices.Clone(told)
		mu.Unlock()
		lines := readAll(t, servers[round%2], token, limit)
		for i := 1; i < len(lines); i++ {
			if keyOf(lines[i-1]) >= keyOf(lines[i]) {
				t.Errorf("%q comes before %q", lines[i-1], lines[i])
			}
		}
		for _, line := range before {
			if !slices.Contains(lines, line) {
				t.Errorf("%q is missing in %q", line, lines)
			}
		}
		if ended && len(lines) != writers*orders {
			t.Errorf("%d orders at the end, not %d", len(lines), writers*orders)
		}
	}
}
