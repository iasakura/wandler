package tickets_test

import (
	"crypto/rand"
	"io"
	"net"
	"net/http"
	"testing"
	"time"

	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/examples/tickets"
	"github.com/iasakura/wandler/tcp"
)

// start starts an office. It returns a function that sends a request and returns the status and
// the ticket that was issued.
func start(t *testing.T, newTicket func() string, lifetime time.Duration) func(method, path, ticket string) (int, string) {
	t.Helper()
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	go wandler.Serve(tcp.AddListener(l), tickets.New(newTicket, lifetime), wandler.Config{})
	return func(method, path, ticket string) (int, string) {
		t.Helper()
		req, err := http.NewRequest(method, "http://"+l.Addr().String()+path, nil)
		if err != nil {
			t.Fatal(err)
		}
		if ticket != "" {
			req.AddCookie(&http.Cookie{Name: "ticket", Value: ticket})
		}
		resp, err := http.DefaultClient.Do(req)
		if err != nil {
			t.Fatal(err)
		}
		defer resp.Body.Close()
		if _, err := io.Copy(io.Discard, resp.Body); err != nil {
			t.Fatal(err)
		}
		for _, c := range resp.Cookies() {
			if c.Name == "ticket" && c.HttpOnly && c.SameSite == http.SameSiteStrictMode {
				return resp.StatusCode, c.Value
			}
		}
		return resp.StatusCode, ""
	}
}

func TestTickets(t *testing.T) {
	send := start(t, rand.Text, time.Hour)
	status, ticket := send("POST", "/ticket", "")
	if status != 200 || ticket == "" {
		t.Fatalf("POST /ticket: %d, ticket %q", status, ticket)
	}
	for _, test := range []struct {
		method, path, ticket string
		want                 int
	}{
		{"GET", "/show", ticket, 200},
		{"GET", "/show", ticket, 200},
		{"GET", "/show", "", 403},
		{"GET", "/show", "another", 403},
		{"GET", "/shows", ticket, 404},
		{"POST", "/show", ticket, 404},
		{"GET", "/ticket", "", 404},
	} {
		if got, _ := send(test.method, test.path, test.ticket); got != test.want {
			t.Errorf("%s %s with ticket %q: %d, want %d", test.method, test.path, test.ticket, got, test.want)
		}
	}
}

func TestTicketExpires(t *testing.T) {
	const lifetime = time.Second
	send := start(t, rand.Text, lifetime)
	beforeIssue := time.Now()
	_, ticket := send("POST", "/ticket", "")
	afterIssue := time.Now()
	entered := 0
	for {
		beforeEntry := time.Now()
		status, _ := send("GET", "/show", ticket)
		if status == 403 {
			if passed := time.Since(beforeIssue); passed < lifetime {
				t.Errorf("refused after at most %v", passed)
			}
			break
		}
		if passed := beforeEntry.Sub(afterIssue); passed >= lifetime {
			t.Fatalf("let in after at least %v", passed)
		}
		entered++
		time.Sleep(10 * time.Millisecond)
	}
	if entered == 0 {
		t.Error("the ticket never worked")
	}
	if status, _ := send("GET", "/show", ticket); status != 403 {
		t.Errorf("once refused, then %d", status)
	}
}

// A ticket is never issued twice.
func TestTicketsDiffer(t *testing.T) {
	next := 0
	send := start(t, func() string {
		next++
		return []string{"a", "a", "a", "b"}[next-1]
	}, time.Hour)
	_, first := send("POST", "/ticket", "")
	_, second := send("POST", "/ticket", "")
	if first != "a" || second != "b" {
		t.Errorf("tickets %q and %q", first, second)
	}
}
