package main

import (
	"io"
	"net"
	"net/http"
	"net/http/httptest"
	"testing"

	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/tcp"
)

// checker is an HTTP server that accepts some credentials. It sends what it is asked to asked.
func checker(t *testing.T) (address string, asked chan string) {
	asked = make(chan string, 100)
	s := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		credentials := r.Header.Get("Authorization")
		asked <- r.Method + " " + r.URL.Path + " " + credentials
		switch credentials {
		case "Bearer let-me-in":
			io.WriteString(w, "welcome")
		case "Bearer elsewhere":
			http.Redirect(w, r, "/login", http.StatusFound)
		case "Bearer broken":
			w.Header().Set("Content-Length", "100") // the server closes the connection after 3 bytes
			io.WriteString(w, "abc")
		default:
			w.WriteHeader(http.StatusForbidden)
		}
	}))
	t.Cleanup(s.Close)
	return s.Listener.Addr().String(), asked
}

func serve(t *testing.T, g *guard) (url string) {
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	go wandler.Serve(tcp.AddListener(l), g, wandler.Config{})
	return "http://" + l.Addr().String()
}

func get(t *testing.T, url string, credentials ...string) (status int, body string) {
	t.Helper()
	r, err := http.NewRequest("GET", url, nil)
	if err != nil {
		t.Fatal(err)
	}
	r.Header["Authorization"] = credentials
	resp, err := http.DefaultClient.Do(r)
	if err != nil {
		t.Fatal(err)
	}
	defer resp.Body.Close()
	got, err := io.ReadAll(resp.Body)
	if err != nil {
		t.Fatal(err)
	}
	return resp.StatusCode, string(got)
}

func TestGuard(t *testing.T) {
	address, asked := checker(t)
	url := serve(t, &guard{checker: address, content: "the plan"})
	for _, c := range []struct {
		credentials string
		status      int
		body        string
	}{
		{"Bearer let-me-in", 200, "the plan"},
		{"Bearer guess", 403, "Forbidden\n"},
		{"Bearer elsewhere", 403, "Forbidden\n"},
		{"Bearer broken", 502, "Bad Gateway\n"},
		{"Bearer let-me-in", 200, "the plan"},
	} {
		if status, body := get(t, url, c.credentials); status != c.status || body != c.body {
			t.Errorf("%q: %d %q, not %d %q", c.credentials, status, body, c.status, c.body)
		}
		if question := <-asked; question != "GET /check "+c.credentials {
			t.Errorf("the checker got %q for %q", question, c.credentials)
		}
	}
	for _, credentials := range [][]string{nil, {"Bearer let-me-in", "Bearer let-me-in"}} {
		if status, body := get(t, url, credentials...); status != 401 || body != "Unauthorized\n" {
			t.Errorf("%q: %d %q, not 401", credentials, status, body)
		}
	}
	if len(asked) != 0 {
		t.Errorf("the checker got %q for a request without credentials", <-asked)
	}
}

// With no checker at all, nobody gets the document.
func TestNoChecker(t *testing.T) {
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	nobody := l.Addr().String()
	l.Close()
	url := serve(t, &guard{checker: nobody, content: "the plan"})
	if status, body := get(t, url, "Bearer let-me-in"); status != 502 || body != "Bad Gateway\n" {
		t.Errorf("%d %q, not 502", status, body)
	}
}
