package docs_test

import (
	"crypto/rand"
	"io"
	"net"
	"net/http"
	"strings"
	"sync"
	"testing"

	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/examples/docs"
	"github.com/iasakura/wandler/tcp"
)

// start starts a server where alice and bob have passwords, and alice may read plan. It returns a
// function that sends a request and returns the status, the body, and the cookie that was set.
func start(t *testing.T, newToken func() string) func(method, path, token, body string) (int, string, string) {
	t.Helper()
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	server := docs.New(newToken,
		map[string]string{"alice": "a-secret", "bob": "b-secret"},
		map[string]string{"plan": "the plan"},
		map[docs.Access]bool{{Doc: "plan", User: "alice"}: true})
	go wandler.Serve(tcp.AddListener(l), server, wandler.Config{})
	return func(method, path, token, body string) (int, string, string) {
		t.Helper()
		req, err := http.NewRequest(method, "http://"+l.Addr().String()+path, strings.NewReader(body))
		if err != nil {
			t.Fatal(err)
		}
		if token != "" {
			req.AddCookie(&http.Cookie{Name: "theme", Value: "dark"})
			req.AddCookie(&http.Cookie{Name: "token", Value: token})
		}
		resp, err := http.DefaultClient.Do(req)
		if err != nil {
			t.Fatal(err)
		}
		defer resp.Body.Close()
		got, err := io.ReadAll(resp.Body)
		if err != nil {
			t.Fatal(err)
		}
		cookie := ""
		for _, c := range resp.Cookies() {
			if c.Name == "token" && c.HttpOnly && c.SameSite == http.SameSiteStrictMode {
				cookie = c.Value
			}
		}
		return resp.StatusCode, string(got), cookie
	}
}

func TestDocs(t *testing.T) {
	send := start(t, rand.Text)
	check := func(method, path, token, body string, status int, want string) string {
		t.Helper()
		gotStatus, got, cookie := send(method, path, token, body)
		if gotStatus != status || got != want {
			t.Fatalf("%s %s: %d %q, not %d %q", method, path, gotStatus, got, status, want)
		}
		return cookie
	}
	const no = "Forbidden\n"

	check("GET", "/docs/plan", "", "", 403, no)
	check("GET", "/docs/plan", "guess", "", 403, no)
	check("POST", "/login/alice", "", "b-secret", 403, no)
	check("POST", "/login/carol", "", "", 403, no)

	alice := check("POST", "/login/alice", "", "a-secret", 200, "Logged in\n")
	bob := check("POST", "/login/bob", "", "b-secret", 200, "Logged in\n")
	if alice == "" || bob == "" || alice == bob {
		t.Fatalf("tokens %q, %q", alice, bob)
	}

	check("GET", "/docs/plan", alice, "", 200, "the plan")
	check("GET", "/docs/plan", bob, "", 403, no)
	check("POST", "/share/plan", bob, "bob", 403, no)
	for _, name := range []string{"", "b ob", strings.Repeat("b", 65), strings.Repeat("\xff", 4000)} {
		check("POST", "/share/plan", alice, name, 400, "Bad user name\n")
		check("POST", "/unshare/plan", alice, name, 200, "Unshared\n")
	}
	check("POST", "/share/plan", alice, "bob", 200, "Shared\n")
	check("GET", "/docs/plan", bob, "", 200, "the plan")
	check("POST", "/unshare/plan", alice, "bob", 200, "Unshared\n")
	check("GET", "/docs/plan", bob, "", 403, no)

	check("GET", "/docs/other", alice, "", 403, no)
	check("GET", "/", alice, "", 404, "Not Found\n")
	check("GET", "/docs/", alice, "", 404, "Not Found\n")
	check("DELETE", "/docs/plan", alice, "", 405, "Method Not Allowed\n")
	check("GET", "/docs/pl%61n?x=1", alice, "", 200, "the plan")

	check("POST", "/logout", alice, "", 200, "Logged out\n")
	check("POST", "/logout", alice, "", 403, no)
	check("GET", "/docs/plan", alice, "", 403, no)
}

// A token is never issued twice, even if newToken repeats itself.
func TestTokensAreNew(t *testing.T) {
	tokens := []string{"a", "a", "b", "a", "b", "c"}
	next := 0
	send := start(t, func() string {
		next++
		return tokens[next-1]
	})
	for _, want := range []string{"a", "b", "c"} {
		_, _, got := send("POST", "/login/alice", "", "a-secret")
		if got != want {
			t.Fatalf("token %q, not %q", got, want)
		}
		send("POST", "/logout", got, "")
	}
}

func TestConcurrent(t *testing.T) {
	send := start(t, rand.Text)
	var wg sync.WaitGroup
	for range 8 {
		wg.Go(func() {
			for range 20 {
				_, _, token := send("POST", "/login/alice", "", "a-secret")
				if status, body, _ := send("GET", "/docs/plan", token, ""); status != 200 || body != "the plan" {
					t.Errorf("read: %d %q", status, body)
				}
				send("POST", "/share/plan", token, "bob")
				send("POST", "/logout", token, "")
				if status, _, _ := send("GET", "/docs/plan", token, ""); status != 403 {
					t.Errorf("read after logout: %d", status)
				}
			}
		})
	}
	wg.Wait()
}
