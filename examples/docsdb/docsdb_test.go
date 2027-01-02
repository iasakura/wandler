package docsdb_test

import (
	"crypto/rand"
	"errors"
	"io"
	"net"
	"net/http"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/examples/docsdb"
	"github.com/iasakura/wandler/kv"
	"github.com/iasakura/wandler/kv/store"
	"github.com/iasakura/wandler/tcp"
)

// A flaky database is a store.Memory whose next calls can be made to fail.
type flaky struct {
	*store.Memory
	mu      sync.Mutex
	failGet bool
	// What the next calls of Commit return, which are times many. Then it is what the database says.
	next  uint64
	times int
}

func (f *flaky) Get(table string, key string) (string, bool, error) {
	f.mu.Lock()
	fail := f.failGet
	f.failGet = false
	f.mu.Unlock()
	if fail {
		return "", false, errors.New("cannot read")
	}
	return f.Memory.Get(table, key)
}

func (f *flaky) Commit(reads []store.Read, pages []store.Page, writes []store.Write) uint64 {
	f.mu.Lock()
	next := store.Committed
	if f.times > 0 {
		next = f.next
		f.times--
	}
	f.mu.Unlock()
	if next == store.Unknown {
		f.Memory.Commit(reads, pages, writes)
	}
	if next != store.Committed {
		return next
	}
	return f.Memory.Commit(reads, pages, writes)
}

func (f *flaky) failNextGet() {
	f.mu.Lock()
	defer f.mu.Unlock()
	f.failGet = true
}

func (f *flaky) nextCommits(outcome uint64, times int) {
	f.mu.Lock()
	defer f.mu.Unlock()
	f.next, f.times = outcome, times
}

// start starts a server on a database where alice and bob have passwords, and alice may read
// plan. It returns the database and a function that sends a request and returns the status, the
// body, and the cookie that was set.
func start(t *testing.T, newToken func() string, stop func()) (*flaky, func(method, path, token, body string) (int, string, string)) {
	t.Helper()
	db := &flaky{Memory: store.NewMemory()}
	db.Set("passwords", "alice", "a-secret")
	db.Set("passwords", "bob", "b-secret")
	db.Set("contents", "plan", "the plan")
	db.Set("readers/plan", "alice", "")
	kv.Use(db)
	return db, serve(t, newToken, stop)
}

// serve starts a server on the database that package kv uses. It returns a function that sends a
// request to this server and returns the status, the body, and the cookie that was set.
func serve(t *testing.T, newToken func() string, stop func()) func(method, path, token, body string) (int, string, string) {
	t.Helper()
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	go wandler.Serve(tcp.AddListener(l), docsdb.New(newToken, stop), wandler.Config{})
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

func unexpected(t *testing.T) func() {
	return func() {
		t.Error("stop was called")
		select {}
	}
}

func TestDocs(t *testing.T) {
	db, send := start(t, rand.Text, unexpected(t))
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
	if got, _, _ := db.Memory.Get("sessions", alice); got != "+alice" {
		t.Errorf("the session of alice is %q", got)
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

	// A transaction fails once or twice: the request tries again, and its client does not notice.
	db.nextCommits(store.Failed, 1)
	check("GET", "/docs/plan", alice, "", 200, "the plan")
	db.nextCommits(store.Failed, 2)
	check("POST", "/share/plan", alice, "bob", 200, "Shared\n")
	check("GET", "/docs/plan", bob, "", 200, "the plan")
	db.nextCommits(store.Failed, 2)
	check("POST", "/unshare/plan", alice, "bob", 200, "Unshared\n")
	check("GET", "/docs/plan", bob, "", 403, no)

	// The database fails: the request is denied, and nothing is written.
	db.failNextGet()
	check("GET", "/docs/plan", alice, "", 403, no)
	db.nextCommits(store.Failed, 3)
	check("GET", "/docs/plan", alice, "", 403, no)
	db.nextCommits(store.Failed, 3)
	check("POST", "/share/plan", alice, "bob", 403, no)
	check("GET", "/docs/plan", bob, "", 403, no)
	db.nextCommits(store.Failed, 3)
	check("POST", "/logout", alice, "", 403, no)
	check("GET", "/docs/plan", alice, "", 200, "the plan")
	db.nextCommits(store.Failed, 3)
	check("POST", "/login/bob", "", "b-secret", 403, no)

	check("POST", "/logout", alice, "", 200, "Logged out\n")
	check("POST", "/logout", alice, "", 403, no)
	check("GET", "/docs/plan", alice, "", 403, no)
	if got, found, _ := db.Memory.Get("sessions", alice); got != "" || !found {
		t.Errorf("after the logout, the session of alice is %q, %v", got, found)
	}
}

// Two servers that use one database are one server for their clients: what a client did at one
// of them holds at the other. Here they are in one process and use the database of package kv,
// as two processes use one database.
func TestTwoServers(t *testing.T) {
	_, first := start(t, rand.Text, unexpected(t))
	second := serve(t, rand.Text, unexpected(t))

	_, _, alice := first("POST", "/login/alice", "", "a-secret")
	if status, body, _ := second("GET", "/docs/plan", alice, ""); status != 200 || body != "the plan" {
		t.Fatalf("read at the other server: %d %q", status, body)
	}
	_, _, bob := second("POST", "/login/bob", "", "b-secret")
	if alice == "" || bob == "" || alice == bob {
		t.Fatalf("tokens %q, %q", alice, bob)
	}
	if status, _, _ := second("POST", "/share/plan", alice, "bob"); status != 200 {
		t.Fatalf("share at the other server: %d", status)
	}
	if status, body, _ := first("GET", "/docs/plan", bob, ""); status != 200 || body != "the plan" {
		t.Fatalf("read after the share at the other server: %d %q", status, body)
	}
	if status, _, _ := second("POST", "/logout", alice, ""); status != 200 {
		t.Fatalf("logout at the other server: %d", status)
	}
	if status, _, _ := first("GET", "/docs/plan", alice, ""); status != 403 {
		t.Errorf("read after the logout at the other server: %d", status)
	}
	if status, _, _ := second("GET", "/docs/plan", alice, ""); status != 403 {
		t.Errorf("read after the logout: %d", status)
	}
}

// A token is never issued twice: a login whose token is taken, or was, is denied.
func TestTokensAreNew(t *testing.T) {
	tokens := []string{"a", "a", "b", "a"}
	next := 0
	_, send := start(t, func() string {
		next++
		return tokens[next-1]
	}, unexpected(t))
	for _, want := range []string{"a", "", "b"} {
		status, _, got := send("POST", "/login/alice", "", "a-secret")
		if got != want || (status == 200) != (want != "") {
			t.Fatalf("token %q with status %d, not %q", got, status, want)
		}
	}
	send("POST", "/logout", "a", "")
	if status, _, got := send("POST", "/login/alice", "", "a-secret"); status != 403 || got != "" {
		t.Fatalf("a revoked token was issued again: %d, %q", status, got)
	}
}

func TestConcurrent(t *testing.T) {
	_, send := start(t, rand.Text, unexpected(t))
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

// When the database cannot say whether it committed, the server calls stop and does not answer.
func TestUnknownOutcome(t *testing.T) {
	stopped := make(chan bool)
	db, send := start(t, rand.Text, func() {
		stopped <- true
		select {}
	})
	_, _, token := send("POST", "/login/alice", "", "a-secret")
	db.nextCommits(store.Unknown, 1)
	answered := make(chan int)
	go func() {
		status, _, _ := send("POST", "/logout", token, "")
		answered <- status
	}()
	select {
	case <-stopped:
	case status := <-answered:
		t.Fatalf("the server answered %d", status)
	case <-time.After(10 * time.Second):
		t.Fatal("stop was not called")
	}
	select {
	case status := <-answered:
		t.Fatalf("the server answered %d after stop", status)
	case <-time.After(100 * time.Millisecond):
	}
	// The process is to end. A new one finds the logout done.
	if got, found, _ := db.Memory.Get("sessions", token); got != "" || !found {
		t.Errorf("after the logout of unknown outcome, the session is %q, %v", got, found)
	}
	if status, _, _ := send("GET", "/docs/plan", token, ""); status != 403 {
		t.Errorf("read after the logout: %d", status)
	}
}
