package docssnap_test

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
	"github.com/iasakura/wandler/examples/docssnap"
	"github.com/iasakura/wandler/snapkv"
	"github.com/iasakura/wandler/snapkv/store"
	"github.com/iasakura/wandler/tcp"
)

// A flaky database is a store.Memory whose next calls can be made to fail.
type flaky struct {
	*store.Memory
	mu sync.Mutex
	// How many of the next calls fail.
	begins, gets, commits int
	// The next commit that writes ends with Unknown, after it has written.
	unknown bool
}

func (f *flaky) fail(count *int) bool {
	f.mu.Lock()
	defer f.mu.Unlock()
	if *count == 0 {
		return false
	}
	*count--
	return true
}

func (f *flaky) Begin() (store.Txn, error) {
	if f.fail(&f.begins) {
		return nil, errors.New("cannot begin")
	}
	tx, _ := f.Memory.Begin()
	return &flakyTxn{Txn: tx, f: f}, nil
}

type flakyTxn struct {
	store.Txn
	f *flaky
}

func (x *flakyTxn) Get(table string, key string) (string, bool, error) {
	if x.f.fail(&x.f.gets) {
		return "", false, errors.New("cannot read")
	}
	return x.Txn.Get(table, key)
}

func (x *flakyTxn) Commit(writes []store.Write) uint64 {
	if x.f.fail(&x.f.commits) {
		return store.Failed
	}
	x.f.mu.Lock()
	unknown := x.f.unknown
	x.f.unknown = false
	x.f.mu.Unlock()
	outcome := x.Txn.Commit(writes)
	if unknown {
		return store.Unknown
	}
	return outcome
}

func (f *flaky) set(change func(f *flaky)) {
	f.mu.Lock()
	defer f.mu.Unlock()
	change(f)
}

// value returns what a new transaction of the database reads.
func value(db *flaky, table string, key string) (string, bool) {
	tx, _ := db.Memory.Begin()
	got, found, _ := tx.Get(table, key)
	return got, found
}

// start starts a server on a database where alice and bob have passwords, and alice may read
// plan. It returns the database and a function that sends a request and returns the status, the
// body, and the cookie that was set.
func start(t *testing.T, newToken func() string, stop func()) (*flaky, func(method, path, token, body string) (int, string, string)) {
	t.Helper()
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	db := &flaky{Memory: store.NewMemory()}
	db.Set("passwords", "alice", "a-secret")
	db.Set("passwords", "bob", "b-secret")
	db.Set("contents", "plan", "the plan")
	db.Set("readers/plan", "alice", "")
	snapkv.Use(db)
	go wandler.Serve(tcp.AddListener(l), docssnap.New(newToken, stop), wandler.Config{})
	return db, func(method, path, token, body string) (int, string, string) {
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
	if got, _ := value(db, "sessions", alice); got != "+alice" {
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
	check("POST", "/unshare/plan", alice, "alice", 200, "Unshared\n")
	check("GET", "/docs/plan", alice, "", 403, no)
	db.Set("readers/plan", "alice", "")

	check("GET", "/docs/other", alice, "", 403, no)
	check("GET", "/", alice, "", 404, "Not Found\n")
	check("GET", "/docs/", alice, "", 404, "Not Found\n")
	check("DELETE", "/docs/plan", alice, "", 405, "Method Not Allowed\n")
	check("GET", "/docs/pl%61n?x=1", alice, "", 200, "the plan")

	// The database fails up to three times: the transaction is tried again.
	db.set(func(f *flaky) { f.gets = 1 })
	check("GET", "/docs/plan", alice, "", 200, "the plan")
	db.set(func(f *flaky) { f.begins = 3 })
	check("GET", "/docs/plan", alice, "", 200, "the plan")
	db.set(func(f *flaky) { f.commits = 3 })
	check("POST", "/share/plan", alice, "bob", 200, "Shared\n")
	check("GET", "/docs/plan", bob, "", 200, "the plan")
	db.set(func(f *flaky) { f.begins, f.gets, f.commits = 1, 1, 1 })
	check("POST", "/unshare/plan", alice, "bob", 200, "Unshared\n")
	check("GET", "/docs/plan", bob, "", 403, no)

	// It fails four times: the request is denied, and nothing is written. A read that failed is
	// not taken for a missing row: the first try of this request reads no session.
	db.set(func(f *flaky) { f.gets = 4 })
	check("GET", "/docs/plan", alice, "", 403, no)
	db.set(func(f *flaky) { f.gets = 3 })
	check("GET", "/docs/plan", alice, "", 200, "the plan")
	db.set(func(f *flaky) { f.commits = 4 })
	check("POST", "/share/plan", alice, "bob", 403, no)
	check("GET", "/docs/plan", bob, "", 403, no)
	db.set(func(f *flaky) { f.begins = 4 })
	check("POST", "/logout", alice, "", 403, no)
	check("GET", "/docs/plan", alice, "", 200, "the plan")
	db.set(func(f *flaky) { f.commits = 4 })
	check("POST", "/login/bob", "", "b-secret", 403, no)

	check("POST", "/logout", alice, "", 200, "Logged out\n")
	check("POST", "/logout", alice, "", 403, no)
	check("GET", "/docs/plan", alice, "", 403, no)
	if got, found := value(db, "sessions", alice); got != "" || !found {
		t.Errorf("after the logout, the session of alice is %q, %v", got, found)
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

// Requests at the same time conflict: the logins of one user all write back the password. A
// request whose four tries all fail is denied, so a client tries again.
func TestConcurrent(t *testing.T) {
	_, send := start(t, rand.Text, unexpected(t))
	until := func(method, path, token, body string) string {
		for {
			if status, _, cookie := send(method, path, token, body); status == 200 {
				return cookie
			}
		}
	}
	var wg sync.WaitGroup
	for range 8 {
		wg.Go(func() {
			for range 20 {
				token := until("POST", "/login/alice", "", "a-secret")
				if status, body, _ := send("GET", "/docs/plan", token, ""); status != 200 || body != "the plan" {
					t.Errorf("read: %d %q", status, body)
				}
				until("POST", "/share/plan", token, "bob")
				until("POST", "/logout", token, "")
				if status, _, _ := send("GET", "/docs/plan", token, ""); status != 403 {
					t.Errorf("read after logout: %d", status)
				}
				if status, _, _ := send("POST", "/share/plan", token, "carol"); status != 403 {
					t.Errorf("share after logout: %d", status)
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
	db.set(func(f *flaky) { f.unknown = true })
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
	// The process is to end. Until it does, the database is not used.
	if status, _, _ := send("POST", "/login/alice", "", "a-secret"); status != 403 {
		t.Errorf("login after an unknown outcome: %d", status)
	}
}
