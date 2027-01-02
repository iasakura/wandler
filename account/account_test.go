package account_test

import (
	"io"
	"net"
	"net/http"
	"strconv"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/account"
	"github.com/iasakura/wandler/clock"
	"github.com/iasakura/wandler/kv"
	"github.com/iasakura/wandler/kv/retry"
	"github.com/iasakura/wandler/kv/store"
	"github.com/iasakura/wandler/secret"
	"github.com/iasakura/wandler/tcp"
)

const lifetime = 1000

func stop() { panic("stop") }

// start starts a server with accounts on a new database. GET /me answers who has sent it, from a transaction and from a
// View.
func start(t *testing.T, isSecure bool) (*store.Memory, func(method, path, body string, fields ...string) *http.Response) {
	t.Helper()
	db := store.NewMemory()
	kv.Use(db)
	accounts := account.New(lifetime, isSecure, stop)
	m := wandler.NewMux()
	m.Handle("POST", "/users/{user}", accounts.ServeRegister)
	m.Handle("POST", "/login/{user}", accounts.ServeLogin)
	m.Handle("POST", "/logout", accounts.ServeLogout)
	m.Handle("POST", "/logout-all", accounts.ServeLogoutAll)
	m.Handle("GET", "/me", func(w *wandler.ResponseWriter, r *wandler.Request, _ []wandler.Param) {
		token, now := account.Token(r), clock.Unix()
		v := kv.BeginView()
		seen, isSeen := account.UserIn(v, token, now)
		v.End()
		user, isUser := "", false
		retry.DoOrStop(4, stop, func(t uint64) bool {
			user, isUser = account.UserOf(t, token, now)
			return true
		})
		if seen != user || isSeen != isUser {
			t.Errorf("UserIn says %q, %t, and UserOf %q, %t", seen, isSeen, user, isUser)
		}
		if !isUser {
			w.WriteHeader(403)
			return
		}
		w.Write(user)
	})
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	go wandler.Serve(tcp.AddListener(l), m, wandler.Config{})
	return db, func(method, path, body string, fields ...string) *http.Response {
		t.Helper()
		r, err := http.NewRequest(method, "http://"+l.Addr().String()+path, strings.NewReader(body))
		if err != nil {
			t.Fatal(err)
		}
		for i := 0; i < len(fields); i += 2 {
			r.Header.Set(fields[i], fields[i+1])
		}
		response, err := http.DefaultClient.Do(r)
		if err != nil {
			t.Fatal(err)
		}
		text, err := io.ReadAll(response.Body)
		if err != nil {
			t.Fatal(err)
		}
		response.Body.Close()
		response.Body = io.NopCloser(strings.NewReader(string(text)))
		return response
	}
}

func expect(t *testing.T, r *http.Response, status int, body string) {
	t.Helper()
	text, _ := io.ReadAll(r.Body)
	if r.StatusCode != status || string(text) != body {
		t.Errorf("got %d %q, want %d %q", r.StatusCode, text, status, body)
	}
}

func TestAccounts(t *testing.T) {
	_, send := start(t, true)
	for _, bad := range []struct{ path, password string }{{"/users/alice", "short12"}, {"/users/a%20b", "long enough"}} {
		expect(t, send("POST", bad.path, bad.password), 400, "Bad name or password\n")
	}
	expect(t, send("POST", "/login/alice", "alice-secret"), 403, "Forbidden\n")
	expect(t, send("POST", "/users/alice", "alice-secret"), 201, "Registered\n")
	expect(t, send("POST", "/users/alice", "other-secret"), 409, "Taken\n")
	expect(t, send("POST", "/login/alice", "other-secret"), 403, "Forbidden\n")

	// three sessions
	var tokens [3]string
	for i := range tokens {
		before := time.Now().Unix()
		r := send("POST", "/login/alice", "alice-secret")
		expect(t, r, 200, "Logged in\n")
		ends, err := strconv.ParseInt(r.Header.Get("Session-Ends"), 10, 64)
		// The clock of the machine may be set at any time, so this leaves some seconds.
		if err != nil || ends < before+lifetime-5 || ends > time.Now().Unix()+lifetime+5 {
			t.Errorf("Session-Ends: %s", r.Header.Get("Session-Ends"))
		}
		c := r.Cookies()[0]
		if c.Name != "token" || !c.HttpOnly || !c.Secure || c.SameSite != http.SameSiteStrictMode || c.Path != "/" {
			t.Errorf("the cookie %v", c)
		}
		tokens[i] = c.Value
	}
	who := func(token string) *http.Response { return send("GET", "/me", "", "Cookie", "token="+token) }
	for _, token := range tokens {
		expect(t, who(token), 200, "alice")
		expect(t, send("GET", "/me", "", "Authorization", "Bearer "+token), 200, "alice")
		// The field counts, if there are both.
		expect(t, send("GET", "/me", "", "Authorization", "Bearer x", "Cookie", "token="+token), 403, "")
		expect(t, send("GET", "/me", "", "Authorization", "Basic "+token), 403, "")
	}
	expect(t, send("GET", "/me", ""), 403, "")
	expect(t, send("POST", "/logout", ""), 403, "Forbidden\n")

	expect(t, send("POST", "/logout", "", "Cookie", "token="+tokens[0]), 200, "Logged out\n")
	expect(t, send("POST", "/logout", "", "Cookie", "token="+tokens[0]), 403, "Forbidden\n")
	expect(t, who(tokens[0]), 403, "")
	expect(t, who(tokens[1]), 200, "alice")

	// of alice only
	expect(t, send("POST", "/users/bob", "bob-secret"), 201, "Registered\n")
	bob := send("POST", "/login/bob", "bob-secret").Cookies()[0].Value
	expect(t, send("POST", "/logout-all", "", "Authorization", "Bearer "+tokens[1]), 200, "Logged out\n")
	expect(t, who(tokens[1]), 403, "")
	expect(t, who(tokens[2]), 403, "")
	expect(t, who(bob), 200, "bob")
	again := send("POST", "/login/alice", "alice-secret").Cookies()[0].Value
	expect(t, who(again), 200, "alice")
}

// A session that is over ends for all servers, also for one whose clock is behind.
func TestEnds(t *testing.T) {
	db, send := start(t, false)
	db.Set("passwords", "alice", secret.Hash("alice-secret"))
	r := send("POST", "/login/alice", "alice-secret")
	if r.Cookies()[0].Secure {
		t.Error("the cookie is for TLS only")
	}
	token := r.Cookies()[0].Value
	now := uint64(time.Now().Unix())
	at := func(now uint64) bool {
		isUser := false
		retry.DoOrStop(4, stop, func(t uint64) bool {
			_, isUser = account.UserOf(t, token, now)
			return true
		})
		return isUser
	}
	for _, step := range []struct {
		now  uint64
		want bool
	}{{now + lifetime - 100, true}, {now, true}, {now + lifetime + 100, false}, {now, false}} {
		if got := at(step.now); got != step.want {
			t.Errorf("at %d the session is good: %t", step.now-now, got)
		}
	}
}

// One of many that register a name at once gets it, and it is this one's password that is right.
func TestRegisterAtOnce(t *testing.T) {
	_, send := start(t, false)
	var wg sync.WaitGroup
	statuses := make([]int, 4)
	for i := range statuses {
		wg.Go(func() { statuses[i] = send("POST", "/users/alice", "password-"+strconv.Itoa(i)).StatusCode })
	}
	wg.Wait()
	registered := 0
	for i, status := range statuses {
		login := send("POST", "/login/alice", "password-"+strconv.Itoa(i)).StatusCode
		if status == 201 {
			registered++
		}
		if (status == 201) != (login == 200) || status != 201 && status != 409 {
			t.Errorf("registered: %d, logged in: %d", status, login)
		}
	}
	if registered != 1 {
		t.Errorf("%d have registered the name", registered)
	}
}

// The rows that no server has written are no sessions.
func TestRows(t *testing.T) {
	db := store.NewMemory()
	kv.Use(db)
	for row, want := range map[string]bool{
		"": false, "2000": false, "2000 0": false, "2000 0 alice": true, "x 0 alice": false, "1000 0 alice": false,
		"2000 1 alice": false, "2000 3 bob": true, "2000 2 bob": false, "2000 4 bob": false,
		"18446744073709551616 0 alice": false,
	} {
		db.Set("generations", "bob", "3")
		db.Set("sessions", secret.Digest("t"), row)
		v := kv.BeginView()
		_, isSeen := account.UserIn(v, "t", 1000)
		v.End()
		isUser := false
		retry.DoOrStop(4, stop, func(t uint64) bool {
			_, isUser = account.UserOf(t, "t", 1000)
			return true
		})
		if isSeen != want || isUser != want {
			t.Errorf("the row %q: UserIn says %t, and UserOf %t", row, isSeen, isUser)
		}
	}
}
