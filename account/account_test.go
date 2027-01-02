package account_test

import (
	"io"
	"net"
	"net/http"
	"net/url"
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
	m.Handle("POST", "/password/{user}", accounts.ServeChangePassword)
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

// send a form with the two passwords
func change(send func(method, path, body string, fields ...string) *http.Response,
	user, current, next string) *http.Response {
	form := url.Values{"current": {current}, "new": {next}}.Encode()
	return send("POST", "/password/"+user, form, "Content-Type", "application/x-www-form-urlencoded")
}

// A change needs the password until now. After it the old password is of no use, and no session from before is good.
func TestChangePassword(t *testing.T) {
	db, send := start(t, false)
	expect(t, send("POST", "/users/alice", "alice-secret"), 201, "Registered\n")
	expect(t, send("POST", "/users/bob", "bob-secret"), 201, "Registered\n")
	login := func(user, password string) string {
		t.Helper()
		r := send("POST", "/login/"+user, password)
		expect(t, r, 200, "Logged in\n")
		return r.Cookies()[0].Value
	}
	who := func(token string) *http.Response { return send("GET", "/me", "", "Cookie", "token="+token) }
	one, two, bob := login("alice", "alice-secret"), login("alice", "alice-secret"), login("bob", "bob-secret")

	// Nothing changes with a wrong password, a short one, or a body that is no form.
	expect(t, change(send, "alice", "bob-secret", "another-secret"), 403, "Forbidden\n")
	expect(t, change(send, "carol", "", "another-secret"), 403, "Forbidden\n")
	expect(t, change(send, "alice", "alice-secret", "short12"), 400, "Bad new password\n")
	expect(t, send("POST", "/password/alice", "current=alice-secret&new=another-secret"), 400, "Bad new password\n")
	expect(t, who(one), 200, "alice")

	next := "another & secret=\x00ü"
	expect(t, change(send, "alice", "alice-secret", next), 200, "Password changed\n")
	expect(t, who(one), 403, "")
	expect(t, who(two), 403, "")
	expect(t, who(bob), 200, "bob")
	expect(t, send("POST", "/login/alice", "alice-secret"), 403, "Forbidden\n")
	expect(t, change(send, "alice", "alice-secret", "third-secret"), 403, "Forbidden\n")
	expect(t, who(login("alice", next)), 200, "alice")

	// A user who has ended all sessions as often as a number can say cannot change the password.
	db.Set("generations", "bob", "18446744073709551615")
	expect(t, change(send, "bob", "bob-secret", "another-secret"), 503, "Service Unavailable\n")
	login("bob", "bob-secret")
}

// Of many that change a password at once, one does it. The others had the password from before.
func TestChangeAtOnce(t *testing.T) {
	db, send := start(t, false)
	db.Set("passwords", "alice", secret.Hash("alice-secret"))
	var wg sync.WaitGroup
	statuses := make([]int, 4)
	for i := range statuses {
		wg.Go(func() { statuses[i] = change(send, "alice", "alice-secret", "password-"+strconv.Itoa(i)).StatusCode })
	}
	wg.Wait()
	changed := 0
	for i, status := range statuses {
		login := send("POST", "/login/alice", "password-"+strconv.Itoa(i)).StatusCode
		if status == 200 {
			changed++
		}
		if (status == 200) != (login == 200) {
			t.Errorf("changed: %d, logged in: %d", status, login)
		}
	}
	if changed != 1 {
		t.Errorf("%d have changed the password: %v", changed, statuses)
	}
}

// After MaxFailures wrong passwords nobody learns whether a password is right, until the Window is over. It is so for
// the user who was attacked only, and it ends no session.
func TestLimit(t *testing.T) {
	db, send := start(t, false)
	expect(t, send("POST", "/users/alice", "alice-secret"), 201, "Registered\n")
	expect(t, send("POST", "/users/bob", "bob-secret"), 201, "Registered\n")
	session := send("POST", "/login/alice", "alice-secret").Cookies()[0].Value
	for i := range account.MaxFailures {
		if i%2 == 0 {
			expect(t, send("POST", "/login/alice", "guess"), 403, "Forbidden\n")
		} else {
			expect(t, change(send, "alice", "guess", "another-secret"), 403, "Forbidden\n")
		}
	}
	for _, password := range []string{"guess", "alice-secret"} {
		r := send("POST", "/login/alice", password)
		expect(t, r, 429, "Too Many Requests\n")
		if r.Header.Get("Retry-After") != strconv.FormatUint(account.Window, 10) {
			t.Errorf("Retry-After: %q", r.Header.Get("Retry-After"))
		}
		expect(t, change(send, "alice", password, "another-secret"), 429, "Too Many Requests\n")
	}
	expect(t, send("GET", "/me", "", "Cookie", "token="+session), 200, "alice")
	expect(t, send("POST", "/login/bob", "bob-secret"), 200, "Logged in\n")

	// The Window is over, or the clock of another server was wrong.
	row, _, _ := db.Get("failures", "alice")
	count, start, _ := strings.Cut(row, " ")
	began, err := strconv.ParseUint(start, 10, 64)
	if count != strconv.FormatUint(account.MaxFailures, 10) || err != nil {
		t.Fatalf("the row %q", row)
	}
	for _, other := range []uint64{began - account.Window - 5, began + 2*account.Window, 1<<64 - 1, 0} {
		db.Set("failures", "alice", count+" "+strconv.FormatUint(other, 10))
		expect(t, send("POST", "/login/alice", "alice-secret"), 200, "Logged in\n")
	}
	// The next wrong one is the first of a new Window.
	expect(t, send("POST", "/login/alice", "guess"), 403, "Forbidden\n")
	if row, _, _ := db.Get("failures", "alice"); !strings.HasPrefix(row, "1 ") {
		t.Errorf("the row %q", row)
	}

	// Nobody has the name carol, so nothing is counted.
	expect(t, send("POST", "/login/carol", "guess"), 403, "Forbidden\n")
	if _, isThere, _ := db.Get("failures", "carol"); isThere {
		t.Error("the failures of a name that nobody has are counted")
	}
}

// Many wrong passwords at once get no more answers than one after the other.
func TestLimitAtOnce(t *testing.T) {
	db, send := start(t, false)
	db.Set("passwords", "alice", secret.Hash("alice-secret"))
	var wg sync.WaitGroup
	statuses := make([]int, 3*account.MaxFailures)
	for i := range statuses {
		wg.Go(func() { statuses[i] = send("POST", "/login/alice", "guess").StatusCode })
	}
	wg.Wait()
	refused := uint64(0)
	for _, status := range statuses {
		if status == 403 {
			refused++
		} else if status != 429 && status != 503 {
			t.Errorf("the status %d", status)
		}
	}
	if refused > account.MaxFailures {
		t.Errorf("%d of them were told that they are wrong", refused)
	}
}
