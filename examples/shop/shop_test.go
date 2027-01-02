package shop_test

import (
	"crypto/pbkdf2"
	"crypto/rand"
	"crypto/sha256"
	"errors"
	"fmt"
	"io"
	"net"
	"net/http"
	"net/http/httptest"
	"net/url"
	"strconv"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/examples/shop"
	"github.com/iasakura/wandler/kv"
	"github.com/iasakura/wandler/kv/store"
	"github.com/iasakura/wandler/secret"
	"github.com/iasakura/wandler/tcp"
)

const lifetime = 3600

// A flaky database is a store.Memory whose next calls can be made to fail.
type flaky struct {
	*store.Memory
	mu       sync.Mutex
	failGet  string // the next Gets in this table fail,
	getsLeft int    // so many
	failView string // the next of these calls fails: View, or List or End of a view
	// What the Commits after the next skip ones return, so many: store.Committed for what the database says.
	next        uint64
	skip        int
	commitsLeft int
}

// tries is how often the shop does a transaction that fails.
const tries = 4

func (f *flaky) Get(table string, key string) (string, bool, error) {
	f.mu.Lock()
	defer f.mu.Unlock()
	if table == f.failGet {
		f.getsLeft--
		if f.getsLeft == 0 {
			f.failGet = ""
		}
		return "", false, errors.New("cannot read")
	}
	return f.Memory.Get(table, key)
}

// fails says whether call is the one that fails, and then that is over.
func (f *flaky) fails(call string) bool {
	f.mu.Lock()
	defer f.mu.Unlock()
	if f.failView != call {
		return false
	}
	f.failView = ""
	return true
}

func (f *flaky) View() (store.View, error) {
	if f.fails("View") {
		return nil, errors.New("cannot begin")
	}
	view, err := f.Memory.View()
	return flakyView{view, f}, err
}

type flakyView struct {
	store.View
	flaky *flaky
}

func (v flakyView) Get(table string, key string) (string, bool, error) {
	if _, _, err := v.flaky.Get(table, key); err != nil {
		return "", false, err
	}
	return v.View.Get(table, key)
}

func (v flakyView) List(table string, after string, limit uint64) ([]store.Row, error) {
	if v.flaky.fails("List") {
		return nil, errors.New("cannot list")
	}
	return v.View.List(table, after, limit)
}

func (v flakyView) End() error {
	if v.flaky.fails("End") {
		return errors.New("cannot end")
	}
	return v.View.End()
}

func (f *flaky) Commit(reads []store.Read, pages []store.Page, writes []store.Write) uint64 {
	f.mu.Lock()
	defer f.mu.Unlock()
	if f.next == store.Committed || f.skip > 0 {
		f.skip--
		return f.Memory.Commit(reads, pages, writes)
	}
	outcome := f.next
	f.commitsLeft--
	if f.commitsLeft == 0 {
		f.next = store.Committed
	}
	if outcome == store.Unknown {
		f.Memory.Commit(reads, pages, writes)
	}
	return outcome
}

// failGets makes the next Gets in table fail, so many times.
func (f *flaky) failGets(table string, times int) {
	f.mu.Lock()
	defer f.mu.Unlock()
	f.failGet, f.getsLeft = table, times
}

// failCommits makes the Commits after the next skip ones return outcome, so many times.
func (f *flaky) failCommits(outcome uint64, skip int, times int) {
	f.mu.Lock()
	defer f.mu.Unlock()
	f.next, f.skip, f.commitsLeft = outcome, skip, times
}

// get returns what the database has for a key, or "-".
func (f *flaky) get(table string, key string) string {
	value, found, _ := f.Memory.Get(table, key)
	if !found {
		return "-"
	}
	return value
}

// A provider is a payment provider that gives the answers that the test has chosen. The test names an order with a line:
// "charge TENANT KEY AMOUNT\n".
type provider struct {
	address string
	mu      sync.Mutex
	asked   []string
	answers map[string]string // line to answer: "paid\n", "declined\n", "" for a 503, or the body of a 200
}

const providerKey = "key-of-the-shop"

func startProvider(t *testing.T) *provider {
	t.Helper()
	p := &provider{answers: map[string]string{}}
	p.address = serveCharges(t, p.charge)
	return p
}

// serveCharges starts an HTTP server at which charge answers the requests to charge orders. Everything else is an
// error of the test. It returns the address.
func serveCharges(t *testing.T, charge func(w http.ResponseWriter, line string)) string {
	t.Helper()
	s := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		if line, ok := lineOf(t, r); ok {
			charge(w, line)
		}
	}))
	t.Cleanup(s.Close)
	return s.Listener.Addr().String()
}

// lineOf returns the line that names the order of a request.
func lineOf(t *testing.T, r *http.Request) (string, bool) {
	path := strings.Split(r.URL.EscapedPath(), "/")
	for i := range path {
		segment, err := url.PathUnescape(path[i])
		if err != nil {
			t.Error(err)
		}
		path[i] = segment
	}
	body, err := io.ReadAll(r.Body)
	amount, before := strings.CutPrefix(string(body), `{"amount":"`)
	amount, after := strings.CutSuffix(amount, `"}`)
	if err != nil || r.Method != "PUT" || len(path) != 4 || path[1] != "charges" || !before || !after ||
		r.Header.Get("Authorization") != "Bearer "+providerKey || r.Header.Get("Content-Type") != "application/json" {
		t.Errorf("the provider got %s %s with %q and %q", r.Method, r.URL, r.Header, body)
		return "", false
	}
	return "charge " + path[2] + " " + path[3] + " " + amount + "\n", true
}

func (p *provider) charge(w http.ResponseWriter, line string) {
	p.mu.Lock()
	p.asked = append(p.asked, line)
	answer, found := p.answers[line]
	p.mu.Unlock()
	switch {
	case !found || answer == "paid\n":
		io.WriteString(w, `{"state":"paid"}`)
	case answer == "declined\n":
		io.WriteString(w, `{"state":"declined"}`)
	case answer == "":
		w.WriteHeader(503)
	default:
		io.WriteString(w, answer)
	}
}

func (p *provider) answer(line string, answer string) {
	p.mu.Lock()
	defer p.mu.Unlock()
	p.answers[line] = answer
}

// calls returns what the provider was asked since the last time.
func (p *provider) calls() []string {
	p.mu.Lock()
	defer p.mu.Unlock()
	asked := p.asked
	p.asked = nil
	return asked
}

type request func(method, path, token, body string) (status int, answer string, cookie string)

// text returns what the database keeps for password, as secret.Hash does, but with one round, so that the tests do not
// take long.
func text(password string) string {
	salt := make([]byte, 16)
	sum, err := pbkdf2.Key(sha256.New, password, salt, 1, 32)
	if err != nil {
		panic(err)
	}
	return fmt.Sprintf("pbkdf2-sha256$1$%x$%x", salt, sum)
}

// start starts a server on a database where alice and bob belong to the tenant north, carol to
// south, and dave to none. It returns the database, the provider, and a function that sends a request.
func start(t *testing.T, newToken func() string, stop func()) (*flaky, *provider, request) {
	t.Helper()
	db := &flaky{Memory: store.NewMemory(), next: store.Committed}
	for user, tenant := range map[string]string{"alice": "north", "bob": "north", "carol": "south", "dave": ""} {
		db.Set("passwords", user, text(user+"-secret"))
		if tenant != "" {
			db.Set("tenants", user, tenant)
		}
	}
	kv.Use(db)
	p := startProvider(t)
	return db, p, serve(t, p.address, newToken, stop)
}

// newServer makes a server whose provider is at this address.
func newServer(provider string, newToken func() string, stop func(), health *wandler.Health) *shop.Server {
	return shop.New(shop.Provider{Address: provider, Key: providerKey}, lifetime, newToken, stop, health)
}

// serve starts a server on the database that package kv uses.
func serve(t *testing.T, provider string, newToken func() string, stop func()) request {
	t.Helper()
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	go wandler.Serve(tcp.AddListener(l), newServer(provider, newToken, stop, wandler.NewHealth()), wandler.Config{})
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
			t.Error(err)
			return 0, "", ""
		}
		defer resp.Body.Close()
		got, err := io.ReadAll(resp.Body)
		if err != nil {
			t.Error(err)
		}
		if resp.StatusCode != 400 && resp.StatusCode != 404 && resp.StatusCode != 405 && resp.StatusCode != 403 {
			shownTime(t, resp)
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

// shownTime returns what the clock of the server showed, and checks that it is about the time. The clock may
// have been set since then, also back.
func shownTime(t *testing.T, resp *http.Response) int64 {
	t.Helper()
	shown, err := strconv.ParseInt(resp.Header.Get("Shop-Time"), 10, 64)
	if now := time.Now().Unix(); err != nil || shown < now-60 || now+60 < shown {
		t.Errorf("the response says that it is %q, and it is %d", resp.Header.Get("Shop-Time"), now)
	}
	return shown
}

func unexpected(t *testing.T) func() {
	return func() {
		t.Error("stop was called")
		select {}
	}
}

// checker returns a function that sends a request and checks the answer. It returns the cookie.
func checker(t *testing.T, send request) func(method, path, token, body string, status int, want string) string {
	return func(method, path, token, body string, status int, want string) string {
		t.Helper()
		gotStatus, got, cookie := send(method, path, token, body)
		if gotStatus != status || got != want {
			t.Fatalf("%s %s %q: %d %q, not %d %q", method, path, body, gotStatus, got, status, want)
		}
		return cookie
	}
}

const (
	forbidden   = "Forbidden\n"
	unavailable = "Service Unavailable\n"
	bad         = "Bad Request\n"
)

func TestSessions(t *testing.T) {
	db, _, send := start(t, rand.Text, unexpected(t))
	check := checker(t, send)

	check("POST", "/login/alice", "", "bob-secret", 403, forbidden)
	check("POST", "/login/mallory", "", "", 403, forbidden)
	// What the database keeps is not a way in, and a password that it has as it is fits nothing.
	check("POST", "/login/alice", "", text("alice-secret"), 403, forbidden)
	db.Set("passwords", "mallory", "mallory-secret")
	check("POST", "/login/mallory", "", "mallory-secret", 403, forbidden)
	check("POST", "/logout", "", "", 403, forbidden)
	check("POST", "/logout", "guess", "", 403, forbidden)
	check("GET", "/orders/a", "", "", 403, forbidden)
	check("GET", "/orders/a", "guess", "", 403, forbidden)
	check("PUT", "/orders/a", "", "5", 403, forbidden)
	check("PUT", "/orders/a", "guess", "5", 403, forbidden)

	alice := check("POST", "/login/alice", "", "alice-secret", 200, "Logged in\n")
	again := check("POST", "/login/alice", "", "alice-secret", 200, "Logged in\n")
	if alice == "" || again == "" || alice == again {
		t.Fatalf("tokens %q, %q", alice, again)
	}
	ends, user, _ := strings.Cut(db.get("sessions", secret.Digest(alice)), " ")
	now := time.Now().Unix()
	if at, err := strconv.ParseInt(ends, 10, 64); err != nil || user != "alice" || at < now+lifetime-60 || now+lifetime+60 < at {
		t.Errorf("at %d, the session of alice is %q", now, db.get("sessions", secret.Digest(alice)))
	}
	check("PUT", "/orders/a", alice, "5", 200, "paid\n")
	check("POST", "/logout", alice, "", 200, "Logged out\n")
	check("POST", "/logout", alice, "", 403, forbidden)
	check("GET", "/orders/a", alice, "", 403, forbidden)
	check("PUT", "/orders/a", alice, "5", 403, forbidden)
	check("GET", "/orders/a", again, "", 200, "paid 5\n")
	if got := db.get("sessions", secret.Digest(alice)); got != "" {
		t.Errorf("after the logout, the session of alice is %q", got)
	}

	// A user of no tenant can log in, and that is all.
	dave := check("POST", "/login/dave", "", "dave-secret", 200, "Logged in\n")
	check("PUT", "/orders/a", dave, "5", 403, forbidden)
	check("GET", "/orders/a", dave, "", 403, forbidden)

	check("GET", "/", again, "", 404, "Not Found\n")
	check("GET", "/orders/", again, "", 404, "Not Found\n")
	check("DELETE", "/orders/a", again, "", 405, "Method Not Allowed\n")
}

// A session that is over by the clock of one server is over for all, whatever their clocks show.
func TestExpiry(t *testing.T) {
	db, _, send := start(t, rand.Text, unexpected(t))
	check := checker(t, send)
	now := time.Now().Unix()
	digest := secret.Digest("t")
	in := func(seconds int64) string { return fmt.Sprint(now+seconds, " alice") }
	for _, c := range []struct {
		method, path, body string
		status             int
		answer             string
	}{
		{"PUT", "/orders/a", "5", 200, "paid\n"}, {"GET", "/orders/a", "", 200, "paid 5\n"},
		{"POST", "/logout", "", 200, "Logged out\n"},
	} {
		db.Set("sessions", digest, in(60))
		check(c.method, c.path, "t", c.body, c.status, c.answer)
		for _, over := range []string{in(-60), in(-1000), "0 alice"} {
			db.Set("sessions", digest, over)
			check(c.method, c.path, "t", c.body, 403, forbidden)
			if got := db.get("sessions", digest); got != "" {
				t.Errorf("%s %s: the session that is over is %q", c.method, c.path, got)
			}
			check(c.method, c.path, "t", c.body, 403, forbidden)
		}
		// If the transaction fails, the client is not told that the session is over.
		db.Set("sessions", digest, in(-60))
		db.failCommits(store.Failed, 0, tries)
		check(c.method, c.path, "t", c.body, 503, unavailable)
		if got := db.get("sessions", digest); got != in(-60) {
			t.Errorf("%s %s: after the failure, the session is %q", c.method, c.path, got)
		}
	}
	// What the database keeps is not a token, and a token that it has as it is opens nothing.
	db.Set("sessions", digest, in(60))
	check("GET", "/orders/a", digest, "", 403, forbidden)
	db.Set("sessions", "u", in(60))
	check("GET", "/orders/a", "u", "", 403, forbidden)
	// Rows that the shop does not write are no sessions.
	for _, row := range []string{"+alice", "alice", fmt.Sprint(now + 60), "x alice", " alice", "-1 alice"} {
		db.Set("sessions", digest, row)
		check("GET", "/orders/a", "t", "", 403, forbidden)
	}
	// Names may have spaces.
	db.Set("passwords", "al ice", text("secret"))
	db.Set("tenants", "al ice", "north")
	token := check("POST", "/login/al%20ice", "", "secret", 200, "Logged in\n")
	check("GET", "/orders/a", token, "", 200, "paid 5\n")
}

func TestOrders(t *testing.T) {
	db, p, send := start(t, rand.Text, unexpected(t))
	check := checker(t, send)
	calls := func(want ...string) {
		t.Helper()
		if got := p.calls(); fmt.Sprint(got) != fmt.Sprint(want) {
			t.Errorf("the provider was asked %q, not %q", got, want)
		}
	}
	alice := check("POST", "/login/alice", "", "alice-secret", 200, "Logged in\n")
	bob := check("POST", "/login/bob", "", "bob-secret", 200, "Logged in\n")
	carol := check("POST", "/login/carol", "", "carol-secret", 200, "Logged in\n")

	check("GET", "/orders/k1", alice, "", 404, "Not Found\n")
	check("PUT", "/orders/k1", alice, "100", 200, "paid\n")
	calls("charge north k1 100\n")
	check("GET", "/orders/k1", alice, "", 200, "paid 100\n")
	// The order is the tenant's. Sending it again does not ask the provider again.
	check("GET", "/orders/k1", bob, "", 200, "paid 100\n")
	check("PUT", "/orders/k1", bob, "100", 200, "paid\n")
	check("PUT", "/orders/k1", alice, "101", 409, "Conflict\n")
	check("PUT", "/orders/k1", alice, "0100", 409, "Conflict\n")
	calls()

	// The same key at another tenant is another order.
	check("GET", "/orders/k1", carol, "", 404, "Not Found\n")
	check("PUT", "/orders/k1", carol, "7", 200, "paid\n")
	calls("charge south k1 7\n")
	check("GET", "/orders/k1", alice, "", 200, "paid 100\n")
	check("GET", "/orders/k1", carol, "", 200, "paid 7\n")

	p.answer("charge north k2 200\n", "declined\n")
	check("PUT", "/orders/k2", alice, "200", 402, "declined\n")
	check("PUT", "/orders/k2", alice, "200", 402, "declined\n")
	check("PUT", "/orders/k2", alice, "201", 409, "Conflict\n")
	check("GET", "/orders/k2", alice, "", 200, "declined 200\n")
	calls("charge north k2 200\n")

	// No answer, or none that the shop understands.
	for i, answer := range []string{"", "paid", `"paid"`, `{}`, `{"state":"PAID"}`, `{"state":["paid"]}`, `{"State":"paid"}`,
		`{"state":"paid"`, `{"state":"paid"}{"state":"paid"}`, `{"state":true}`, `{"state":null,"id":"paid"}`,
		`{"charge":{"state":"paid"}}`, `{"state":"declined","state":"paid"}`, `{"state":"paid","id":1,"state":"paid"}`,
		`{"state":"paid","st\u0061te":"declined"}`, `[{"state":"paid"}]`, strings.Repeat("[", 100000)} {
		key := fmt.Sprint("k3-", i)
		line := "charge north " + key + " 300\n"
		p.answer(line, answer)
		check("PUT", "/orders/"+key, alice, "300", 202, "pending\n")
		check("GET", "/orders/"+key, alice, "", 200, "placed 300\n")
		check("PUT", "/orders/"+key, alice, "301", 409, "Conflict\n")
		calls(line)
		p.answer(line, "paid\n")
		check("PUT", "/orders/"+key, bob, "300", 200, "paid\n")
		check("GET", "/orders/"+key, alice, "", 200, "paid 300\n")
		calls(line)
	}

	// Other members do not matter, and neither does the order of the members.
	for i, answer := range []string{`{"state":"paid","id":1}`, `{"id":"ch_1","amount":"400","state":"paid"}`,
		`{"created":1.5e9,"fees":[{"state":"declined"}],"state":"paid","note":null}`, `{ "st\u0061te" : "p\u0061id" }`} {
		key := fmt.Sprint("k4-", i)
		line := "charge north " + key + " 400\n"
		p.answer(line, answer)
		check("PUT", "/orders/"+key, alice, "400", 200, "paid\n")
		calls(line)
	}
	p.answer("charge north k5 500\n", `{"state":"declined","reason":"paid"}`)
	check("PUT", "/orders/k5", alice, "500", 402, "declined\n")
	calls("charge north k5 500\n")

	for _, c := range [][3]string{{"amounts/north", "k1", "100"}, {"states/north", "k1", "paid"},
		{"amounts/south", "k1", "7"}, {"states/north", "k2", "declined"}} {
		if got := db.get(c[0], c[1]); got != c[2] {
			t.Errorf("%s has %q for %s, not %q", c[0], got, c[1], c[2])
		}
	}
}

func TestBadRequests(t *testing.T) {
	_, p, send := start(t, rand.Text, unexpected(t))
	check := checker(t, send)
	alice := check("POST", "/login/alice", "", "alice-secret", 200, "Logged in\n")

	long := strings.Repeat("k", 64)
	for _, key := range []string{long, "A-Z_a-z_0-9", "-"} {
		check("PUT", "/orders/"+key, alice, strings.Repeat("9", 18), 200, "paid\n")
		check("GET", "/orders/"+key, alice, "", 200, "paid 999999999999999999\n")
	}
	p.calls()
	for _, key := range []string{long + "k", "a.b", "a%20b", "a%0Ab", "a%2Fb", "%C3%A9"} {
		check("PUT", "/orders/"+key, alice, "1", 400, bad)
		check("GET", "/orders/"+key, alice, "", 400, bad)
		check("PUT", "/orders/"+key, "", "1", 403, forbidden)
	}
	for _, amount := range []string{"", "-1", "1.5", "1 ", "1\n", "x", strings.Repeat("9", 19)} {
		check("PUT", "/orders/new", alice, amount, 400, bad)
	}
	check("GET", "/orders/new", alice, "", 404, "Not Found\n")
	if got := p.calls(); len(got) != 0 {
		t.Errorf("the provider was asked %q", got)
	}
}

// A transaction that fails changes nothing, and the answer is 503, not one that says something of
// the database.
func TestDatabaseFails(t *testing.T) {
	db, p, send := start(t, rand.Text, unexpected(t))
	check := checker(t, send)
	alice := check("POST", "/login/alice", "", "alice-secret", 200, "Logged in\n")
	check("PUT", "/orders/old", alice, "5", 200, "paid\n")
	p.calls()

	for _, c := range []struct {
		method, path, body string
		tables             []string
	}{
		{"POST", "/login/alice", "alice-secret", []string{"passwords", "sessions"}},
		{"POST", "/login/alice", "wrong", []string{"passwords"}},
		{"POST", "/logout", "", []string{"sessions"}},
		{"PUT", "/orders/new", "5", []string{"sessions", "tenants", "amounts/north"}},
		{"PUT", "/orders/old", "5", []string{"sessions", "tenants", "amounts/north", "states/north"}},
		{"GET", "/orders/old", "", []string{"sessions", "tenants", "amounts/north", "states/north"}},
		{"GET", "/orders/new", "", []string{"sessions", "tenants", "amounts/north"}},
	} {
		for _, table := range c.tables {
			db.failGets(table, tries)
			check(c.method, c.path, alice, c.body, 503, unavailable)
		}
		db.failCommits(store.Failed, 0, tries)
		check(c.method, c.path, alice, c.body, 503, unavailable)
	}
	if got := p.calls(); len(got) != 0 {
		t.Errorf("the provider was asked %q", got)
	}
	check("GET", "/orders/new", alice, "", 404, "Not Found\n")
	check("GET", "/orders/old", alice, "", 200, "paid 5\n")

	// The order is placed and charged, and then the database does not take the outcome. The order
	// waits, and sending it again settles it.
	db.failCommits(store.Failed, 1, tries)
	check("PUT", "/orders/new", alice, "5", 503, unavailable)
	check("GET", "/orders/new", alice, "", 200, "placed 5\n")
	check("PUT", "/orders/new", alice, "5", 200, "paid\n")
	check("GET", "/orders/new", alice, "", 200, "paid 5\n")
	if got := p.calls(); len(got) != 2 || got[0] != got[1] {
		t.Errorf("the provider was asked %q", got)
	}
}

// The shop never writes an amount without a state, or another state. If the database has such an order
// all the same, the shop does not touch it.
func TestBrokenOrders(t *testing.T) {
	db, p, send := start(t, rand.Text, unexpected(t))
	check := checker(t, send)
	alice := check("POST", "/login/alice", "", "alice-secret", 200, "Logged in\n")
	db.Set("amounts/north", "k", "5")
	for _, state := range []string{"-", "", "sold"} {
		if state != "-" {
			db.Set("states/north", "k", state)
		}
		check("PUT", "/orders/k", alice, "5", 503, unavailable)
		check("GET", "/orders/k", alice, "", 503, unavailable)
		if got := db.get("states/north", "k"); got != state {
			t.Errorf("the state was %q and is %q", state, got)
		}
	}
	if got := p.calls(); len(got) != 0 {
		t.Errorf("the provider was asked %q", got)
	}
}

// Without a provider an order waits.
func TestNoProvider(t *testing.T) {
	_, p, send := start(t, rand.Text, unexpected(t))
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	nobody := l.Addr().String()
	l.Close()
	check := checker(t, serve(t, nobody, rand.Text, unexpected(t)))
	alice := check("POST", "/login/alice", "", "alice-secret", 200, "Logged in\n")
	check("PUT", "/orders/k", alice, "5", 202, "pending\n")
	check("PUT", "/orders/k", alice, "5", 202, "pending\n")
	check("GET", "/orders/k", alice, "", 200, "placed 5\n")
	// The server that has one settles the order.
	checker(t, send)("PUT", "/orders/k", alice, "5", 200, "paid\n")
	check("GET", "/orders/k", alice, "", 200, "paid 5\n")
	if got := p.calls(); len(got) != 1 {
		t.Errorf("the provider was asked %q", got)
	}
}

// A token is never issued twice, also after a logout. The password was right, so the answer is not
// 403.
func TestTokensAreNew(t *testing.T) {
	tokens := []string{"a", "a", "b", "a"}
	next := 0
	_, _, send := start(t, func() string {
		next++
		return tokens[next-1]
	}, unexpected(t))
	check := checker(t, send)
	check("POST", "/login/alice", "", "alice-secret", 200, "Logged in\n")
	check("POST", "/login/alice", "", "alice-secret", 503, unavailable)
	check("POST", "/login/alice", "", "alice-secret", 200, "Logged in\n")
	check("POST", "/logout", "a", "", 200, "Logged out\n")
	check("POST", "/login/alice", "", "alice-secret", 503, unavailable)
	check("GET", "/orders/k", "a", "", 403, forbidden)
}

// Many clients send the same orders at once, to two servers. Every order has one amount and one
// outcome, and the provider gets one message about it. No request gets a 503: each transaction is tried
// more often than what it reads can change.
func TestConcurrent(t *testing.T) {
	db, p, first := start(t, rand.Text, unexpected(t))
	servers := []request{first, serve(t, p.address, rand.Text, unexpected(t))}
	const clients, orders = 8, 20
	var wg sync.WaitGroup
	for client := range clients {
		wg.Go(func() {
			send := servers[client%2]
			_, _, token := send("POST", "/login/alice", "", "alice-secret")
			for order := range orders {
				key := fmt.Sprint("k", order)
				amount := fmt.Sprint(1 + client/2%2) // two amounts for each key
				status, answer, _ := servers[(client+order)%2]("PUT", "/orders/"+key, token, amount)
				if !(status == 200 && answer == "paid\n" || status == 409 && answer == "Conflict\n") {
					t.Errorf("PUT %s: %d %q", key, status, answer)
				}
				status, answer, _ = send("GET", "/orders/"+key, token, "")
				if status != 200 || !strings.HasSuffix(answer, " "+db.get("amounts/north", key)+"\n") {
					t.Errorf("GET %s: %d %q", key, status, answer)
				}
			}
		})
	}
	wg.Wait()
	messages := map[string]bool{}
	for _, line := range p.calls() {
		messages[line] = true
	}
	if len(messages) != orders {
		t.Errorf("%d messages for %d orders", len(messages), orders)
	}
	for order := range orders {
		key := fmt.Sprint("k", order)
		if got := db.get("states/north", key); got != "paid" {
			t.Errorf("%s is %s", key, got)
		}
		if !messages["charge north "+key+" "+db.get("amounts/north", key)+"\n"] {
			t.Errorf("no charge of the amount of %s", key)
		}
	}
}

// A client does not notice a transaction that fails fewer times than it is tried.
func TestTriesAgain(t *testing.T) {
	db, p, send := start(t, rand.Text, unexpected(t))
	check := checker(t, send)
	alice := check("POST", "/login/alice", "", "alice-secret", 200, "Logged in\n")
	again := func(method, path, body string, tables []string, status int, want string) {
		t.Helper()
		for _, table := range tables {
			db.failGets(table, tries-1)
			check(method, path, alice, body, status, want)
		}
		db.failCommits(store.Failed, 0, tries-1)
		check(method, path, alice, body, status, want)
	}
	again("POST", "/login/alice", "alice-secret", []string{"passwords", "sessions"}, 200, "Logged in\n")
	again("POST", "/login/alice", "wrong", []string{"passwords"}, 403, "Forbidden\n")
	again("GET", "/orders/k", "", []string{"sessions", "tenants", "amounts/north"}, 404, "Not Found\n")
	again("PUT", "/orders/k", "5", []string{"sessions", "tenants", "amounts/north", "states/north"}, 200, "paid\n")
	again("PUT", "/orders/k", "6", []string{"amounts/north"}, 409, "Conflict\n")
	again("GET", "/orders/k", "", []string{"states/north"}, 200, "paid 5\n")
	if got := p.calls(); len(got) != 1 {
		t.Errorf("the provider was asked %q", got)
	}
	// Here the second transaction of the PUT fails, the one that settles the order.
	db.failCommits(store.Failed, 1, tries-1)
	check("PUT", "/orders/k2", alice, "5", 200, "paid\n")
	db.failCommits(store.Failed, 0, tries-1)
	check("POST", "/logout", alice, "", 200, "Logged out\n")
	again("POST", "/logout", "", []string{"sessions"}, 403, "Forbidden\n")
}

// When the database cannot say whether it committed, the server calls stop and does not answer.
// Another server finds out from the database.
func TestUnknownOutcome(t *testing.T) {
	for _, c := range []struct {
		name   string
		skip   int // transactions of the PUT before the one in doubt
		before string
	}{
		{"place", 0, "placed 5\n"},
		{"settle", 1, "paid 5\n"},
	} {
		t.Run(c.name, func(t *testing.T) {
			stopped := make(chan bool)
			db, p, send := start(t, rand.Text, func() {
				stopped <- true
				select {}
			})
			_, _, token := send("POST", "/login/alice", "", "alice-secret")
			db.failCommits(store.Unknown, c.skip, 1)
			answered := make(chan int)
			go func() {
				status, _, _ := send("PUT", "/orders/k", token, "5")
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
			check := checker(t, serve(t, p.address, rand.Text, unexpected(t)))
			check("GET", "/orders/k", token, "", 200, c.before)
			check("PUT", "/orders/k", token, "5", 200, "paid\n")
			check("GET", "/orders/k", token, "", 200, "paid 5\n")
		})
	}
}

// GET /healthz says 200 until the program is about to end, and then 503. All else goes on.
func TestHealth(t *testing.T) {
	db := store.NewMemory()
	db.Set("passwords", "alice", text("alice-secret"))
	kv.Use(db)
	health := wandler.NewHealth()
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	number := tcp.AddListener(l)
	t.Cleanup(func() { tcp.CloseListener(number) })
	newToken := func() string { return "t" }
	go wandler.Serve(number, newServer("", newToken, unexpected(t), health), wandler.Config{})
	url := "http://" + l.Addr().String()
	check := func(what string, resp *http.Response, err error, status int, body string) {
		t.Helper()
		if err != nil {
			t.Fatal(err)
		}
		defer resp.Body.Close()
		shownTime(t, resp)
		got, err := io.ReadAll(resp.Body)
		if err != nil || resp.StatusCode != status || string(got) != body {
			t.Errorf("%s: %d %q, %v", what, resp.StatusCode, got, err)
		}
	}
	login := func() {
		t.Helper()
		resp, err := http.Post(url+"/login/alice", "text/plain", strings.NewReader("alice-secret"))
		check("login", resp, err, 200, "Logged in\n")
	}
	resp, err := http.Get(url + "/healthz")
	check("while it serves", resp, err, 200, "OK\n")
	health.Stop()
	health.Stop() // again does nothing
	resp, err = http.Get(url + "/healthz")
	check("before it ends", resp, err, 503, "Service Unavailable\n")
	login()
}
