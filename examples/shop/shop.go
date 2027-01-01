// Package shop is an example application with all its data in a database and the payments at another
// server: shops whose users place orders, which a payment provider charges.
//
//	POST /login/NAME      the body is the password; the response sets the cookie "token"
//	POST /logout          revokes the token
//	PUT  /orders/KEY      places an order, with the amount in the body, and has it charged
//	GET  /orders/KEY      the state and the amount of the order
//	GET  /orders          the orders, a page at a time: GET /orders?after=KEY&limit=N
//	GET  /healthz         200 if a load balancer should send requests here, and 503 if not
//
// The users belong to tenants. A user places and reads the orders of their own tenant only, and two
// tenants may use the same key for different orders.
//
// A session ends with a logout, or with time: a login says when it will be over, by the clock of its
// server, and every server compares that with its own clock. The first server that finds a session over
// ends it for all, so that a token which was refused for this reason is not good again at a server whose
// clock is behind. The servers should have their clocks set. The responses have the field Shop-Time, with
// what the clock of the server showed, in seconds since the start of 1970, except for a 400, a 404, a 405
// and the 403 of a request without a token.
//
// The client chooses the key of an order. It can send a PUT again whenever it got no answer, a 202 or
// a 503: an order has one amount and is settled once, however often it is sent, and to however many
// servers. An order that is placed needs no second PUT: a server finds the orders that wait for the
// provider, also those of servers that have ended, and goes on with them (ResumeAll). The answers to PUT:
//
//	200 paid        the provider has charged the order
//	202 pending     the order is placed, and the provider gave no answer: the shop asks it again
//	402 declined    the provider has refused to charge it
//	409 Conflict    there is an order with this key and another amount
//
// The answer to GET /orders has a line for each order, in the order of their keys:
//
//	/orders/KEY STATE AMOUNT
//
// The state is "placed", "paid" or "declined". The page has the first N orders whose keys come after the one in
// the query, or the first N of all if the query has no "after". N is a number from 1 to 1000, and 100 if the query
// has no "limit". To get the next page, send the last key of this one as "after". A page with fewer than N lines is
// the last one. An order that was there before the first page was asked for is in one of the pages, and no key is
// in two of them. An order that is placed in the meantime may be missing.
//
// A key is 1 to 64 letters, digits, "-" and "_", and an amount 1 to 18 digits. Everything else gets a
// 400. A request without a valid token gets a 403, and one whose transaction failed a 503: then
// nothing has changed in that transaction. A transaction that fails is tried again a few times first.
//
// The database is that of package kv. Its tables:
//
//	passwords         NAME     a text that the password of the user NAME fits (package secret), and not the
//	                           password itself
//	tenants           NAME     the tenant that the user NAME belongs to
//	sessions          DIGEST   "ENDS NAME": the time when the session of NAME will be over, in seconds
//	                           since the start of 1970; "" if it has ended. DIGEST is that of the token of the
//	                           session (secret.Digest), and the token itself is not kept
//	amounts/TENANT    KEY      the amount of the order KEY of TENANT
//	states/TENANT     KEY      its state: "placed", "paid" or "declined"
//	unsettled         "KEY TENANT"   nothing: the row is there as long as the order is "placed"
//
// The provider is a server that gets one line on each connection,
//
//	charge TENANT KEY AMOUNT
//
// and answers with the line "paid" or "declined". It must charge the order KEY of TENANT once at most,
// and answer the same whenever it is asked about it again, because the shop asks again after a crash
// or a lost answer. The name of a tenant must have no spaces and no newlines.
//
// The shop counts these events for its operators (observe.Event):
//
//	transaction_retried  a transaction failed, and is tried again
//	transaction_refused  a transaction failed each time, so that the request gets a 503
//	provider_asked       the provider was asked to charge an order
//	provider_failed      and there was no answer, or one that the shop does not know
//	order_resumed        an order that waited was found by ResumeAll, and goes on
//	search_finished      ResumeAll has been through all orders that waited
package shop

import (
	"sync"

	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/clock"
	"github.com/iasakura/wandler/kv"
	"github.com/iasakura/wandler/kv/retry"
	"github.com/iasakura/wandler/observe"
	"github.com/iasakura/wandler/secret"
)

// A Server is the application. It is a wandler.Handler. It keeps nothing in memory.
type Server struct {
	mux      *wandler.Mux
	provider string
	lifetime uint64
	newToken func() string
	stop     func()
	health   *wandler.Health
}

// New makes a server that has orders charged by the provider at the TCP address provider.
//
// A session lasts for lifetime seconds after the login. All servers of one database must have the same
// lifetime, less than 1 << 63.
//
// newToken must return a string of letters, digits and other characters of a header field's name.
// That nobody can guess it is up to newToken: use rand.Text of crypto/rand.
//
// stop is called when the database cannot say whether a transaction was committed. Then the
// server does not know what to answer, so stop must not return: it should end the process.
//
// health answers GET /healthz. The program calls its Stop before it ends. Then ResumeAll begins no more orders.
func New(provider string, lifetime uint64, newToken func() string, stop func(), health *wandler.Health) *Server {
	m := wandler.NewMux()
	s := &Server{mux: m, provider: provider, lifetime: lifetime, newToken: newToken, stop: stop, health: health}
	m.Handle("POST", "/login/{user}", s.serveLogin)
	m.Handle("POST", "/logout", s.serveLogout)
	m.Handle("PUT", "/orders/{key}", s.serveOrder)
	m.Handle("GET", "/orders/{key}", s.serveRead)
	m.Handle("GET", "/orders", s.serveList)
	m.Handle("GET", "/healthz", s.serveHealth)
	return s
}

// ServeHTTP answers r.
func (s *Server) ServeHTTP(w *wandler.ResponseWriter, r *wandler.Request) {
	s.mux.ServeHTTP(w, r)
}

func (s *Server) serveLogin(w *wandler.ResponseWriter, r *wandler.Request, values []wandler.Param) {
	user, _ := wandler.Lookup(values, "user")
	s.login(w, user, r.Body, look(w))
}

func (s *Server) serveLogout(w *wandler.ResponseWriter, r *wandler.Request, values []wandler.Param) {
	token, ok := requireToken(w, r)
	if ok {
		s.logout(w, token, look(w))
	}
}

func (s *Server) serveRead(w *wandler.ResponseWriter, r *wandler.Request, values []wandler.Param) {
	token, ok := requireToken(w, r)
	if !ok {
		return
	}
	key, _ := wandler.Lookup(values, "key")
	if !isKey(key) {
		reject(w)
		return
	}
	s.read(w, token, key, look(w))
}

func (s *Server) serveList(w *wandler.ResponseWriter, r *wandler.Request, values []wandler.Param) {
	token, ok := requireToken(w, r)
	if !ok {
		return
	}
	after, limit, isPage := pageOf(r)
	if !isPage {
		reject(w)
		return
	}
	s.list(w, token, after, limit, look(w))
}

// serveOrder places the order, has it charged and settles it, each in a step of its own. The server
// may stop between two steps. Then the order stays placed, and the next PUT, or ResumeAll, goes on from there.
func (s *Server) serveOrder(w *wandler.ResponseWriter, r *wandler.Request, values []wandler.Param) {
	token, ok := requireToken(w, r)
	if !ok {
		return
	}
	key, _ := wandler.Lookup(values, "key")
	amount := r.Body
	if !isKey(key) || !isAmount(amount) {
		reject(w)
		return
	}
	tenant, isPlaced := s.place(w, token, key, amount, look(w))
	if !isPlaced {
		return
	}
	writeState(w, s.charge(tenant, key, amount))
}

// ResumeAll goes on with the orders that are placed and wait for the provider, of all tenants: it has each charged
// and settles it, as a PUT does. It returns when it has been through all of them, or soon after health.Stop. An order
// for which the provider has no answer stays placed, until the next call of ResumeAll.
//
// It asks the provider about atOnce orders at the same time (1000 at most); with 0 it does nothing. Requests and
// other servers may ask about the same orders meanwhile, because the provider charges an order once. If the process
// ends, the orders that it was asking about stay placed or are settled, as if a request had been cut off.
func (s *Server) ResumeAll(atOnce uint64) {
	if atOnce == 0 {
		return
	}
	after := ""
	for s.health.Serving() {
		// The rows are only hints: resume reads the order again. So this transaction need not commit. It writes
		// nothing, so that nobody waits for it.
		t := kv.Begin()
		rows := kv.List(t, "unsettled", after, atOnce)
		kv.Abort(t)
		if len(rows) == 0 {
			observe.Event("search_finished")
			return
		}
		var jobs sync.WaitGroup
		for _, row := range rows {
			jobs.Add(1)
			go func() {
				s.resume(row.Key)
				jobs.Done()
			}()
		}
		jobs.Wait()
		after = rows[len(rows)-1].Key
	}
}

// resume goes on with the order that a row of the table unsettled names, if it still waits for the provider.
func (s *Server) resume(row string) {
	key, tenant, isOrder := wandler.Cut(row, ' ')
	if !isOrder {
		return // the shop writes no such row
	}
	amount, waits := s.find(tenant, key)
	if waits {
		observe.Event("order_resumed")
		s.charge(tenant, key, amount)
	}
}

// serveHealth tells a load balancer whether to send requests here. It does not ask the database.
func (s *Server) serveHealth(w *wandler.ResponseWriter, r *wandler.Request, values []wandler.Param) {
	look(w)
	if !s.health.Serving() {
		unavailable(w)
		return
	}
	w.Write("OK\n")
}

// look reads the clock, and says in the response what it showed. In the model the clock shows anything.
func look(w *wandler.ResponseWriter) uint64 {
	now := clock.Unix()
	w.AddHeader("Shop-Time", wandler.FormatUint(now))
	return now
}

// requireToken returns the token of r. A request without one gets a 403.
func requireToken(w *wandler.ResponseWriter, r *wandler.Request) (string, bool) {
	token := r.Cookie("token")
	if token == "" {
		forbid(w)
		return "", false
	}
	return token, true
}

// pageOf returns the "after" and the "limit" in the query of r. It returns false if the limit is not a number from 1
// to 1000, if one of the two was sent twice, or if the query cannot be decoded. Other names are ignored.
func pageOf(r *wandler.Request) (string, uint64, bool) {
	params, isQuery := r.Query()
	if !isQuery {
		return "", 0, false
	}
	after, afters := wandler.Lookup(params, "after")
	digits, limits := wandler.Lookup(params, "limit")
	if afters > 1 || limits > 1 {
		return "", 0, false
	}
	if limits == 0 {
		digits = "100"
	}
	limit, isNumber := wandler.ParseUint(digits, 1000)
	if !isNumber || limit == 0 {
		return "", 0, false
	}
	return after, limit, true
}

// isKey says whether key may be the key of an order.
func isKey(key string) bool {
	for i := uint64(0); i < uint64(len(key)); i++ {
		if !isKeyByte(key[i]) {
			return false
		}
	}
	return key != "" && uint64(len(key)) <= 64
}

func isKeyByte(b byte) bool {
	return 'A' <= b && b <= 'Z' || 'a' <= b && b <= 'z' || '0' <= b && b <= '9' || b == '-' || b == '_'
}

// isAmount says whether amount may be the amount of an order.
func isAmount(amount string) bool {
	for i := uint64(0); i < uint64(len(amount)); i++ {
		if amount[i] < '0' || '9' < amount[i] {
			return false
		}
	}
	return amount != "" && uint64(len(amount)) <= 18
}

func forbid(w *wandler.ResponseWriter) {
	w.WriteHeader(403)
	w.Write("Forbidden\n")
}

func reject(w *wandler.ResponseWriter) {
	w.WriteHeader(400)
	w.Write("Bad Request\n")
}

func unavailable(w *wandler.ResponseWriter) {
	w.WriteHeader(503)
	w.Write("Service Unavailable\n")
}

// tries is how many times a request does a transaction, if it fails because another one has changed what it
// has read. What a transaction here reads changes three times at most while it is tried: an order is placed
// once and settled once, and a session ends once. So the fourth try does not fail for that reason, although
// many requests may be about the same order. This is also why no key is locked with kv.GetForUpdate. Only list
// reads more than one order, which could change each time: it does so in a View. The database may refuse a
// transaction for other reasons.
const tries uint64 = 4

// transact does the transaction f, and says whether it was committed: see retry.Do. If not, nothing was
// written, and what f has found out may be wrong. If the database cannot say, transact does not return.
//
// All tries are for the time that the request has read from the clock, which is the one that the response
// shows. So a session that is over by another clock in the meantime may still be used, as if the first try
// had been slow.
func (s *Server) transact(f func(t uint64) bool) bool {
	isRetry := false
	outcome := retry.Do(tries, func(t uint64) bool {
		if isRetry {
			observe.Event("transaction_retried")
		}
		isRetry = true
		return f(t)
	})
	if outcome == kv.Failed {
		observe.Event("transaction_refused")
	}
	if outcome == kv.Unknown {
		s.stop()
	}
	return outcome == kv.Committed
}

// A transaction that finds no right to what the request asks is committed too. Then the 403 is true at the moment
// of the commit.

func (s *Server) login(w *wandler.ResponseWriter, user string, password string, now uint64) {
	token := s.newToken()
	digest := secret.Digest(token)
	isRight := false
	committed := s.transact(func(t uint64) bool {
		stored, isUser := kv.Get(t, "passwords", user)
		// Checked also for a name that nobody has, so that the time does not tell who is a user.
		isRight = secret.Fits(stored, password) && isUser
		if !isRight {
			return true
		}
		_, isUsed := kv.Get(t, "sessions", digest)
		if isUsed {
			return false
		}
		kv.Put(t, "sessions", digest, wandler.FormatUint(now+s.lifetime)+" "+user)
		return true
	})
	if !committed {
		unavailable(w)
		return
	}
	if !isRight {
		forbid(w)
		return
	}
	w.AddHeader("Set-Cookie", "token="+token+"; Path=/; HttpOnly; SameSite=Strict")
	w.Write("Logged in\n")
}

func (s *Server) logout(w *wandler.ResponseWriter, token string, now uint64) {
	found := false
	committed := s.transact(func(t uint64) bool {
		_, found = userOf(t, token, now)
		if found {
			kv.Put(t, "sessions", secret.Digest(token), "")
		}
		return true
	})
	if !committed {
		unavailable(w)
		return
	}
	if !found {
		forbid(w)
		return
	}
	w.Write("Logged out\n")
}

// userOf reads, in the transaction t, who has the session token at the time now. If the session is over,
// userOf ends it: from the commit of t on it is over for every server, whatever their clocks show.
func userOf(t uint64, token string, now uint64) (string, bool) {
	digest := secret.Digest(token)
	session, _ := kv.Get(t, "sessions", digest)
	digits, user, isOpen := wandler.Cut(session, ' ')
	if !isOpen {
		return "", false
	}
	ends, _ := wandler.ParseUint(digits, 1<<64-1)
	if ends <= now {
		kv.Put(t, "sessions", digest, "")
		return "", false
	}
	return user, true
}

// tenantOf reads, in the transaction t, the tenant of the user who has the session token at the time
// now. It ends a session that is over, as userOf does.
func tenantOf(t uint64, token string, now uint64) (string, bool) {
	user, found := userOf(t, token, now)
	if !found {
		return "", false
	}
	tenant, hasTenant := kv.Get(t, "tenants", user)
	return tenant, hasTenant
}

// place places the order unless it is there, in one transaction. If the order then waits for the
// provider, place returns its tenant. Otherwise it answers the request and returns false.
func (s *Server) place(w *wandler.ResponseWriter, token string, key string, amount string, now uint64) (string, bool) {
	tenant := ""
	found := false
	placedAmount := ""
	isPlaced := false
	state := ""
	committed := s.transact(func(t uint64) bool {
		tenant, found = tenantOf(t, token, now)
		if !found {
			return true
		}
		placedAmount, isPlaced = kv.Get(t, "amounts/"+tenant, key)
		if !isPlaced {
			kv.Put(t, "unsettled", key+" "+tenant, "")
			kv.Put(t, "amounts/"+tenant, key, amount)
			kv.Put(t, "states/"+tenant, key, "placed")
			return true
		}
		state, _ = kv.Get(t, "states/"+tenant, key)
		return true
	})
	if !committed {
		unavailable(w)
		return "", false
	}
	if !found {
		forbid(w)
		return "", false
	}
	if !isPlaced {
		return tenant, true
	}
	if amount != placedAmount {
		w.WriteHeader(409)
		w.Write("Conflict\n")
		return "", false
	}
	if state == "placed" {
		return tenant, true
	}
	writeState(w, state)
	return "", false
}

// find reads the amount of an order that is in the table unsettled, and whether it is still placed. If not, find
// removes it from the table. That is only needed for orders that were settled by a program of before there was this
// table: settle removes them too.
func (s *Server) find(tenant string, key string) (string, bool) {
	amount := ""
	state := ""
	committed := s.transact(func(t uint64) bool {
		amount, _ = kv.Get(t, "amounts/"+tenant, key)
		state, _ = kv.Get(t, "states/"+tenant, key)
		if state != "placed" {
			kv.Delete(t, "unsettled", key+" "+tenant)
		}
		return true
	})
	if !committed || state != "placed" {
		return "", false
	}
	return amount, true
}

// charge has the provider charge an order that is placed, and settles the order if the provider answers. It returns
// the state of the order after that, or "" if the transaction failed.
func (s *Server) charge(tenant string, key string, amount string) string {
	observe.Event("provider_asked")
	answer, _ := wandler.AskLine(s.provider, "charge "+tenant+" "+key+" "+amount+"\n")
	if answer == "paid\n" {
		return s.settle(tenant, key, "paid")
	}
	if answer == "declined\n" {
		return s.settle(tenant, key, "declined")
	}
	observe.Event("provider_failed")
	return "placed"
}

// settle notes the outcome of the order, unless it has one, in one transaction. It returns the outcome that is then
// in the database, or "" if the transaction failed.
func (s *Server) settle(tenant string, key string, outcome string) string {
	state := ""
	committed := s.transact(func(t uint64) bool {
		state, _ = kv.Get(t, "states/"+tenant, key)
		if state == "placed" {
			kv.Put(t, "states/"+tenant, key, outcome)
			kv.Delete(t, "unsettled", key+" "+tenant)
			state = outcome
		}
		return true
	})
	if !committed {
		return ""
	}
	return state
}

// writeState answers a PUT with the state of its order, or with a 503 if state is "".
func writeState(w *wandler.ResponseWriter, state string) {
	if state == "placed" {
		w.WriteHeader(202)
		w.Write("pending\n")
		return
	}
	if state == "paid" {
		w.Write("paid\n")
		return
	}
	if state == "declined" {
		w.WriteHeader(402)
		w.Write("declined\n")
		return
	}
	unavailable(w)
}

func (s *Server) read(w *wandler.ResponseWriter, token string, key string, now uint64) {
	found := false
	amount := ""
	isPlaced := false
	state := ""
	committed := s.transact(func(t uint64) bool {
		tenant, isUser := tenantOf(t, token, now)
		found = isUser
		if !found {
			return true
		}
		amount, isPlaced = kv.Get(t, "amounts/"+tenant, key)
		state, _ = kv.Get(t, "states/"+tenant, key)
		return true
	})
	if !committed {
		unavailable(w)
		return
	}
	if !found {
		forbid(w)
		return
	}
	if !isPlaced {
		w.WriteHeader(404)
		w.Write("Not Found\n")
		return
	}
	if state != "placed" && state != "paid" && state != "declined" {
		unavailable(w) // no order has another state
		return
	}
	w.Write(state + " " + amount + "\n")
}

// tenantIn is tenantOf in a View. So it cannot end a session that is over.
func tenantIn(v kv.View, token string, now uint64) (string, bool) {
	session, _ := v.Get("sessions", secret.Digest(token))
	digits, user, isOpen := wandler.Cut(session, ' ')
	if !isOpen {
		return "", false
	}
	ends, _ := wandler.ParseUint(digits, 1<<64-1)
	if ends <= now {
		return "", false
	}
	tenant, hasTenant := v.Get("tenants", user)
	return tenant, hasTenant
}

// list answers with a page of the orders of the user's tenant. It reads in a View, so it does not fail if orders of
// the page are placed or settled in the meantime, and nobody waits for it.
func (s *Server) list(w *wandler.ResponseWriter, token string, after string, limit uint64, now uint64) {
	v := kv.BeginView()
	tenant, found := tenantIn(v, token, now)
	if !found {
		v.End()
		s.refuse(w, token, now)
		return
	}
	amounts := v.List("amounts/"+tenant, after, limit)
	states := v.List("states/"+tenant, after, limit)
	if !v.End() {
		unavailable(w)
		return
	}
	lines, fit := orderLines(amounts, states)
	if !fit {
		unavailable(w) // both tables have the same keys
		return
	}
	w.Write(string(lines))
}

// refuse answers a request for which a View has found no tenant, and it may be wrong, for the View may have failed. So
// a transaction looks again. It also ends a session that is over, as for the other requests.
func (s *Server) refuse(w *wandler.ResponseWriter, token string, now uint64) {
	committed := s.transact(func(t uint64) bool {
		_, found := tenantOf(t, token, now)
		return !found
	})
	if !committed {
		unavailable(w)
		return
	}
	forbid(w)
}

// orderLines makes the lines of a list from a page of the amounts and the same page of the states. It returns false
// if they do not fit together: if their keys differ, or a state is none of the three.
func orderLines(amounts []kv.Row, states []kv.Row) ([]byte, bool) {
	var lines []byte
	if len(amounts) != len(states) {
		return lines, false
	}
	for at, row := range amounts {
		state := states[at]
		if state.Key != row.Key || state.Value != "placed" && state.Value != "paid" && state.Value != "declined" {
			return lines, false
		}
		lines = append(lines, "/orders/"+row.Key+" "+state.Value+" "+row.Value+"\n"...)
	}
	return lines, true
}
