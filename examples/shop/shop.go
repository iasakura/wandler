// Package shop is an example application with all its data in a database and the payments at another
// server: shops whose users place orders, which a payment provider charges.
//
//	POST /login/NAME      the body is the password; the response sets the cookie "token"
//	POST /logout          revokes the token
//	PUT  /orders/KEY      places an order, with the amount in the body, and has it charged
//	GET  /orders/KEY      the state and the amount of the order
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
// servers. The answers to PUT:
//
//	200 paid        the provider has charged the order
//	202 pending     the order is placed, and the provider gave no answer: send the PUT again
//	402 declined    the provider has refused to charge it
//	409 Conflict    there is an order with this key and another amount
//
// A key is 1 to 64 letters, digits, "-" and "_", and an amount 1 to 18 digits. Everything else gets a
// 400. A request without a valid token gets a 403, and one whose transaction failed a 503: then
// nothing has changed in that transaction. A transaction that fails is tried again a few times first.
//
// The database is that of package kv. Its tables:
//
//	passwords         NAME     the password of the user NAME
//	tenants           NAME     the tenant that the user NAME belongs to
//	sessions          TOKEN    "ENDS NAME": the time when the session of NAME will be over, in seconds
//	                           since the start of 1970; "" if it has ended
//	amounts/TENANT    KEY      the amount of the order KEY of TENANT
//	states/TENANT     KEY      its state: "placed", "paid" or "declined"
//
// The provider is a server that gets one line on each connection,
//
//	charge TENANT KEY AMOUNT
//
// and answers with the line "paid" or "declined". It must charge the order KEY of TENANT once at most,
// and answer the same whenever it is asked about it again, because the shop asks again after a crash
// or a lost answer. The name of a tenant must have no spaces and no newlines.
package shop

import (
	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/clock"
	"github.com/iasakura/wandler/kv"
	"github.com/iasakura/wandler/kv/retry"
	"github.com/iasakura/wandler/tcp"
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
// health answers GET /healthz. The program calls its Stop before it ends.
func New(provider string, lifetime uint64, newToken func() string, stop func(), health *wandler.Health) *Server {
	m := wandler.NewMux()
	s := &Server{mux: m, provider: provider, lifetime: lifetime, newToken: newToken, stop: stop, health: health}
	m.Handle("POST", "/login/{user}", s.serveLogin)
	m.Handle("POST", "/logout", s.serveLogout)
	m.Handle("PUT", "/orders/{key}", s.serveOrder)
	m.Handle("GET", "/orders/{key}", s.serveRead)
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

// serveOrder places the order, has it charged and settles it, each in a step of its own. The server
// may stop between two steps. Then the order stays placed, and the next PUT goes on from there.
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
	answer, _ := ask(s.provider, "charge "+tenant+" "+key+" "+amount+"\n")
	if answer == "paid\n" {
		s.settle(w, tenant, key, "paid")
		return
	}
	if answer == "declined\n" {
		s.settle(w, tenant, key, "declined")
		return
	}
	w.WriteHeader(202)
	w.Write("pending\n")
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
// many requests may be about the same order. This is also why no key is locked with kv.GetForUpdate. The
// database may refuse a transaction for other reasons.
const tries uint64 = 4

// transact does the transaction f, and says whether it was committed: see retry.Do. If not, nothing was
// written, and what f has found out may be wrong. If the database cannot say, transact does not return.
//
// All tries are for the time that the request has read from the clock, which is the one that the response
// shows. So a session that is over by another clock in the meantime may still be used, as if the first try
// had been slow.
func (s *Server) transact(f func(t uint64) bool) bool {
	outcome := retry.Do(tries, f)
	if outcome == kv.Unknown {
		s.stop()
	}
	return outcome == kv.Committed
}

// A transaction that finds no right to what the request asks is committed too. Then the 403 is true at the moment
// of the commit.

func (s *Server) login(w *wandler.ResponseWriter, user string, password string, now uint64) {
	token := s.newToken()
	isRight := false
	committed := s.transact(func(t uint64) bool {
		expected, isUser := kv.Get(t, "passwords", user)
		isRight = isUser && password == expected
		if !isRight {
			return true
		}
		_, isUsed := kv.Get(t, "sessions", token)
		if isUsed {
			return false
		}
		kv.Put(t, "sessions", token, wandler.FormatUint(now+s.lifetime)+" "+user)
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
			kv.Put(t, "sessions", token, "")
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
	session, _ := kv.Get(t, "sessions", token)
	digits, user, isOpen := wandler.Cut(session, ' ')
	if !isOpen {
		return "", false
	}
	ends, _ := wandler.ParseUint(digits, 1<<64-1)
	if ends <= now {
		kv.Put(t, "sessions", token, "")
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
	writeOutcome(w, state)
	return "", false
}

// settle notes the outcome of the order, unless it has one, in one transaction. It answers with the
// outcome that is then in the database.
func (s *Server) settle(w *wandler.ResponseWriter, tenant string, key string, outcome string) {
	state := ""
	committed := s.transact(func(t uint64) bool {
		state, _ = kv.Get(t, "states/"+tenant, key)
		if state == "placed" {
			kv.Put(t, "states/"+tenant, key, outcome)
			state = outcome
		}
		return true
	})
	if !committed {
		unavailable(w)
		return
	}
	writeOutcome(w, state)
}

// writeOutcome answers with the state of an order that is settled.
func writeOutcome(w *wandler.ResponseWriter, state string) {
	if state == "paid" {
		w.Write("paid\n")
		return
	}
	if state == "declined" {
		w.WriteHeader(402)
		w.Write("declined\n")
		return
	}
	unavailable(w) // no order has another state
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

// ask sends message to the server at address, and returns its answer, a line. It returns false if
// there is none.
func ask(address string, message string) (string, bool) {
	c, ok := tcp.Dial(address)
	if !ok {
		return "", false
	}
	if !tcp.WriteDialed(c, message) {
		tcp.CloseDialed(c)
		return "", false
	}
	answer, ok := readLine(c)
	tcp.CloseDialed(c)
	return answer, ok
}

// readLine receives from c until a newline is the last byte, and returns all that it received. It
// gives up after 100 bytes.
func readLine(c uint64) (string, bool) {
	line := ""
	for uint64(len(line)) < 100 {
		data, ok := tcp.ReadDialed(c, 100)
		if !ok {
			return "", false
		}
		line += data
		if data[uint64(len(data))-1] == '\n' {
			return line, true
		}
	}
	return "", false
}
