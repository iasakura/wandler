// Package relay is an example application that takes items and hands each of them to another server. Requests and
// responses are JSON. It is an example of an application that asks another server and works with no request.
//
//	PUT /items/NAME    takes {"value": TEXT} as the item NAME, and begins to deliver it
//	GET /items/NAME    says how far the item is: {"value": "pending"} or {"value": "delivered"}
//	GET /health        200 if a load balancer should send requests here, and 503 if not
//
// A name is 1 to 64 letters, digits, "-" and "_". A value is any text. To deliver an item is to send the request
// POST /items/NAME with the value as its body to the other server. The item is delivered when that server has
// answered 200. Until then, each server tries again after some time, and so does each PUT with the same value. So
// the other server may get an item more than once. Errors are {"error": MESSAGE}: 400 for a request that is not as
// above, 404 if there is no such item, 409 for a PUT whose name has another value already, and 503 if the database
// has failed.
//
// There are no users: whoever reaches the server may put and get everything.
//
// The database is that of package kv. Its table "items" has the value for each name, its table "delivered" has the
// names of the items that are delivered, and its table "waiting" those of the others. It may be empty at first.
//
// Its handlers and its deliveries are proved to follow the model in Wandler/Examples/Relay.lean.
package relay

import (
	"sync"

	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/clock"
	"github.com/iasakura/wandler/input"
	"github.com/iasakura/wandler/json"
	"github.com/iasakura/wandler/kv"
	"github.com/iasakura/wandler/kv/retry"
)

// A server answers the requests, and delivers. Of the items it keeps nothing in memory.
type server struct {
	stop     func()
	health   *wandler.Health
	target   string
	interval uint64
	atOnce   uint64
	line     *line
}

// New makes the handler of the application, which delivers to the server at the address target.
//
// An item that is not delivered at the first try is tried again after about interval seconds (1 at least), and later
// less often while the other server takes nothing (see redeliver). At most atOnce of these deliveries (1 to 1000) run
// at the same time, and as many others that requests have begun.
//
// stop is called when the database cannot say whether a value was written. It must not return: it should end the
// process. health answers GET /health. After health.Stop no more deliveries are tried again. Package kv/serve has
// both.
func New(target string, interval uint64, atOnce uint64, stop func(), health *wandler.Health) *wandler.Mux {
	s := &server{stop: stop, health: health, target: target, interval: interval, atOnce: atOnce,
		line: &line{free: atOnce}}
	go func() {
		s.redeliver()
	}()
	m := wandler.NewMux()
	m.Handle("PUT", "/items/{name}", s.servePut)
	m.Handle("GET", "/items/{name}", s.serveGet)
	m.Handle("GET", "/health", s.serveHealth)
	return m
}

func (s *server) servePut(w *wandler.ResponseWriter, r *wandler.Request, values []wandler.Param) {
	name, _ := wandler.Lookup(values, "name")
	value, ok := readValue(r)
	if !ok || !input.IsName(name) {
		json.RespondError(w, 400, "the body must be a JSON object with a text as value, and the name letters and digits")
		return
	}
	s.put(w, name, value)
}

func (s *server) serveGet(w *wandler.ResponseWriter, r *wandler.Request, values []wandler.Param) {
	name, _ := wandler.Lookup(values, "name")
	get(w, name)
}

func (s *server) serveHealth(w *wandler.ResponseWriter, r *wandler.Request, values []wandler.Param) {
	json.RespondHealth(w, s.health)
}

// readValue returns the value that the body of r has. Other members of the body are ignored.
func readValue(r *wandler.Request) (string, bool) {
	body, isJSON := json.Body(r)
	if !isJSON {
		return "", false
	}
	return body.Get("value").AsString()
}

func respondValue(w *wandler.ResponseWriter, status uint64, value string) {
	json.Respond(w, status, json.Object([]json.Member{{Name: "value", Value: json.String(value)}}))
}

func unavailable(w *wandler.ResponseWriter) {
	json.RespondError(w, 503, "try again")
}

// tries is how many times a transaction is tried, if it fails because others have changed what it has read.
const tries uint64 = 4

// seconds is how long a delivery waits for the whole response of the other server.
const seconds uint64 = 10

// patience is how many intervals redeliver waits at most, before it tries the next items.
const patience uint64 = 8

// A line knows how many deliveries requests may still begin, and whether the other server takes items.
type line struct {
	mu   sync.Mutex // protects the others
	free uint64     // how many more deliveries requests may begin now
	took bool       // the other server has taken an item since hasTaken was called
}

// begin says whether a request may begin a delivery. If so, end has to be called after it.
func (l *line) begin() bool {
	l.mu.Lock()
	may := l.free > 0
	if may {
		l.free = l.free - 1
	}
	l.mu.Unlock()
	return may
}

// end says that a delivery is over that a request has begun.
func (l *line) end() {
	l.mu.Lock()
	l.free = l.free + 1
	l.mu.Unlock()
}

// taken says that the other server has taken an item.
func (l *line) taken() {
	l.mu.Lock()
	l.took = true
	l.mu.Unlock()
}

// hasTaken says whether the other server has taken an item since the last call of hasTaken.
func (l *line) hasTaken() bool {
	l.mu.Lock()
	took := l.took
	l.took = false
	l.mu.Unlock()
	return took
}

// put takes the value as the item with the name, unless the name has another value, and begins to deliver it. If too
// many deliveries run already, redeliver does it later.
func (s *server) put(w *wandler.ResponseWriter, name string, value string) {
	same := true
	committed := retry.DoOrStop(tries, s.stop, func(t uint64) bool {
		old, found := kv.Get(t, "items", name)
		if found {
			same = old == value
			return true
		}
		same = true
		kv.Put(t, "items", name, value)
		kv.Put(t, "waiting", name, "")
		return true
	})
	if !committed {
		unavailable(w)
		return
	}
	if !same {
		json.RespondError(w, 409, "the name has another value")
		return
	}
	if s.line.begin() {
		go func() {
			s.deliver(name)
			s.line.end()
		}()
	}
	respondValue(w, 202, "accepted")
}

// get answers with how far the item with the name is.
func get(w *wandler.ResponseWriter, name string) {
	v := kv.BeginView()
	_, found := v.Get("items", name)
	_, delivered := v.Get("delivered", name)
	if !v.End() {
		unavailable(w)
		return
	}
	if !found {
		json.RespondError(w, 404, "there is no such item")
		return
	}
	if delivered {
		respondValue(w, 200, "delivered")
		return
	}
	respondValue(w, 200, "pending")
}

// redeliver delivers the items that wait, such as those that the other server did not take at the first try, or whose
// delivery an earlier run of the process did not finish. It goes through the table waiting again and again, with a
// pause of interval seconds after each time, and returns soon after health.Stop.
//
// While the other server takes nothing, it waits after each atOnce items, and each time twice as long as before, up
// to patience times the interval. So a server that has stopped gets few requests, however many items wait. Then it
// goes on with the next items, so that those that the other server never takes do not hold back the others.
func (s *server) redeliver() {
	after := ""
	wait := s.interval
	for s.health.Serving() {
		after = s.deliverNext(after)
		if after == "" {
			clock.Sleep(s.interval)
			continue
		}
		if s.line.hasTaken() {
			wait = s.interval
			continue
		}
		clock.Sleep(wait)
		if wait < patience*s.interval {
			wait = 2 * wait
		}
	}
}

// deliverNext delivers the next items that wait, after the one with the name after, atOnce of them at the same time.
// It returns the last of their names, or "" if there are none.
func (s *server) deliverNext(after string) string {
	// The rows are only hints: deliver reads the item again. So this transaction need not commit. It writes
	// nothing, so that nobody waits for it.
	t := kv.Begin()
	rows := kv.List(t, "waiting", after, s.atOnce)
	kv.Abort(t)
	if len(rows) == 0 {
		return ""
	}
	var deliveries sync.WaitGroup
	for _, row := range rows {
		deliveries.Add(1)
		go func() {
			s.deliver(row.Key)
			deliveries.Done()
		}()
	}
	deliveries.Wait()
	return rows[len(rows)-1].Key
}

// deliver hands the item with the name to the other server, unless it is noted as delivered, and notes that it is
// delivered if that server answers 200. No request waits for it.
func (s *server) deliver(name string) {
	value := ""
	found := retry.DoOrStop(tries, s.stop, func(t uint64) bool {
		stored, ok := kv.Get(t, "items", name)
		if !ok {
			return false
		}
		_, delivered := kv.Get(t, "delivered", name)
		value = stored
		return !delivered
	})
	if !found {
		return
	}
	answer, ok := wandler.Ask(s.target, question(name, value), wandler.AskConfig{Seconds: seconds})
	if !ok {
		return
	}
	if answer.Status != 200 {
		return
	}
	s.line.taken()
	retry.DoOrStop(tries, s.stop, func(t uint64) bool {
		kv.Put(t, "delivered", name, "")
		kv.Delete(t, "waiting", name)
		return true
	})
}

// question is the request that delivers the item.
func question(name string, value string) *wandler.Request {
	return &wandler.Request{Method: "POST", Target: "/items/" + name, Body: value}
}
