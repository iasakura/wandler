// Package relay is an example application that takes items and hands each of them to another server. Requests and
// responses are JSON. It is an example of an application that asks another server and works with no request.
//
//	PUT /items/NAME    takes {"value": TEXT} as the item NAME, and begins to deliver it
//	GET /items/NAME    says how far the item is: {"value": "pending"} or {"value": "delivered"}
//	GET /health        200 if a load balancer should send requests here, and 503 if not
//
// A name is 1 to 64 letters, digits, "-" and "_". A value is any text. To deliver an item is to send the request
// POST /items/NAME with the value as its body to the other server. The item is delivered when that server has
// answered 200. Until then, each PUT with the same value begins another delivery, and so does each start of a
// server, for all items that are not delivered. So the other server may get an item more than once. Errors are {"error": MESSAGE}: 400 for a request that is not as above, 404 if there is no
// such item, 409 for a PUT whose name has another value already, and 503 if the database has failed.
//
// There are no users: whoever reaches the server may put and get everything.
//
// The database is that of package kv. Its table "items" has the value for each name, and its table "delivered" has
// the names of the items that are delivered. It may be empty at first.
//
// Its handlers and its deliveries are proved to follow the model in Wandler/Examples/Relay.lean.
package relay

import (
	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/input"
	"github.com/iasakura/wandler/json"
	"github.com/iasakura/wandler/kv"
	"github.com/iasakura/wandler/kv/retry"
)

// A server answers the requests, and delivers. It keeps nothing in memory.
type server struct {
	stop   func()
	health *wandler.Health
	target string
}

// New makes the handler of the application, which delivers to the server at the address target.
//
// stop is called when the database cannot say whether a value was written. It must not return: it should end the
// process. health answers GET /health. Package kv/serve has both.
func New(target string, stop func(), health *wandler.Health) *wandler.Mux {
	s := &server{stop: stop, health: health, target: target}
	go func() {
		s.resume()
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

// atOnce is how many items resume reads at a time.
const atOnce uint64 = 1000

// put takes the value as the item with the name, unless the name has another value, and begins to deliver it.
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
	go func() {
		s.deliver(name)
	}()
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

// resume delivers the items that are there and are not noted as delivered, such as those whose delivery an earlier
// run of the process did not finish. It returns when it has been through all of them, or soon after health.Stop.
func (s *server) resume() {
	after := ""
	for s.health.Serving() {
		// The rows are only hints: deliver reads the item again. So this transaction need not commit. It writes
		// nothing, so that nobody waits for it.
		t := kv.Begin()
		rows := kv.List(t, "items", after, atOnce)
		kv.Abort(t)
		if len(rows) == 0 {
			return
		}
		for _, row := range rows {
			s.deliver(row.Key)
		}
		after = rows[len(rows)-1].Key
	}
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
	retry.DoOrStop(tries, s.stop, func(t uint64) bool {
		kv.Put(t, "delivered", name, "")
		return true
	})
}

// question is the request that delivers the item.
func question(name string, value string) *wandler.Request {
	return &wandler.Request{Method: "POST", Target: "/items/" + name, Body: value}
}
