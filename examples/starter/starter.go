// Package starter is an example application with all its data in a database: it keeps a value for each name. Requests
// and responses are JSON.
//
// It is the smallest such application, and scripts/new-app.sh copies it to begin a new one.
//
//	PUT /items/NAME    keeps {"value": "red"} for NAME, in place of what was there
//	GET /items/NAME    answers with what was put last: {"value": "red"}
//	GET /health        200 if a load balancer should send requests here, and 503 if not
//
// A name is 1 to 64 letters, digits, "-" and "_". A value is any text. Errors are {"error": MESSAGE}: 400 for a
// request that is not as above, 404 if there is no value, and 503 if the database has failed. A PUT can be sent again
// whenever it got no answer or a 503.
//
// There are no users: whoever reaches the server may put and get everything.
//
// The database is that of package kv, and its table "items" has the value for each name. It may be empty at first.
//
// Its handlers are proved to follow the model in Wandler/Examples/Starter.lean.
package starter

import (
	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/input"
	"github.com/iasakura/wandler/json"
	"github.com/iasakura/wandler/kv"
	"github.com/iasakura/wandler/kv/retry"
)

// A server answers the requests. It keeps nothing in memory.
type server struct {
	stop   func()
	health *wandler.Health
}

// New makes the handler of the application.
//
// stop is called when the database cannot say whether a value was written. It must not return: it should end the
// process. health answers GET /health. Package kv/serve has both.
func New(stop func(), health *wandler.Health) *wandler.Mux {
	s := &server{stop: stop, health: health}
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

func respondValue(w *wandler.ResponseWriter, value string) {
	json.Respond(w, 200, json.Object([]json.Member{{Name: "value", Value: json.String(value)}}))
}

func unavailable(w *wandler.ResponseWriter) {
	json.RespondError(w, 503, "try again")
}

// tries is how many times a transaction is tried, if it fails because others have changed what it has read.
const tries uint64 = 4

// put keeps the value for the name.
func (s *server) put(w *wandler.ResponseWriter, name string, value string) {
	committed := retry.DoOrStop(tries, s.stop, func(t uint64) bool {
		kv.Put(t, "items", name, value)
		return true
	})
	if !committed {
		unavailable(w)
		return
	}
	respondValue(w, value)
}

// get answers with the value for the name.
func get(w *wandler.ResponseWriter, name string) {
	v := kv.BeginView()
	value, found := v.Get("items", name)
	if !v.End() {
		unavailable(w)
		return
	}
	if !found {
		json.RespondError(w, 404, "there is no such item")
		return
	}
	respondValue(w, value)
}
