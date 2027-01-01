// Package stock is an example application whose requests and responses are JSON: a list of the items that
// a store has.
//
//	POST /items      adds the item in the body, {"name": "milk", "quantity": 2}, and answers with it
//	GET  /items      answers with an array of all items, in the order in which they were added
//
// Its handlers are proved to follow the model in Wandler/Examples/Stock.lean.
package stock

import (
	"sync"

	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/json"
)

// A Store is the application. It is a wandler.Handler.
type Store struct {
	mu    *sync.Mutex  // protects items
	items []json.Value // as they are in responses
}

// New makes a store that has no items.
func New() *Store {
	return &Store{mu: new(sync.Mutex)}
}

// ServeHTTP answers r.
func (s *Store) ServeHTTP(w *wandler.ResponseWriter, r *wandler.Request) {
	afterAdd, isAdd := r.Match("POST", "/items")
	if isAdd && afterAdd == "" {
		s.add(w, r)
		return
	}
	afterList, isList := r.Match("GET", "/items")
	if isList && afterList == "" {
		s.list(w)
		return
	}
	respondError(w, 404, "not found")
}

func (s *Store) add(w *wandler.ResponseWriter, r *wandler.Request) {
	item, ok := readItem(r)
	if !ok {
		respondError(w, 400, "the body must be a JSON object with a name and a quantity")
		return
	}
	s.mu.Lock()
	s.items = append(s.items, item)
	s.mu.Unlock()
	json.Respond(w, 201, item)
}

// readItem returns the item that the body of r describes: an object with a string as name and an integer
// that is not negative as quantity. Other members are left out.
func readItem(r *wandler.Request) (json.Value, bool) {
	body, isJSON := json.Body(r)
	if !isJSON {
		return json.Null(), false
	}
	name, hasName := body.Get("name").AsString()
	quantity, hasQuantity := body.Get("quantity").AsInt()
	if !hasName || !hasQuantity || quantity < 0 {
		return json.Null(), false
	}
	return json.Object([]json.Member{
		{Name: "name", Value: json.String(name)},
		{Name: "quantity", Value: json.Int(quantity)},
	}), true
}

func (s *Store) list(w *wandler.ResponseWriter) {
	s.mu.Lock()
	items := append([]json.Value{}, s.items...)
	s.mu.Unlock()
	json.Respond(w, 200, json.Array(items))
}

// respondError answers with the status and {"error": message}.
func respondError(w *wandler.ResponseWriter, status uint64, message string) {
	json.Respond(w, status, json.Object([]json.Member{{Name: "error", Value: json.String(message)}}))
}
