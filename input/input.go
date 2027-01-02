// Package input reads what clients write into the paths, the bodies and the queries of their requests: names,
// numbers, and which page of a list they ask for.
//
//	func serveBookings(w *wandler.ResponseWriter, r *wandler.Request, values []wandler.Param) {
//		after, limit, ok := input.Page(r, maxTime)
//		if !ok {
//			…	// answer 400
//		}
//		…	// answer with the first limit items whose numbers are more than after
//	}
//
// What each function accepts is defined in Wandler/Http/Input.lean, and they are proved to follow it
// (Wandler/Proof/Input.lean).
package input

import "github.com/iasakura/wandler"

// IsName says whether name has 1 to 64 letters, digits, "-" and "_". So it has no "/" and no space: it can be a
// segment of a path, and a program can put it between spaces or slashes and find it there again.
func IsName(name string) bool {
	for i := uint64(0); i < uint64(len(name)); i++ {
		if !isNameByte(name[i]) {
			return false
		}
	}
	return name != "" && uint64(len(name)) <= 64
}

func isNameByte(b byte) bool {
	return 'A' <= b && b <= 'Z' || 'a' <= b && b <= 'z' || '0' <= b && b <= '9' || b == '-' || b == '_'
}

// Text returns the value of the parameter name, or otherwise if the client has not sent it. It returns false if the
// parameter was sent twice.
func Text(params []wandler.Param, name string, otherwise string) (string, bool) {
	value, times := wandler.Lookup(params, name)
	if times == 0 {
		return otherwise, true
	}
	return value, times == 1
}

// Number returns the value of the parameter name, or otherwise if the client has not sent it. It returns false if
// the value is not a number, if it is more than most, or if the parameter was sent twice.
func Number(params []wandler.Param, name string, otherwise uint64, most uint64) (uint64, bool) {
	digits, times := wandler.Lookup(params, name)
	if times == 0 {
		return otherwise, true
	}
	if times > 1 {
		return 0, false
	}
	return wandler.ParseUint(digits, most)
}

// The query of a request for a page may have a "limit" from 1 to mostItems. Without it the limit is someItems.
const (
	someItems uint64 = 100
	mostItems uint64 = 1000
)

// Page returns what the query of r asks for, of a list whose items have numbers up to most: after=N&limit=M asks for
// the first M items whose numbers are more than N. M is from 1 to 1000, and 100 if the query has no "limit". N is 0
// if the query has no "after".
//
// It returns false if one of the two is not such a number, if it was sent twice, or if the query cannot be decoded.
// Other names are ignored.
func Page(r *wandler.Request, most uint64) (uint64, uint64, bool) {
	params, isQuery := r.Query()
	if !isQuery {
		return 0, 0, false
	}
	after, hasAfter := Number(params, "after", 0, most)
	limit, hasLimit := Number(params, "limit", someItems, mostItems)
	return after, limit, hasAfter && hasLimit && limit != 0
}

// TextPage is Page for a list whose items have texts in the order of their bytes, such as the keys of a table of
// package kv: after=KEY&limit=M asks for the first M items after KEY. Without "after" the page begins with the first
// item.
func TextPage(r *wandler.Request) (string, uint64, bool) {
	params, isQuery := r.Query()
	if !isQuery {
		return "", 0, false
	}
	after, hasAfter := Text(params, "after", "")
	limit, hasLimit := Number(params, "limit", someItems, mostItems)
	return after, limit, hasAfter && hasLimit && limit != 0
}
