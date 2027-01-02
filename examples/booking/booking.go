// Package booking is an example application with all its data in a database: bookings of rooms, of which no two
// in one room overlap. Requests and responses are JSON.
//
//	PUT /rooms/ROOM/bookings/ID      books: {"start": 900, "end": 1000, "name": "Anna", "secret": "…"}
//	DELETE /rooms/ROOM/bookings/ID   cancels the booking: {"secret": "…"}
//	GET /rooms/ROOM/bookings         the bookings of the room that are not cancelled, a page at a time
//	GET /health                      200 if a load balancer should send requests here, and 503 if not
//
// start and end are integers, 0 <= start < end <= 1e16, such as seconds since 1970. The booking is for the times from
// start on and before end, so one may begin at the end of another.
//
// The client chooses the ID of a booking, and a secret: a text of at least 16 bytes that it makes at random and keeps.
// Who sends it again may cancel the booking. The database has only its SHA-256 (package secret), from which a random text
// cannot be found. The client can send a PUT or a DELETE again whenever it got no answer or a 503. The answers to
// PUT:
//
//	200   the booking is made, now or before, and not cancelled: {"id": ID, "start": …, "end": …, "name": …}
//	400   ROOM or ID is not as below, or the body is not as above
//	409   the room is taken at a time of the booking, or a booking with this ID and another start, end, name or secret
//	      was made in the room
//	410   the booking was made and cancelled. Its ID cannot be used again
//	503   the database has failed, or others have changed the bookings again and again
//
// The answers to DELETE:
//
//	200   the booking is cancelled, now or before: {"cancelled": true}
//	400   the body is not as above
//	403   the booking was made with another secret
//	404   no booking with this ID was made in the room
//	503   as for PUT
//
// GET /rooms/ROOM/bookings?after=N&limit=M answers with the first M bookings that end after the time N, in the order of
// their times:
//
//	{"bookings": [{"id": …, "start": …, "end": …, "name": …}]}
//
// To read all, begin with after=0 and go on with the end of the last booking, until a page has fewer than M
// bookings. To read what is now and later, begin with the time that it is. M is a number from 1 to 1000, and 100 if the
// query has no "limit". N is 0 if the query has no "after".
//
// IDs and names of rooms are 1 to 64 letters, digits, "-" and "_". Every such name is a room. name is any text, and
// whoever reads the list sees it. Errors are {"error": MESSAGE}. There are no users: whoever reaches the server may book.
//
// The database is that of package kv. Its tables, where a BOOKING is "ID START END NAME":
//
//	bookings/ROOM    ID     the BOOKING with this ID, also if it is cancelled. It never changes
//	digests/ROOM     ID     the digest of its secret. It never changes
//	cancelled/ROOM   ID     there, and empty, if the booking is cancelled
//	calendar/ROOM    END    the BOOKING that ends at this time and is not cancelled. END is firstKey more, so that
//	                        all have 17 digits and are in the order of the times
//	rooms            ROOM   nothing: a transaction that changes a room locks this key
//
// The bookings of a calendar do not overlap, so the order of their ends is the order of their starts. And only one of
// them can be in the way of a new one: the first that ends after the new one starts.
//
// The database may be empty when the first server starts.
//
// Its handlers are proved to follow the model in Wandler/Examples/Booking.lean.
package booking

import (
	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/input"
	"github.com/iasakura/wandler/json"
	"github.com/iasakura/wandler/kv"
	"github.com/iasakura/wandler/kv/retry"
	"github.com/iasakura/wandler/secret"
)

// A server answers the requests. It keeps nothing in memory.
type server struct {
	stop   func()
	health *wandler.Health
}

// New makes the handler of the application.
//
// stop is called when the database cannot say whether a booking was made or cancelled. Then the server does not know
// what to answer, so stop must not return: it should end the process.
//
// health answers GET /health. The program calls its Stop before it ends.
func New(stop func(), health *wandler.Health) *wandler.Mux {
	s := &server{stop: stop, health: health}
	m := wandler.NewMux()
	m.Handle("PUT", "/rooms/{room}/bookings/{id}", s.serveBook)
	m.Handle("DELETE", "/rooms/{room}/bookings/{id}", s.serveCancel)
	m.Handle("GET", "/rooms/{room}/bookings", s.serveList)
	m.Handle("GET", "/health", s.serveHealth)
	return m
}

func (s *server) serveBook(w *wandler.ResponseWriter, r *wandler.Request, values []wandler.Param) {
	room, _ := wandler.Lookup(values, "room")
	id, _ := wandler.Lookup(values, "id")
	b, code, ok := readBooking(room, id, r)
	if !ok {
		json.RespondError(w, 400, "the body must be a JSON object with start, end, name and secret")
		return
	}
	s.book(w, room, b, secret.Digest(code))
}

func (s *server) serveCancel(w *wandler.ResponseWriter, r *wandler.Request, values []wandler.Param) {
	room, _ := wandler.Lookup(values, "room")
	id, _ := wandler.Lookup(values, "id")
	code, ok := readSecret(r)
	if !ok {
		json.RespondError(w, 400, "the body must be a JSON object with secret")
		return
	}
	s.cancel(w, room, id, secret.Digest(code))
}

func (s *server) serveList(w *wandler.ResponseWriter, r *wandler.Request, values []wandler.Param) {
	room, _ := wandler.Lookup(values, "room")
	after, limit, ok := input.Page(r, maxTime)
	if !ok {
		json.RespondError(w, 400, "after and limit must be numbers, and limit from 1 to 1000")
		return
	}
	list(w, room, after, limit)
}

func (s *server) serveHealth(w *wandler.ResponseWriter, r *wandler.Request, values []wandler.Param) {
	if !s.health.Serving() {
		unavailable(w)
		return
	}
	json.Respond(w, 200, json.Object([]json.Member{{Name: "healthy", Value: json.Bool(true)}}))
}

func unavailable(w *wandler.ResponseWriter) {
	json.RespondError(w, 503, "try again")
}

// A booking is for the times from start on and before stop. start is less than stop, and stop at most maxTime.
type booking struct {
	id    string
	start uint64
	stop  uint64
	name  string
}

// maxTime is the last time at which a booking may end.
const maxTime uint64 = 10000000000000000

// readBooking returns the booking that the body of r describes, and its secret. Other members of the body are ignored.
func readBooking(room string, id string, r *wandler.Request) (booking, string, bool) {
	body, isJSON := json.Body(r)
	if !isJSON {
		return booking{}, "", false
	}
	start, hasStart := body.Get("start").AsInt()
	stop, hasStop := body.Get("end").AsInt()
	name, hasName := body.Get("name").AsString()
	code, hasSecret := body.Get("secret").AsString()
	if !hasStart || !hasStop || !hasName || !hasSecret {
		return booking{}, "", false
	}
	if !input.IsName(room) || !input.IsName(id) || start < 0 || stop <= start || stop > int64(maxTime) || len(code) < 16 {
		return booking{}, "", false
	}
	return booking{id: id, start: uint64(start), stop: uint64(stop), name: name}, code, true
}

// readSecret returns the secret in the body of r.
func readSecret(r *wandler.Request) (string, bool) {
	body, isJSON := json.Body(r)
	if !isJSON {
		return "", false
	}
	return body.Get("secret").AsString()
}

// row is the booking as it is in the database. The name is last, as it may have spaces.
func (b booking) row() string {
	return b.id + " " + wandler.FormatUint(b.start) + " " + wandler.FormatUint(b.stop) + " " + b.name
}

// bookingIn reads a row that row has written.
func bookingIn(row string) booking {
	id, afterID, _ := wandler.Cut(row, ' ')
	first, afterStart, _ := wandler.Cut(afterID, ' ')
	second, name, _ := wandler.Cut(afterStart, ' ')
	start, _ := wandler.ParseUint(first, 1<<64-1)
	stop, _ := wandler.ParseUint(second, 1<<64-1)
	return booking{id: id, start: start, stop: stop, name: name}
}

// value is the booking as it is in responses.
func (b booking) value() json.Value {
	return json.Object([]json.Member{
		{Name: "id", Value: json.String(b.id)},
		{Name: "start", Value: json.Int(int64(b.start))},
		{Name: "end", Value: json.Int(int64(b.stop))},
		{Name: "name", Value: json.String(b.name)},
	})
}

// firstKey makes the keys of a calendar equally long: see timeKey.
const firstKey uint64 = 10000000000000000

// timeKey is the key of a booking that ends at time. All keys have 17 digits, so the order of their bytes is that of the
// times.
func timeKey(time uint64) string {
	return wandler.FormatUint(firstKey + time)
}

// What enter and remove return: what has become of a request.
const (
	resultBooked    uint64 = 1
	resultUsed      uint64 = 2
	resultGone      uint64 = 3
	resultTaken     uint64 = 4
	resultCancelled uint64 = 5
	resultMissing   uint64 = 6
	resultRefused   uint64 = 7
)

// tries is how many times a change is tried, if it fails because others have changed the room. It locks the room, so
// with store.Postgres that is rare.
const tries uint64 = 4

// book makes the booking b unless it is made, in one transaction. digest is that of its secret.
func (s *server) book(w *wandler.ResponseWriter, room string, b booking, digest string) {
	result := uint64(0)
	outcome := retry.Do(tries, func(t uint64) bool {
		result = enter(t, room, b, digest)
		return true
	})
	if outcome == kv.Unknown {
		s.stop()
	}
	if outcome != kv.Committed {
		unavailable(w)
		return
	}
	if result == resultBooked {
		json.Respond(w, 200, b.value())
		return
	}
	if result == resultUsed {
		json.RespondError(w, 409, "another booking has this ID")
		return
	}
	if result == resultGone {
		json.RespondError(w, 410, "this booking was cancelled")
		return
	}
	json.RespondError(w, 409, "the room is taken at this time")
}

// enter makes the booking b in the transaction t. What it returns is so if t commits.
func enter(t uint64, room string, b booking, digest string) uint64 {
	kv.GetForUpdate(t, "rooms", room)
	row, isUsed := kv.Get(t, "bookings/"+room, b.id)
	if isUsed {
		old, _ := kv.Get(t, "digests/"+room, b.id)
		_, isCancelled := kv.Get(t, "cancelled/"+room, b.id)
		if row != b.row() || old != digest {
			return resultUsed
		}
		if isCancelled {
			return resultGone
		}
		return resultBooked
	}
	if !isFree(kv.List(t, "calendar/"+room, timeKey(b.start), 1), b.stop) {
		return resultTaken
	}
	kv.Put(t, "bookings/"+room, b.id, b.row())
	kv.Put(t, "digests/"+room, b.id, digest)
	kv.Put(t, "calendar/"+room, timeKey(b.stop), b.row())
	return resultBooked
}

// isFree says whether a booking that ends at stop overlaps no other. next is the first row of the calendar that ends
// after the booking starts, if there is one: all after it start later than it does, and all before it have ended.
func isFree(next []kv.Row, stop uint64) bool {
	if uint64(len(next)) == 0 {
		return true
	}
	return stop <= bookingIn(next[0].Value).start
}

// cancel cancels the booking id if digest is that of its secret, in one transaction.
func (s *server) cancel(w *wandler.ResponseWriter, room string, id string, digest string) {
	result := uint64(0)
	outcome := retry.Do(tries, func(t uint64) bool {
		result = remove(t, room, id, digest)
		return true
	})
	if outcome == kv.Unknown {
		s.stop()
	}
	if outcome != kv.Committed {
		unavailable(w)
		return
	}
	if result == resultCancelled {
		json.Respond(w, 200, json.Object([]json.Member{{Name: "cancelled", Value: json.Bool(true)}}))
		return
	}
	if result == resultMissing {
		json.RespondError(w, 404, "there is no such booking")
		return
	}
	json.RespondError(w, 403, "the booking has another secret")
}

// remove cancels the booking id in the transaction t. What it returns is so if t commits.
func remove(t uint64, room string, id string, digest string) uint64 {
	kv.GetForUpdate(t, "rooms", room)
	row, found := kv.Get(t, "bookings/"+room, id)
	if !found {
		return resultMissing
	}
	old, _ := kv.Get(t, "digests/"+room, id)
	if old != digest {
		return resultRefused
	}
	_, isCancelled := kv.Get(t, "cancelled/"+room, id)
	if isCancelled {
		return resultCancelled
	}
	kv.Put(t, "cancelled/"+room, id, "")
	kv.Delete(t, "calendar/"+room, timeKey(bookingIn(row).stop))
	return resultCancelled
}

// list answers with the first limit bookings of the room that end after the time after, as they are at one moment.
func list(w *wandler.ResponseWriter, room string, after uint64, limit uint64) {
	v := kv.BeginView()
	rows := v.List("calendar/"+room, timeKey(after), limit)
	if !v.End() {
		unavailable(w)
		return
	}
	json.Respond(w, 200, json.Object([]json.Member{
		{Name: "bookings", Value: json.ArrayOf(uint64(len(rows)), func(i uint64) json.Value {
			return bookingIn(rows[i].Value).value()
		})},
	}))
}
