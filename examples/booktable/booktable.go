// Package booktable is the example application of examples/booking again, with its data in tables with columns
// (package kv/rows): bookings of rooms, of which no two in one room overlap. Requests and responses are JSON.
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
// IDs and names of rooms are 1 to 64 letters, digits, "-" and "_". Every such name is a room. name is any text without a
// zero byte, and whoever reads the list sees it. Errors are {"error": MESSAGE}. There are no users: whoever reaches the
// server may book.
//
// The database has two tables of package kv/rows, and one of package kv:
//
//	bookings   key "ROOM/ID" | room | id | start | stop | name | digest | cancelled
//	           every booking that was made, with the digest of its secret, and whether it is cancelled. Only cancelled
//	           ever changes
//	calendar   key "ROOM/END" | room | id | start | stop | name
//	           the bookings that are not cancelled. END is firstKey more, so that all have 17 digits. It has an index
//	           of room: the rows of one room, which are in the order of their ends
//	rooms      ROOM   nothing: a transaction that changes a room locks this key
//
// The bookings of a room in the calendar do not overlap, so the order of their ends is the order of their starts. And
// only one of them can be in the way of a new one: the first that ends after the new one starts.
//
// With store.Postgres the two tables are SQL tables with these columns, which other programs can read. Such a column
// cannot have a zero byte, and a transaction that puts one never commits. So readBooking refuses a name with one. All
// other texts that JSON has are UTF-8, which such a column takes.
//
// The database may be empty when the first server starts.
//
// Its handlers are proved to follow the model in Wandler/Examples/Booking.lean, which is that of examples/booking.
package booktable

import (
	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/input"
	"github.com/iasakura/wandler/json"
	"github.com/iasakura/wandler/kv"
	"github.com/iasakura/wandler/kv/retry"
	"github.com/iasakura/wandler/kv/rows"
	"github.com/iasakura/wandler/secret"
)

// A server answers the requests. It keeps nothing in memory but what its tables are.
type server struct {
	stop     func()
	health   *wandler.Health
	bookings *rows.Table
	calendar *rows.Table
}

// New makes the handler of the application. Call it once.
//
// stop is called when the database cannot say whether a booking was made or cancelled. Then the server does not know
// what to answer, so stop must not return: it should end the process.
//
// health answers GET /health. The program calls its Stop before it ends.
func New(stop func(), health *wandler.Health) *wandler.Mux {
	s := &server{stop: stop, health: health, bookings: newBookings(), calendar: newCalendar()}
	m := wandler.NewMux()
	m.Handle("PUT", "/rooms/{room}/bookings/{id}", s.serveBook)
	m.Handle("DELETE", "/rooms/{room}/bookings/{id}", s.serveCancel)
	m.Handle("GET", "/rooms/{room}/bookings", s.serveList)
	m.Handle("GET", "/health", s.serveHealth)
	return m
}

// The columns of the two tables. Both have the booking in the same columns.
const (
	columnRoom      uint64 = 1
	columnID        uint64 = 2
	columnStart     uint64 = 3
	columnStop      uint64 = 4
	columnName      uint64 = 5
	columnDigest    uint64 = 6
	columnCancelled uint64 = 7
)

// newBookings makes the table of all bookings that were made.
func newBookings() *rows.Table {
	return rows.NewTable("bookings", []rows.Column{
		{Name: "key", Kind: rows.KindText},
		{Name: "room", Kind: rows.KindText},
		{Name: "id", Kind: rows.KindText},
		{Name: "start", Kind: rows.KindInt},
		{Name: "stop", Kind: rows.KindInt},
		{Name: "name", Kind: rows.KindText},
		{Name: "digest", Kind: rows.KindText},
		{Name: "cancelled", Kind: rows.KindBool},
	}, []uint64{})
}

// newCalendar makes the table of the bookings that are not cancelled, with an index of the room.
func newCalendar() *rows.Table {
	return rows.NewTable("calendar", []rows.Column{
		{Name: "key", Kind: rows.KindText},
		{Name: "room", Kind: rows.KindText},
		{Name: "id", Kind: rows.KindText},
		{Name: "start", Kind: rows.KindInt},
		{Name: "stop", Kind: rows.KindInt},
		{Name: "name", Kind: rows.KindText},
	}, []uint64{columnRoom})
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
	s.list(w, room, after, limit)
}

func (s *server) serveHealth(w *wandler.ResponseWriter, r *wandler.Request, values []wandler.Param) {
	json.RespondHealth(w, s.health)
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
	_, _, hasZero := wandler.Cut(name, 0)
	if hasZero {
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

// value is the booking as it is in responses.
func (b booking) value() json.Value {
	return json.Object([]json.Member{
		{Name: "id", Value: json.String(b.id)},
		{Name: "start", Value: json.Int(int64(b.start))},
		{Name: "end", Value: json.Int(int64(b.stop))},
		{Name: "name", Value: json.String(b.name)},
	})
}

// firstKey makes the ends in the keys of the calendar equally long: see timeKey.
const firstKey uint64 = 10000000000000000

// timeKey is a time as it is in a key. All have 17 digits, so the order of their bytes is that of the times.
func timeKey(time uint64) string {
	return wandler.FormatUint(firstKey + time)
}

// bookingKey is the key of the booking id of the room in the table bookings. Names have no "/", so two bookings have
// two keys.
func bookingKey(room string, id string) string {
	return room + "/" + id
}

// calendarKey is the key of a booking of the room that ends at time in the table calendar. The keys of one room are in
// the order of the times.
func calendarKey(room string, time uint64) string {
	return room + "/" + timeKey(time)
}

// bookingRow is the row of the table bookings for the booking b of the room, which is not cancelled. digest is that
// of its secret.
func bookingRow(room string, b booking, digest string) []rows.Value {
	return []rows.Value{rows.Text(bookingKey(room, b.id)), rows.Text(room), rows.Text(b.id), rows.Number(b.start),
		rows.Number(b.stop), rows.Text(b.name), rows.Text(digest), rows.Bool(false)}
}

// calendarRow is the row of the table calendar for the booking b of the room.
func calendarRow(room string, b booking) []rows.Value {
	return []rows.Value{rows.Text(calendarKey(room, b.stop)), rows.Text(room), rows.Text(b.id), rows.Number(b.start),
		rows.Number(b.stop), rows.Text(b.name)}
}

// bookingIn is the booking of a row of the table bookings or of the table calendar.
func bookingIn(row []rows.Value) booking {
	return booking{id: row[columnID].Text, start: row[columnStart].Number, stop: row[columnStop].Number,
		name: row[columnName].Text}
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
	committed := retry.DoOrStop(tries, s.stop, func(t uint64) bool {
		result = s.enter(t, room, b, digest)
		return true
	})
	if !committed {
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
//
// It has read that no booking has the ID, and that none of the room ends when b ends, as that one would overlap b. So
// the two keys have no rows, and it can Insert, which does not read.
func (s *server) enter(t uint64, room string, b booking, digest string) uint64 {
	kv.GetForUpdate(t, "rooms", room)
	old, isUsed := rows.Get(t, s.bookings, bookingKey(room, b.id))
	if isUsed {
		if !isSame(old, b, digest) {
			return resultUsed
		}
		if old[columnCancelled].Number != 0 {
			return resultGone
		}
		return resultBooked
	}
	next := rows.ListBy(t, s.calendar, columnRoom, rows.Text(room), calendarKey(room, b.start), 1)
	if !isFree(s.calendar, next, b.stop) {
		return resultTaken
	}
	rows.Insert(t, s.bookings, bookingRow(room, b, digest))
	rows.Insert(t, s.calendar, calendarRow(room, b))
	return resultBooked
}

// isSame says whether row, a row of the table bookings with the ID of b, has the times and the name of b, and digest.
func isSame(row []rows.Value, b booking, digest string) bool {
	was := bookingIn(row)
	return was.start == b.start && was.stop == b.stop && was.name == b.name && row[columnDigest].Text == digest
}

// isFree says whether a booking that ends at stop overlaps no other. next is the first row of the room in the calendar
// that ends after the booking starts, if there is one: all after it start later than it does, and all before it have
// ended.
func isFree(calendar *rows.Table, next []kv.Row, stop uint64) bool {
	if uint64(len(next)) == 0 {
		return true
	}
	return stop <= bookingIn(rows.Read(calendar, next[0])).start
}

// cancel cancels the booking id if digest is that of its secret, in one transaction.
func (s *server) cancel(w *wandler.ResponseWriter, room string, id string, digest string) {
	result := uint64(0)
	committed := retry.DoOrStop(tries, s.stop, func(t uint64) bool {
		result = s.remove(t, room, id, digest)
		return true
	})
	if !committed {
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
//
// The row of a booking that is not cancelled says which row the calendar has for it, so it can Remove that row, which
// does not read.
func (s *server) remove(t uint64, room string, id string, digest string) uint64 {
	kv.GetForUpdate(t, "rooms", room)
	old, found := rows.Get(t, s.bookings, bookingKey(room, id))
	if !found {
		return resultMissing
	}
	if old[columnDigest].Text != digest {
		return resultRefused
	}
	if old[columnCancelled].Number != 0 {
		return resultCancelled
	}
	b := bookingIn(old)
	old[columnCancelled] = rows.Bool(true)
	rows.Put(t, s.bookings, old)
	rows.Remove(t, s.calendar, calendarRow(room, b))
	return resultCancelled
}

// list answers with the first limit bookings of the room that end after the time after, as they are at one moment.
func (s *server) list(w *wandler.ResponseWriter, room string, after uint64, limit uint64) {
	calendar := s.calendar
	v := kv.BeginView()
	page := rows.ListByIn(v, calendar, columnRoom, rows.Text(room), calendarKey(room, after), limit)
	if !v.End() {
		unavailable(w)
		return
	}
	json.Respond(w, 200, json.Object([]json.Member{
		{Name: "bookings", Value: json.ArrayOf(uint64(len(page)), func(i uint64) json.Value {
			return bookingIn(rows.Read(calendar, page[i])).value()
		})},
	}))
}
