package store

import (
	"context"
	"database/sql"
)

// Most of the time for a small statement goes into the round trip, for PostgreSQL as for the program, and a request does
// some Gets one after the other. So a Postgres answers the Gets and the Commits without writes that wait at the same
// time with one statement. A call that need not wait for a connection (turns.go) asks alone, at once. The others wait
// until one is free, and then one of them asks for all.
//
// # Why it is what Store asks for
//
// One statement has one snapshot, and so it reads all its keys at one moment: that at which it takes the snapshot. This
// moment is between the start and the end of the statement. All the calls that it answers have begun before it was sent,
// since answer gets its questions when they have been asked, and none returns before it has ended. So the moment is also
// between the call and the return of each of them. A Get returns what the key had at this moment. A Commit without
// writes returns Committed only if all its keys had the values that the transaction has read, at this moment.
//
// It would be wrong to give an answer to a call that came after its statement was sent: what it reads may have changed
// before the call.
//
// The calls are of different requests. None of them sees more than what it has asked for. If the statement fails, each
// call asks again alone, so that no call fails because of another one.

// maxKeys is how many keys one statement asks for, if more than one call waits.
const maxKeys = 500

// A place is where a value is.
type place struct{ table, key string }

// A content is the value of a key, if it has one.
type content struct {
	value string
	found bool
}

// A question is a call that asks for the contents of some places at one moment.
type question struct {
	places   []place
	contents []content // the answer, as long as places if err is nil
	err      error
	turn     chan bool // gets true when it is to ask for itself and others, and false when it has its answer
}

// contents returns what the places hold at one moment between the call and the return.
func (s *Postgres) contents(places []place) ([]content, error) {
	q := &question{places: places, turn: make(chan bool, 1)}
	questions := s.turns.enter(q, s.limit())
	if questions != nil {
		s.answer(questions)
		s.turns.leave(s.limit(), true)
		for _, other := range questions[1:] {
			other.turn <- false
		}
	}
	if q.err != nil && len(questions) != 1 {
		s.answer([]*question{q})
	}
	return q.contents, q.err
}

// enter returns nil if somebody else has answered q. Otherwise it returns the questions to answer, q first. Then leave
// has to be called, and all but q get their turn.
func (w *turns) enter(q *question, limit int) []*question {
	w.mu.Lock()
	if w.inUse < limit && w.reading < askers {
		w.inUse++
		w.reading++
	} else {
		w.questions = append(w.questions, q)
		w.mu.Unlock()
		if isTurn := <-q.turn; !isTurn {
			return nil
		}
		w.mu.Lock()
	}
	defer w.mu.Unlock()
	questions := []*question{q}
	keys := len(q.places)
	for len(w.questions) > 0 && keys+len(w.questions[0].places) <= maxKeys {
		keys += len(w.questions[0].places)
		questions = append(questions, w.questions[0])
		w.questions = w.questions[1:]
	}
	return questions
}

// answer answers questions with one statement.
func (s *Postgres) answer(questions []*question) {
	var places []place
	for _, q := range questions {
		places = append(places, q.places...)
	}
	contents, err := s.readAll(places)
	for _, q := range questions {
		q.err = err
		if err == nil {
			q.contents, contents = contents[:len(q.places)], contents[len(q.places):]
		}
	}
}

// readAll returns what places hold, in one statement.
func (s *Postgres) readAll(places []place) ([]content, error) {
	if len(places) == 1 {
		value, found, err := s.read(s.DB, places[0].table, places[0].key)
		return []content{{value, found}}, err
	}
	var tables, keys []string
	for _, p := range places {
		tables = append(tables, arrayElement(p.table))
		keys = append(keys, arrayElement(p.key))
	}
	rows, err := s.DB.QueryContext(context.Background(), "SELECT p.number, "+s.valueOf("p.tab", "p.k")+
		" FROM unnest($1::bytea[], $2::bytea[]) WITH ORDINALITY AS p (tab, k, number)", array(tables), array(keys))
	if err != nil {
		return nil, err
	}
	defer rows.Close()
	contents := make([]content, len(places))
	for rows.Next() {
		var number int64 // from 1
		var value sql.Null[[]byte]
		if err := rows.Scan(&number, &value); err != nil {
			return nil, err
		}
		contents[number-1] = content{string(value.V), value.Valid}
	}
	return contents, rows.Err()
}
