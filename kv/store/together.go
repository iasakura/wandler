package store

import (
	"context"
	"database/sql"
	"maps"
	"slices"
	"strconv"
	"strings"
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
// Keys of tables that are declared are in other SQL tables (columns.go). Then the statement has a SELECT for each of
// these tables, and all of them use its one snapshot. The text is the same for the same tables.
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
	for _, p := range places {
		// Before it waits for its turn: to get the tables of a declaration ready takes a connection too.
		if _, err := s.locate(p.table); err != nil {
			return nil, err
		}
	}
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
	positions := map[*relation][]int{} // in places, of those that a relation has
	locations := make([]location, len(places))
	for i, p := range places {
		in, err := s.locate(p.table)
		if err != nil {
			return nil, err
		}
		if in.canHave(p.key) { // otherwise it has no value
			locations[i] = in
			positions[in.relation] = append(positions[in.relation], i)
		}
	}
	// In the order of the names, so that the same relations always make the same text.
	relations := slices.SortedFunc(maps.Keys(positions), func(a, b *relation) int {
		return strings.Compare(a.name, b.name)
	})
	var selects []string
	var arguments []any
	var order []int // what positions has, one relation after the other
	for _, r := range relations {
		elements := make([][]string, len(r.id))
		for _, i := range positions[r] {
			for j, value := range locations[i].at(places[i].key) {
				elements[j] = append(elements[j], arrayElement(value))
			}
		}
		selects = append(selects, r.selectAll(len(arguments)))
		for _, column := range elements {
			arguments = append(arguments, array(column))
		}
		if len(order) > 0 {
			arguments = append(arguments, int64(len(order)))
		}
		order = append(order, positions[r]...)
	}
	contents := make([]content, len(places))
	if len(selects) == 0 {
		return contents, nil
	}
	rows, err := s.DB.QueryContext(context.Background(), strings.Join(selects, "\nUNION ALL "), arguments...)
	if err != nil {
		return nil, err
	}
	defer rows.Close()
	for rows.Next() {
		var number int64 // from 1
		var value sql.Null[[]byte]
		if err := rows.Scan(&number, &value); err != nil {
			return nil, err
		}
		contents[order[number-1]] = content{string(value.V), value.Valid}
	}
	return contents, rows.Err()
}

// selectAll returns a query for the values of some keys, with their numbers, from 1. The keys are in an array for each
// column of the id. These are parameters, and before says how many others come before them. If there are others, one
// more parameter comes after the arrays: what to add to the numbers.
func (r *relation) selectAll(before int) string {
	columns := []string{"tab", "k"}[2-len(r.id):]
	var arrays, at []string
	for i, name := range columns {
		arrays = append(arrays, "$"+strconv.Itoa(before+i+1)+"::bytea[]")
		at = append(at, "p."+name)
	}
	number := "p.number"
	if before > 0 {
		number += " + $" + strconv.Itoa(before+len(columns)+1) + "::bigint"
	}
	return "SELECT " + number + ", " + r.valueOf(at) + " FROM unnest(" + strings.Join(arrays, ", ") +
		") WITH ORDINALITY AS p (" + strings.Join(columns, ", ") + ", number)"
}
