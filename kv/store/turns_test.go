package store

import (
	"runtime"
	"testing"
	"time"
)

// A waiter of this test is a transaction or a question that asks for a connection.
type waiter struct {
	name      string
	isReading bool
	goes      chan []*question // gets what it has to ask when it has a connection, or nil if it is answered
}

func (w *turns) start(name string, isReading bool, limit int) *waiter {
	x := &waiter{name, isReading, make(chan []*question, 1)}
	w.mu.Lock()
	before := len(w.questions) + len(w.transactions) + w.inUse
	w.mu.Unlock()
	go func() {
		if isReading {
			x.goes <- w.enter(&question{places: make([]place, 1), turn: make(chan bool, 1)}, limit)
		} else {
			w.waitForConnection(limit)
			x.goes <- nil
		}
	}()
	for { // until it waits or has a connection, so that the order of the calls is known
		w.mu.Lock()
		now := len(w.questions) + len(w.transactions) + w.inUse
		w.mu.Unlock()
		if now > before {
			return x
		}
		runtime.Gosched()
	}
}

// goesOn returns what x has to ask, and fails if it still waits.
func (x *waiter) goesOn(t *testing.T) []*question {
	t.Helper()
	select {
	case questions := <-x.goes:
		return questions
	case <-time.After(10 * time.Second):
		t.Fatalf("%s still waits", x.name)
		return nil
	}
}

func (x *waiter) waits(t *testing.T) {
	t.Helper()
	select {
	case <-x.goes:
		t.Fatalf("%s does not wait", x.name)
	case <-time.After(5 * time.Millisecond):
	}
}

// Transactions go in the order in which they came, and the questions that wait go together, before them.
func TestTurnsOrder(t *testing.T) {
	const limit = 2
	var w turns
	for _, name := range []string{"first", "second"} {
		w.start(name, false, limit).goesOn(t)
	}
	third, fourth := w.start("third", false, limit), w.start("fourth", false, limit)
	a, b, c := w.start("a", true, limit), w.start("b", true, limit), w.start("c", true, limit)
	for _, x := range []*waiter{third, fourth, a, b, c} {
		x.waits(t)
	}
	w.leave(limit, false)
	questions := a.goesOn(t)
	if len(questions) != 3 {
		t.Fatalf("a asks for %d calls", len(questions))
	}
	d := w.start("d", true, limit)
	w.leave(limit, false)
	third.goesOn(t) // not d: a statement that reads is at work, and a quarter of two connections is one at least
	d.waits(t)
	w.leave(limit, true)
	fourth.goesOn(t) // not d: a statement that reads had this connection
	d.waits(t)
	for _, q := range questions[1:] {
		q.turn <- false
	}
	for _, x := range []*waiter{b, c} {
		if x.goesOn(t) != nil {
			t.Errorf("%s has to ask although it has its answer", x.name)
		}
	}
	w.leave(limit, false)
	if n := len(d.goesOn(t)); n != 1 {
		t.Errorf("d asks for %d calls", n)
	}
	w.leave(limit, true)
	w.leave(limit, false)
	if w.inUse != 0 || w.reading != 0 || len(w.questions) != 0 || len(w.transactions) != 0 {
		t.Errorf("at the end: %+v", &w)
	}
}

// With one connection, neither those who read nor the transactions wait for ever while others come.
func TestTurnsOneConnection(t *testing.T) {
	const limit = 1
	var w turns
	w.start("first", false, limit).goesOn(t)
	question := w.start("a question", true, limit)
	for range 5 {
		transaction := w.start("a transaction", false, limit)
		w.leave(limit, false)
		question.goesOn(t)
		transaction.waits(t)
		question = w.start("the next question", true, limit)
		w.leave(limit, true)
		transaction.goesOn(t)
		question.waits(t)
	}
}
