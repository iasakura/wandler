package store

import (
	"context"
	"database/sql"
	"math"
	"sync"
)

// A turns decides who gets the next connection of a Postgres, when all are in use. A transaction (a Commit that writes,
// a View, or one that locks keys) has a connection to itself until it ends. The calls that only read share one for a
// statement (together.go).
//
// database/sql would give a connection that is free to any of those who wait, by chance. Then some wait many times as
// long as others, and the short statements wait as long as the transactions. Here transactions get connections in the
// order in which they came. Statements that read go first, because they are short and one is for all that wait. But
// while transactions wait, they have a quarter of the connections at most, and two of them do not follow each
// other on a connection, so that the transactions go on too.
//
// Nothing depends on this but how long calls wait. Those who use the DB without it also wait for the connections that
// are in use, as database/sql has it.
type turns struct {
	mu           sync.Mutex
	inUse        int           // connections that somebody has
	reading      int           // those of them that a statement of together.go has
	questions    []*question   // the calls that wait to read
	transactions []chan<- bool // the transactions that wait
}

// askers is how many statements that read may be at work at a time. With fewer, more calls share one, but calls wait
// that could have asked at once: with 4, and 1 ms to the database, 16 clients got their answers a third later than
// with 16. With 128 clients that made no difference.
var askers = 16

// limit returns how many connections there may be.
func (s *Postgres) limit() int {
	if n := s.DB.Stats().MaxOpenConnections; n > 0 {
		return n
	}
	return math.MaxInt
}

// connect returns a connection for a transaction. It has to be given back with release.
func (s *Postgres) connect() (*sql.Conn, error) {
	s.turns.waitForConnection(s.limit())
	conn, err := s.DB.Conn(context.Background())
	if err != nil {
		s.turns.leave(s.limit(), false)
		return nil, err
	}
	return conn, nil
}

// release gives a connection from connect back.
func (s *Postgres) release(conn *sql.Conn) {
	conn.Close()
	s.turns.leave(s.limit(), false)
}

// waitForConnection returns when a transaction may have a connection. Then leave has to be called.
func (w *turns) waitForConnection(limit int) {
	w.mu.Lock()
	if w.inUse < limit {
		w.inUse++
		w.mu.Unlock()
		return
	}
	turn := make(chan bool)
	w.transactions = append(w.transactions, turn)
	w.mu.Unlock()
	<-turn
}

// leave says that a connection is free, and gives it to the next. isReading says whether a statement that reads had it.
func (w *turns) leave(limit int, isReading bool) {
	w.mu.Lock()
	defer w.mu.Unlock()
	w.inUse--
	if isReading {
		w.reading--
	}
	for w.inUse < limit {
		mayRead := len(w.questions) > 0 && w.reading < askers
		mayBegin := len(w.transactions) > 0
		switch {
		case mayRead && (!mayBegin || !isReading && w.reading < max(1, limit/4)):
			w.reading++
			w.questions[0].turn <- true // does not block: the channel has room
			w.questions = w.questions[1:]
		case mayBegin:
			close(w.transactions[0])
			w.transactions = w.transactions[1:]
		default:
			return
		}
		w.inUse++
	}
}
