package dial

import (
	"errors"
	"os"
	"slices"
	"sync"
	"time"
)

const (
	// most is how many lines a Pool has at most, and mostEach how many to one server.
	most     = 256
	mostEach = 64
	// rest is how long a line stays in a Pool. It is shorter than most servers keep a connection on which
	// nothing happens. So it is rare that the server closes one at the moment when it is used again.
	rest = 30 * time.Second
)

// past is a deadline after which Read still returns what a line has in its buffers, but does not wait.
var past = time.Unix(1, 0)

// A Pool has lines that nobody uses. The zero Pool is empty.
//
// What a server sends without a request could be taken for the response to the next one. So a line on
// which something has arrived since the last response, data or its end, is closed and not used again.
// Inside TLS there can be such data in two places: what package crypto/tls has read already is found when
// the line is added, and what it has not read when the line is taken. Only if it has read a part of a TLS
// record, and the rest is still under way, nobody notices.
type Pool struct {
	mu    sync.Mutex
	lines []*resting // the one that was added last is last
}

// resting is a line in a Pool, with the timer that closes it after the time rest.
type resting struct {
	line
	timer *time.Timer
}

// Take takes a line to addr from pool, the one that was used last. It returns nil if there is none.
//
// Nothing that could be read has arrived on that line when Take looks. What arrives from then on counts as
// sent after the loan began, also if it was under way already.
func (pool *Pool) Take(addr string, tls bool) *Conn {
	for {
		r := pool.last(addr, tls)
		if r == nil {
			return nil
		}
		r.timer.Stop()
		if quiet(r.tcp) {
			return &Conn{line: r.line}
		}
		r.Close()
	}
}

// last takes the line to addr that was added last from pool, or returns nil.
func (pool *Pool) last(addr string, tls bool) *resting {
	pool.mu.Lock()
	defer pool.mu.Unlock()
	for i, r := range slices.Backward(pool.lines) {
		if r.addr == addr && r.tls == tls {
			pool.lines = slices.Delete(pool.lines, i, i+1)
			return r
		}
	}
	return nil
}

// add puts l into pool, for the time rest at most. If there are too many, it closes the one that has been
// there longest: of those to the same server if there are too many of them, and else of all.
func (pool *Pool) add(l line) {
	l.SetReadDeadline(past)
	if _, err := l.Read(1); !errors.Is(err, os.ErrDeadlineExceeded) {
		l.Close()
		return
	}
	r := &resting{line: l}
	pool.mu.Lock()
	r.timer = time.AfterFunc(rest, func() {
		if pool.remove(r) {
			r.Close()
		}
	})
	pool.lines = append(pool.lines, r)
	out := pool.tooMany(l)
	pool.mu.Unlock()
	if out != nil {
		out.timer.Stop()
		out.Close()
	}
}

// tooMany takes a line from pool if there are too many, now that l was added. pool.mu is locked.
func (pool *Pool) tooMany(l line) *resting {
	each, oldest := 0, 0
	for i, r := range slices.Backward(pool.lines) {
		if r.addr == l.addr && r.tls == l.tls {
			each++
			oldest = i
		}
	}
	if each <= mostEach {
		if len(pool.lines) <= most {
			return nil
		}
		oldest = 0
	}
	out := pool.lines[oldest]
	pool.lines = slices.Delete(pool.lines, oldest, oldest+1)
	return out
}

// remove takes r from pool. It returns false if r is not there.
func (pool *Pool) remove(r *resting) bool {
	pool.mu.Lock()
	defer pool.mu.Unlock()
	i := slices.Index(pool.lines, r)
	if i < 0 {
		return false
	}
	pool.lines = slices.Delete(pool.lines, i, i+1)
	return true
}
