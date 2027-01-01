package wandler

import (
	"sync"

	"github.com/iasakura/wandler/tcp"
)

// A server is what the goroutines of one call of Serve share: the connections that it serves.
type server struct {
	mu       sync.Mutex
	stopping bool
	// conns has an entry for each connection from start to finish. It says whether the connection is
	// idle: it waits for a request, and no byte of one has arrived.
	conns map[*conn]bool
	ended *sync.Cond // signalled when a connection leaves conns
}

type conn struct {
	number uint64 // for package tcp
}

func newServer() *server {
	s := &server{conns: make(map[*conn]bool)}
	s.ended = sync.NewCond(&s.mu)
	return s
}

// start adds a connection. Its goroutine must call finish.
func (s *server) start(number uint64) *conn {
	c := &conn{number: number}
	s.mu.Lock()
	s.conns[c] = false
	s.mu.Unlock()
	return c
}

// finish closes c and removes it.
func (s *server) finish(c *conn) {
	tcp.Close(c.number)
	s.mu.Lock()
	delete(s.conns, c)
	s.ended.Signal()
	s.mu.Unlock()
}

// read waits for data on c. If the server stops while c is idle, read fails.
func (s *server) read(c *conn, idle bool) (string, bool) {
	if !idle {
		return tcp.Read(c.number, readSize)
	}
	if !s.setIdle(c, true) {
		return "", false
	}
	data, ok := tcp.Read(c.number, readSize)
	// If the server is stopping now, it has ended the wait, and c is closed. No handler gets a request
	// in data.
	if !s.setIdle(c, false) {
		return "", false
	}
	return data, ok
}

// setIdle returns false if the server is stopping.
func (s *server) setIdle(c *conn, idle bool) bool {
	s.mu.Lock()
	s.conns[c] = idle
	stopping := s.stopping
	s.mu.Unlock()
	return !stopping
}

// settle is setIdle(c, true) for a goroutine that is not the one of c: it does nothing if c has
// finished.
func (s *server) settle(c *conn) bool {
	s.mu.Lock()
	_, ok := s.conns[c]
	if ok {
		s.conns[c] = true
	}
	stopping := s.stopping
	s.mu.Unlock()
	return !stopping
}

func (s *server) isStopping() bool {
	s.mu.Lock()
	stopping := s.stopping
	s.mu.Unlock()
	return stopping
}

// stop ends the idle connections and waits until the others have ended. No connection may start
// after it.
func (s *server) stop() {
	s.mu.Lock()
	s.stopping = true
	for c, idle := range s.conns {
		if idle {
			tcp.SetReadDeadline(c.number, 0) // its goroutine closes it
		}
	}
	for len(s.conns) > 0 {
		s.ended.Wait()
	}
	s.mu.Unlock()
}
