// Package limit limits how long a client may keep the server waiting.
//
// It is part of what is trusted in package tcp. When a client takes too long, Read or Write fails,
// which the model of the network (Wandler/Net/Impl.lean) allows at any time. Then the caller should
// close the connection.
package limit

import (
	"net"
	"sync"
	"time"
)

const (
	// Read is for one call of Read, so also for the time without any request.
	Read = time.Minute
	// Request is for all the data between two calls of Write, from its first byte on. For a server
	// that answers each request with one Write, this is the time to receive one request.
	Request = 5 * time.Minute
	// Write is for the time in which the client takes no data of a Write. There is no limit on the
	// whole Write: a large response to a slow client takes as long as it needs.
	Write = time.Minute
)

// A Conn is a connection with limits.
type Conn struct {
	net.Conn
	read, request, write time.Duration

	mu sync.Mutex
	// requestEnd is when the request that is being received must be complete. It is zero if nothing
	// was received since the last Write.
	requestEnd time.Time
}

// New gives conn the limits above.
func New(conn net.Conn) *Conn {
	return &Conn{Conn: conn, read: Read, request: Request, write: Write}
}

func (c *Conn) Read(p []byte) (int, error) {
	deadline := time.Now().Add(c.read)
	c.mu.Lock()
	if !c.requestEnd.IsZero() && c.requestEnd.Before(deadline) {
		deadline = c.requestEnd
	}
	c.mu.Unlock()
	c.Conn.SetReadDeadline(deadline)
	n, err := c.Conn.Read(p)
	if n > 0 {
		c.mu.Lock()
		if c.requestEnd.IsZero() {
			c.requestEnd = time.Now().Add(c.request)
		}
		c.mu.Unlock()
	}
	return n, err
}

func (c *Conn) Write(p []byte) (int, error) {
	c.mu.Lock()
	c.requestEnd = time.Time{}
	c.mu.Unlock()
	written := 0
	for {
		c.Conn.SetWriteDeadline(time.Now().Add(c.write))
		n, err := c.Conn.Write(p[written:])
		written += n
		if timeout, ok := err.(net.Error); n > 0 && ok && timeout.Timeout() {
			continue // the client is slow, but it took some data
		}
		return written, err
	}
}
