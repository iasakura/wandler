// Package limit limits how long a client may keep the server waiting, and how many clients it has at
// once.
//
// It is part of what is trusted in package tcp. When a client takes too long, Read or Write fails,
// and while there are too many clients, Accept waits. The model of the network
// (Wandler/Net/Impl.lean) allows both at any time. After a failure the caller should close the
// connection.
package limit

import (
	"net"
	"sync"
	"time"
)

// A Listener limits how many of its connections are open.
type Listener struct {
	net.Listener

	mu sync.Mutex
	// open counts the connections that are not closed, and the calls of Accept that wait for one.
	open    uint64
	closed  bool
	changed sync.Cond // signalled when open gets smaller, and when l is closed
}

func NewListener(l net.Listener) *Listener {
	lis := &Listener{Listener: l}
	lis.changed.L = &lis.mu
	return lis
}

// Accept waits until fewer than max connections are open, and then for a new one. If l is closed, also
// while Accept waits, the error is net.ErrClosed.
func (l *Listener) Accept(max uint64) (*Conn, error) {
	l.mu.Lock()
	for l.open >= max && !l.closed {
		l.changed.Wait()
	}
	if l.closed {
		l.mu.Unlock()
		return nil, net.ErrClosed
	}
	l.open++
	l.mu.Unlock()
	conn, err := l.Listener.Accept()
	if err != nil {
		l.release()
		return nil, err
	}
	return &Conn{Conn: conn, from: l, read: Read, write: Write}, nil
}

// release makes room for another connection.
func (l *Listener) release() {
	l.mu.Lock()
	l.open--
	l.changed.Signal()
	l.mu.Unlock()
}

// Close closes the listener, not its connections.
func (l *Listener) Close() error {
	l.mu.Lock()
	l.closed = true
	l.changed.Broadcast()
	l.mu.Unlock()
	return l.Listener.Close()
}

const (
	// Read is for one call of Read, so also for the time without any request. SetIdleTimeout changes
	// it for a connection.
	Read = time.Minute
	// Write is for the time in which the client takes no data of a Write. There is no limit on the
	// whole Write: a large response to a slow client takes as long as it needs.
	Write = time.Minute
)

// A Conn is a connection with limits. It counts for its listener until it is closed.
type Conn struct {
	net.Conn
	from   *Listener
	closed sync.Once
	write  time.Duration

	mu sync.Mutex
	// read is the limit on a single Read.
	read time.Duration
	// deadline is that of SetReadDeadline, or zero.
	deadline time.Time
}

func (c *Conn) Close() error {
	err := c.Conn.Close()
	c.closed.Do(c.from.release)
	return err
}

// SetReadDeadline sets a time after which Read fails. The limit on a single Read holds as well. As in
// net.Conn, the zero time is no deadline, and the call is also for a Read that is waiting.
func (c *Conn) SetReadDeadline(t time.Time) error {
	c.mu.Lock()
	defer c.mu.Unlock()
	c.deadline = t
	return c.limitRead()
}

// SetIdleTimeout changes the limit on a single Read: how long the client may send nothing. A Read that
// is waiting gives the client this long from now.
func (c *Conn) SetIdleTimeout(d time.Duration) error {
	c.mu.Lock()
	defer c.mu.Unlock()
	c.read = d
	return c.limitRead()
}

// limitRead sets the deadline for a Read that starts now. Its caller has locked mu.
func (c *Conn) limitRead() error {
	end := time.Now().Add(c.read)
	if !c.deadline.IsZero() && c.deadline.Before(end) {
		end = c.deadline
	}
	return c.Conn.SetReadDeadline(end)
}

func (c *Conn) Read(p []byte) (int, error) {
	c.mu.Lock()
	err := c.limitRead()
	c.mu.Unlock()
	if err != nil {
		return 0, err
	}
	return c.Conn.Read(p)
}

func (c *Conn) Write(p []byte) (int, error) {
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
