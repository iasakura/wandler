// Package limit limits how long a client may keep the server waiting, and how many clients it has at
// once.
//
// It is part of what is trusted in package tcp. When a client takes too long, Read or Write fails,
// and while there are too many clients, Accept waits. The model of the network
// (Wandler/Net/Impl.lean) allows both at any time. After a failure the caller should close the
// connection.
package limit

import (
	"io"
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
	// Close is the longest time that Close waits for the client. It is that of net/http: about what a
	// packet needs to go around the world and back.
	Close = time.Second / 2
)

// A Conn is a connection with limits. It counts for its listener until Close returns.
type Conn struct {
	net.Conn
	from   *Listener
	closed sync.Once
	write  time.Duration

	reading sync.Mutex // held by Read, and by Close while it drops data

	mu sync.Mutex
	// read is the limit on a single Read.
	read time.Duration
	// deadline is that of SetReadDeadline, or zero.
	deadline time.Time
	// answered says that a Write succeeded, and that no Read or Write has failed since.
	answered bool
	// closing says that Close has begun. Then the deadlines are its own.
	closing bool
	// writeDeadline is that of SetWriteDeadline, or zero.
	writeDeadline time.Time
}

// SetWriteDeadline sets a time after which Write fails. The limit on the time in which the client takes no
// data holds as well.
//
// It is for crypto/tls. That calls it when it begins to close the connection, writes that to the client,
// and then calls Close. What it writes is no answer, so it does not make Close wait for the client.
func (c *Conn) SetWriteDeadline(t time.Time) error {
	c.mu.Lock()
	defer c.mu.Unlock()
	c.writeDeadline = t
	return c.Conn.SetWriteDeadline(t)
}

// Close closes the connection. If data has come that nobody has read, or comes later, the operating
// system resets the connection, and then the client may not get what was written last. So if the client
// may still be sending and may not have read an answer yet, Close closes the side for writing first,
// and drops what comes, until the client closes or the time is over (RFC 9112, 9.6).
//
// Close does not wait if no Write succeeded since the last Read that failed. Then the server was waiting
// for the client when that Read failed, and has not answered since: the client is idle or too slow, or
// it has closed the connection. Nor does Close wait if a Read is waiting.
func (c *Conn) Close() error {
	if c.reading.TryLock() {
		defer c.reading.Unlock()
		c.drop()
	}
	err := c.Conn.Close()
	c.closed.Do(c.from.release)
	return err
}

// drop drops what the client sends, if Close has to wait.
func (c *Conn) drop() {
	conn, ok := c.Conn.(interface{ CloseWrite() error }) // as net.TCPConn
	c.mu.Lock()
	ok = ok && c.answered
	c.closing = true
	if ok {
		c.Conn.SetReadDeadline(time.Now().Add(Close))
	}
	c.mu.Unlock()
	if ok && conn.CloseWrite() == nil {
		io.Copy(io.Discard, c.Conn)
	}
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
	if c.closing {
		return net.ErrClosed
	}
	end := time.Now().Add(c.read)
	if !c.deadline.IsZero() && c.deadline.Before(end) {
		end = c.deadline
	}
	return c.Conn.SetReadDeadline(end)
}

func (c *Conn) Read(p []byte) (int, error) {
	c.reading.Lock()
	defer c.reading.Unlock()
	c.mu.Lock()
	err := c.limitRead()
	c.mu.Unlock()
	if err != nil {
		return 0, err
	}
	n, err := c.Conn.Read(p)
	if err != nil {
		c.mu.Lock()
		c.answered = false
		c.mu.Unlock()
	}
	return n, err
}

// limitWrite sets the deadline for a Write that starts now.
func (c *Conn) limitWrite() {
	c.mu.Lock()
	defer c.mu.Unlock()
	end := time.Now().Add(c.write)
	if !c.writeDeadline.IsZero() && c.writeDeadline.Before(end) {
		end = c.writeDeadline
	}
	c.Conn.SetWriteDeadline(end)
}

func (c *Conn) Write(p []byte) (int, error) {
	written := 0
	for {
		c.limitWrite()
		n, err := c.Conn.Write(p[written:])
		written += n
		if isSlow(int64(n), err) {
			continue
		}
		c.noteWrite(err)
		return written, err
	}
}

// WriteBuffers writes the buffers one after the other, with the limits of one Write. If Conn is a TCP
// connection, the operating system gets them in one call.
func (c *Conn) WriteBuffers(buffers net.Buffers) error {
	for {
		c.limitWrite()
		n, err := buffers.WriteTo(c.Conn) // takes what was written from buffers
		if isSlow(n, err) {
			continue
		}
		c.noteWrite(err)
		return err
	}
}

// isSlow says whether a write that wrote n bytes ended because the client is slow, but took some data.
func isSlow(n int64, err error) bool {
	timeout, ok := err.(net.Error)
	return n > 0 && ok && timeout.Timeout()
}

// noteWrite sets answered after a write.
func (c *Conn) noteWrite(err error) {
	c.mu.Lock()
	defer c.mu.Unlock()
	if err != nil {
		c.answered = false
	} else if c.writeDeadline.IsZero() {
		c.answered = true
	}
}
