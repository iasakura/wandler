// Package dial has the connections that a program opens to other servers, and keeps them from one
// request to the next. It is part of what is trusted in package tcp.
package dial

import (
	"errors"
	"io"
	"net"
	"os"
	"sync"
	"time"

	"github.com/iasakura/wandler/tcp/internal/text"
)

// A line is a TCP connection, or TLS on one.
type line struct {
	*text.Conn              // to read and write, inside TLS if there is one
	tcp        *net.TCPConn // the TCP connection itself, or nil if the line may not be used again
	addr       string       // the address with which the program asked for it
	tls        bool
}

// A Conn is the loan of a line, for one request and its response. It lasts from TCP, TLS, On or Pool.Take
// until Close or Keep. After that Read and Write fail, and do not touch the line: another Conn may have
// it by then.
type Conn struct {
	line line

	// A Read holds reading for as long as it uses the line, and a Write holds writing.
	reading, writing sync.Mutex

	state    sync.Mutex // protects what follows
	over     bool       // Close or Keep was called
	end      time.Time  // that of SetEnd, or zero
	received bool       // a Read has returned data
	failed   bool       // a Read or a Write has failed
	ended    bool       // what Ended returns
	broken   bool       // the connection has ended or broken, before Close
}

// TCP connects to the server at the TCP address addr ("host:port"). It takes at most the time patience.
func TCP(addr string, patience time.Duration) (*Conn, error) {
	conn, err := net.DialTimeout("tcp", addr, patience)
	if err != nil {
		return nil, err
	}
	return lend(conn, conn, addr, false), nil
}

// lend is the first loan of a line that is new: conn, which is below or TLS on it.
func lend(conn net.Conn, below net.Conn, addr string, tls bool) *Conn {
	tcp, _ := below.(*net.TCPConn)
	return &Conn{line: line{text.NewConn(conn), tcp, addr, tls}}
}

// On is a Conn on a connection that the caller has already. Nobody has that again: Keep closes it.
func On(conn net.Conn) *Conn {
	return &Conn{line: line{Conn: text.NewConn(conn)}}
}

// Read is that of text.Conn. It waits for the time patience at most, and not after the time of SetEnd.
func (c *Conn) Read(max uint64, patience time.Duration) (string, error) {
	until := c.within(patience)
	c.reading.Lock()
	defer c.reading.Unlock()
	if c.isOver() {
		return "", net.ErrClosed
	}
	c.line.SetReadDeadline(until)
	data, err := c.line.Read(max)
	c.note(data != "", err)
	return data, err
}

// Write is that of text.Conn. It waits as Read does.
func (c *Conn) Write(data string, patience time.Duration) error {
	until := c.within(patience)
	c.writing.Lock()
	defer c.writing.Unlock()
	if c.isOver() {
		return net.ErrClosed
	}
	c.line.SetWriteDeadline(until)
	err := c.line.Write(data)
	c.note(false, err)
	return err
}

// note keeps how a Read or a Write ended.
func (c *Conn) note(received bool, err error) {
	c.state.Lock()
	defer c.state.Unlock()
	c.received = c.received || received
	if err != nil {
		c.failed = true
		c.ended = c.ended || err == io.EOF
		late := errors.Is(err, os.ErrDeadlineExceeded)
		c.broken = c.broken || !late && !c.over
	}
}

func (c *Conn) isOver() bool {
	c.state.Lock()
	defer c.state.Unlock()
	return c.over
}

// SetEnd sets a time after which Read and Write wait no longer.
func (c *Conn) SetEnd(t time.Time) {
	c.state.Lock()
	defer c.state.Unlock()
	c.end = t
}

// within returns the time that is d from now, or that of SetEnd if it is earlier.
func (c *Conn) within(d time.Duration) time.Time {
	until := time.Now().Add(d)
	c.state.Lock()
	defer c.state.Unlock()
	if !c.end.IsZero() && c.end.Before(until) {
		return c.end
	}
	return until
}

// Ended says whether the other side has ended what it sends, and Read has returned all of it. Read has
// failed then, but it may also fail for other reasons.
func (c *Conn) Ended() bool {
	c.state.Lock()
	defer c.state.Unlock()
	return c.ended
}

// Lost says whether the connection has ended or broken, and nothing has arrived on this loan of it. It is
// false if Read or Write failed only because there was no more time.
func (c *Conn) Lost() bool {
	c.state.Lock()
	defer c.state.Unlock()
	return c.broken && !c.received
}

// Close ends the loan and closes the line. A Read or a Write that waits fails.
func (c *Conn) Close() {
	if c.finish() {
		c.line.Close()
	}
}

// Keep ends the loan and gives the line to pool. If a Read or a Write has failed, or one is still
// waiting, it closes the line.
func (c *Conn) Keep(pool *Pool) {
	if c.reading.TryLock() {
		defer c.reading.Unlock()
		if c.writing.TryLock() {
			defer c.writing.Unlock()
			if c.canKeep() && c.finish() {
				pool.add(c.line)
				return
			}
		}
	}
	c.Close()
}

func (c *Conn) canKeep() bool {
	c.state.Lock()
	defer c.state.Unlock()
	return c.line.tcp != nil && !c.failed
}

// finish ends the loan. It returns false if that was done before.
func (c *Conn) finish() bool {
	c.state.Lock()
	defer c.state.Unlock()
	first := !c.over
	c.over = true
	return first
}
