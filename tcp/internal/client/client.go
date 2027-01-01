// Package client has the connections of clients: read and written in strings (package text), with limits on
// how long a client may take (package limit). It is part of what is trusted in package tcp.
package client

import (
	"net"
	"time"

	"github.com/iasakura/wandler/tcp/internal/limit"
	"github.com/iasakura/wandler/tcp/internal/text"
)

// A Listener accepts connections, and limits how many of them are open.
type Listener struct {
	*limit.Listener
}

func NewListener(l net.Listener) *Listener {
	return &Listener{limit.NewListener(l)}
}

// Accept is that of limit.Listener.
func (l *Listener) Accept(max uint64) (*Conn, error) {
	c, err := l.Listener.Accept(max)
	if err != nil {
		return nil, err
	}
	return &Conn{text.NewConn(c), c}, nil
}

// A Conn is the connection of a client.
type Conn struct {
	*text.Conn             // to read and write
	limits     *limit.Conn // what text.Conn reads and writes
}

func (c *Conn) SetReadDeadline(t time.Time) error    { return c.limits.SetReadDeadline(t) }
func (c *Conn) SetIdleTimeout(d time.Duration) error { return c.limits.SetIdleTimeout(d) }
