// Package client has the connections of clients: read and written in strings (package text), with limits on
// how long a client may take (package limit), and with TLS between the two if the server wants that. It is part of what is trusted in package tcp.
package client

import (
	"crypto/tls"
	"net"
	"time"

	"github.com/iasakura/wandler/tcp/internal/limit"
	"github.com/iasakura/wandler/tcp/internal/text"
)

// A Listener accepts connections, and limits how many of them are open. If tls is not nil, they are
// connections inside TLS.
type Listener struct {
	*limit.Listener
	tls *tls.Config
}

func NewListener(l net.Listener) *Listener {
	return &Listener{limit.NewListener(l), nil}
}

// Accept is that of limit.Listener. It does not wait for the handshake of TLS: the first Read of the
// connection does it, within the time that the client has for that.
func (l *Listener) Accept(max uint64) (*Conn, error) {
	c, err := l.Listener.Accept(max)
	if err != nil {
		return nil, err
	}
	if l.tls != nil {
		return &Conn{text.NewConn(tls.Server(c, l.tls)), c}, nil
	}
	return &Conn{text.NewConn(c), c}, nil
}

// A Conn is the connection of a client.
type Conn struct {
	*text.Conn             // to read and write
	limits     *limit.Conn // what text.Conn reads and writes, or what TLS does
}

func (c *Conn) SetReadDeadline(t time.Time) error    { return c.limits.SetReadDeadline(t) }
func (c *Conn) SetIdleTimeout(d time.Duration) error { return c.limits.SetIdleTimeout(d) }
