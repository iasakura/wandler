// Package dial connects to servers that speak TLS. It is part of what is trusted in package tcp.
package dial

import (
	"context"
	"crypto/tls"
	"errors"
	"io"
	"net"
	"time"
)

// TLS connects to the server at the TCP address addr ("host:port"), and checks that it has a certificate
// for that host. All of it takes at most the time patience.
//
// It is tls.DialWithDialer, but for how the connection ends. Read returns io.EOF only if the server has
// said, inside TLS, that it sends no more (close_notify). Package crypto/tls alone also does so if the
// connection below ends between two records, and anybody on the way can end that one.
func TLS(addr string, patience time.Duration) (*tls.Conn, error) {
	host, _, err := net.SplitHostPort(addr)
	if err != nil {
		return nil, err
	}
	ctx, cancel := context.WithTimeout(context.Background(), patience)
	defer cancel()
	below, err := new(net.Dialer).DialContext(ctx, "tcp", addr)
	if err != nil {
		return nil, err
	}
	conn := tls.Client(belowTLS{below}, &tls.Config{ServerName: host})
	if err := conn.HandshakeContext(ctx); err != nil {
		below.Close()
		return nil, err
	}
	return conn, nil
}

// errCut is the error when a connection ends below TLS, and not inside it.
var errCut = errors.New("the connection has ended, but TLS has not")

// belowTLS is a connection whose end is an error, and is not taken for the end of what is inside TLS.
type belowTLS struct{ net.Conn }

func (c belowTLS) Read(p []byte) (int, error) {
	n, err := c.Conn.Read(p)
	if err == io.EOF {
		err = errCut
	}
	return n, err
}
