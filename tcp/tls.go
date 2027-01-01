package tcp

import (
	"crypto/tls"
	"errors"
	"log"
	"net"

	"github.com/iasakura/wandler/tcp/internal/client"
	"github.com/iasakura/wandler/tcp/internal/dial"
	"github.com/iasakura/wandler/tcp/internal/text"
)

// This file is for connections inside TLS. In the model ListenTLS is Listen and DialTLS is Dial: the data
// of Read and Write, and of ReadDialed and WriteDialed, is what is inside TLS. So the model says nothing
// about what TLS is for: that nobody else reads or changes the data, and that the other side is the one
// that its certificate names. Package crypto/tls is trusted for that.

// ListenTLS is Listen for clients that speak TLS (version 1.2 or later). certificateFile has the
// certificate of the server, followed by those of the authorities between it and a root, and keyFile has
// the private key of the server, both as PEM. It returns false also if it cannot read them.
//
// If the files change, new connections get the new certificate (see certificate.get in package client).
//
// The client chooses between HTTP/2 and HTTP/1.1 (ALPN, RFC 7301), and then says so again with the first
// bytes that it sends. wandler.ServeAll goes by these, and speaks both. wandler.Serve speaks HTTP/1.1 only,
// so it is not for such a listener: a client that can speak HTTP/2 would do so.
func ListenTLS(addr string, certificateFile string, keyFile string) (uint64, bool) {
	l, err := net.Listen("tcp", addr)
	if err != nil {
		return 0, false
	}
	n, ok := AddTLSListener(l, certificateFile, keyFile)
	if !ok {
		l.Close()
	}
	return n, ok
}

// AddTLSListener is ListenTLS for a listener that the caller has already, which accepts TCP connections.
// Like AddListener it is not part of the model.
func AddTLSListener(l net.Listener, certificateFile string, keyFile string) (uint64, bool) {
	lis, err := client.NewTLSListener(l, certificateFile, keyFile)
	if err != nil {
		return 0, false
	}
	return listeners.Add(lis), true
}

// DialTLS is Dial for a server that speaks TLS. It fails if the server has no certificate for the host of
// addr that the computer trusts: that leads to one of the roots of the system, or of the file that the
// environment variable SSL_CERT_FILE names (crypto/x509). It logs why it does not trust a server.
//
// EndedDialed is true only if the server has said inside TLS that it sends no more, as RFC 9112, 9.8 asks
// for: others can end the connection, but they cannot say that.
func DialTLS(addr string) (uint64, bool) {
	conn, err := dial.TLS(addr, patience)
	if err != nil {
		if untrusted := (*tls.CertificateVerificationError)(nil); errors.As(err, &untrusted) {
			log.Printf("tcp: %s: %v", addr, err)
		}
		return 0, false
	}
	return dialed.Add(text.NewConn(conn)), true
}
