package client

import (
	"crypto/tls"
	"log"
	"net"
	"os"
	"sync"
	"time"

	"github.com/iasakura/wandler/tcp/internal/limit"
)

// NewTLSListener returns a listener for clients that speak TLS, with the certificate and the key in the
// two files. It fails if it cannot read them.
func NewTLSListener(l net.Listener, certificateFile string, keyFile string) (*Listener, error) {
	files := &certificate{certificateFile: certificateFile, keyFile: keyFile}
	if _, err := files.get(nil); err != nil {
		return nil, err
	}
	return &Listener{limit.NewListener(l), &tls.Config{
		GetCertificate: files.get,
		NextProtos:     []string{"h2", "http/1.1"},
		MinVersion:     tls.VersionTLS12,
		// For TLS 1.2 these are the suites of crypto/tls that HTTP/2 allows (RFC 9113, 9.2.2). The
		// suites of TLS 1.3 are not chosen here.
		CipherSuites: []uint16{
			tls.TLS_ECDHE_ECDSA_WITH_AES_128_GCM_SHA256, tls.TLS_ECDHE_RSA_WITH_AES_128_GCM_SHA256,
			tls.TLS_ECDHE_ECDSA_WITH_AES_256_GCM_SHA384, tls.TLS_ECDHE_RSA_WITH_AES_256_GCM_SHA384,
			tls.TLS_ECDHE_ECDSA_WITH_CHACHA20_POLY1305_SHA256, tls.TLS_ECDHE_RSA_WITH_CHACHA20_POLY1305_SHA256,
		},
	}}, nil
}

// A certificate is that of a server, with its key, in two files.
type certificate struct {
	certificateFile string
	keyFile         string

	mu     sync.Mutex
	loaded *tls.Certificate
	seen   [2]stamp // of the files, when they were last read
}

// A stamp changes when a file does.
type stamp struct {
	changed time.Time
	size    int64
}

func stampOf(name string) stamp {
	info, err := os.Stat(name)
	if err != nil {
		return stamp{}
	}
	return stamp{info.ModTime(), info.Size()}
}

// get returns the certificate for a new connection. It looks at the files each time, and reads them if they
// have changed, so a certificate that is renewed needs no restart. If it cannot read them, or the key does
// not belong to the certificate, as when only one file is written yet, it logs that and goes on with the
// certificate that it had. It fails if it never had one.
func (c *certificate) get(*tls.ClientHelloInfo) (*tls.Certificate, error) {
	c.mu.Lock()
	defer c.mu.Unlock()
	now := [2]stamp{stampOf(c.certificateFile), stampOf(c.keyFile)}
	if c.loaded != nil && now == c.seen {
		return c.loaded, nil
	}
	c.seen = now
	loaded, err := tls.LoadX509KeyPair(c.certificateFile, c.keyFile)
	if err == nil {
		c.loaded = &loaded
		return c.loaded, nil
	}
	log.Printf("tcp: cannot use the certificate: %v", err)
	if c.loaded != nil {
		return c.loaded, nil
	}
	return nil, err
}
