package tcp_test

import (
	"crypto/tls"
	"io"
	"net"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"github.com/iasakura/wandler/internal/testcert"
	"github.com/iasakura/wandler/tcp"
)

// listenTLS returns a listener for clients that speak TLS, its address, and how a client has to speak TLS
// to it.
func listenTLS(t *testing.T) (n uint64, addr string, config *tls.Config) {
	t.Helper()
	authority := testcert.NewAuthority(t)
	dir := t.TempDir()
	certificate, key := filepath.Join(dir, "certificate.pem"), filepath.Join(dir, "key.pem")
	authority.Write(certificate, key, "127.0.0.1")
	l := listen(t)
	n, ok := tcp.AddTLSListener(l, certificate, key)
	if !ok {
		t.Fatal("AddTLSListener failed")
	}
	return n, l.Addr().String(), &tls.Config{RootCAs: authority.Roots(), ServerName: "127.0.0.1"}
}

// dialRaw connects without a handshake. The first Read or Write of the client does it, and the first Read
// of the server.
func dialRaw(addr string, config *tls.Config) (net.Conn, error) {
	conn, err := net.Dial("tcp", addr)
	if err != nil {
		return nil, err
	}
	return tls.Client(conn, config), nil
}

// The versions and suites of TLS that the server takes, and the version of HTTP that it agrees on.
func TestListenTLS(t *testing.T) {
	n, addr, trusting := listenTLS(t)
	defer tcp.CloseListener(n)
	go func() {
		for {
			c, ok := tcp.Accept(n, 100)
			if !ok {
				return
			}
			go func() {
				defer tcp.Close(c)
				if data, ok := tcp.Read(c, 100); ok {
					tcp.Write(c, "got "+data)
				}
			}()
		}
	}()
	for _, test := range []struct {
		name      string
		configure func(*tls.Config)
		protocol  string // "refused" if there is no connection
	}{
		{"no ALPN", func(c *tls.Config) {}, ""},
		{"HTTP/1.1", func(c *tls.Config) { c.NextProtos = []string{"http/1.1"} }, "http/1.1"},
		{"both", func(c *tls.Config) { c.NextProtos = []string{"http/1.1", "h2"} }, "h2"},
		{"TLS 1.2", func(c *tls.Config) { c.MaxVersion = tls.VersionTLS12; c.NextProtos = []string{"h2"} }, "h2"},
		{"TLS 1.1", func(c *tls.Config) { c.MinVersion, c.MaxVersion = tls.VersionTLS10, tls.VersionTLS11 }, "refused"},
		{"a suite that HTTP/2 does not allow", func(c *tls.Config) {
			c.MaxVersion = tls.VersionTLS12
			c.CipherSuites = []uint16{tls.TLS_ECDHE_ECDSA_WITH_AES_128_CBC_SHA}
		}, "refused"},
		{"another name", func(c *tls.Config) { c.ServerName = "example.com" }, "refused"},
	} {
		t.Run(test.name, func(t *testing.T) {
			config := trusting.Clone()
			test.configure(config)
			client, err := tls.Dial("tcp", addr, config)
			if err != nil {
				if test.protocol != "refused" {
					t.Error(err)
				}
				return
			}
			defer client.Close()
			if got := client.ConnectionState().NegotiatedProtocol; got != test.protocol {
				t.Errorf("the protocol is %q, not %q", got, test.protocol)
			}
			io.WriteString(client, "hello")
			// The answer ends with the alert of TLS that says so, or there would be an error.
			if got, err := io.ReadAll(client); string(got) != "got hello" || err != nil {
				t.Errorf("the client received %q, %v", got, err)
			}
		})
	}
}

// What is not TLS is not data.
func TestNotTLS(t *testing.T) {
	n, addr, _ := listenTLS(t)
	defer tcp.CloseListener(n)
	client, err := net.Dial("tcp", addr)
	if err != nil {
		t.Fatal(err)
	}
	defer client.Close()
	c, _ := tcp.Accept(n, 1)
	defer tcp.Close(c)
	io.WriteString(client, "GET / HTTP/1.1\r\nHost: x\r\n\r\n")
	if data, ok := tcp.Read(c, 100); ok || tcp.Write(c, "x") {
		t.Errorf("Read = %q, or Write succeeded", data)
	}
}

func TestListenTLSFails(t *testing.T) {
	authority := testcert.NewAuthority(t)
	dir := t.TempDir()
	certificate, key := filepath.Join(dir, "certificate.pem"), filepath.Join(dir, "key.pem")
	authority.Write(certificate, key, "127.0.0.1")
	otherKey := filepath.Join(dir, "other.pem")
	authority.Write(filepath.Join(dir, "unused.pem"), otherKey, "127.0.0.1")
	for _, test := range []struct{ addr, certificate, key string }{
		{"127.0.0.1:0", certificate, filepath.Join(dir, "missing.pem")},
		{"127.0.0.1:0", key, key},
		{"127.0.0.1:0", certificate, otherKey},
		{"127.0.0.1:0", "\x00", strings.Repeat("x", 1<<20)},
		{"127.0.0.1:99999", certificate, key},
	} {
		if n, ok := tcp.ListenTLS(test.addr, test.certificate, test.key); ok {
			t.Errorf("ListenTLS(%.20q, %.20q, %.20q) = %d", test.addr, test.certificate, test.key, n)
		}
	}
	n, ok := tcp.ListenTLS("127.0.0.1:0", certificate, key)
	if !ok {
		t.Error("ListenTLS failed")
	}
	tcp.CloseListener(n)
}

// New connections get the certificate that the files have when they begin. While the files do not belong
// together, or one is missing, they get the one before. An open connection goes on.
func TestNewCertificate(t *testing.T) {
	first, second := testcert.NewAuthority(t), testcert.NewAuthority(t)
	dir := t.TempDir()
	certificate, key := filepath.Join(dir, "certificate.pem"), filepath.Join(dir, "key.pem")
	first.Write(certificate, key, "127.0.0.1")
	l := listen(t)
	n, ok := tcp.AddTLSListener(l, certificate, key)
	if !ok {
		t.Fatal("AddTLSListener failed")
	}
	defer tcp.CloseListener(n)
	// dial connects if the server has a certificate of this authority.
	dial := func(authority *testcert.Authority) *tls.Conn {
		client, err := dialRaw(l.Addr().String(), &tls.Config{RootCAs: authority.Roots(), ServerName: "127.0.0.1"})
		if err != nil {
			t.Fatal(err)
		}
		c, _ := tcp.Accept(n, 100)
		t.Cleanup(func() { client.Close(); tcp.Close(c) })
		go func() {
			for {
				data, ok := tcp.Read(c, 100)
				if !ok {
					return
				}
				tcp.Write(c, data)
			}
		}()
		return client.(*tls.Conn)
	}
	answers := func(client *tls.Conn) bool {
		client.SetDeadline(time.Now().Add(10 * time.Second))
		if _, err := io.WriteString(client, "x"); err != nil {
			return false
		}
		_, err := io.ReadFull(client, make([]byte, 1))
		return err == nil
	}
	expect := func(when string, has, hasNot *testcert.Authority) {
		t.Helper()
		if !answers(dial(has)) || answers(dial(hasNot)) {
			t.Errorf("%s: the server has the wrong certificate", when)
		}
	}
	old := dial(first)
	if !answers(old) {
		t.Fatal("no answer")
	}
	expect("at the start", first, second)
	newKey := filepath.Join(dir, "new.pem")
	second.Write(certificate, newKey, "127.0.0.1")
	expect("without the new key", first, second)
	if err := os.Remove(key); err != nil {
		t.Fatal(err)
	}
	expect("without a key", first, second)
	if err := os.Rename(newKey, key); err != nil {
		t.Fatal(err)
	}
	expect("with both files", second, first)
	if !answers(old) {
		t.Error("the open connection has ended")
	}
}

// trusted is the authority that the computer trusts, as far as this process knows.
var trusted *testcert.Authority

// trust makes trusted. The process reads the roots of the system when it needs them first, and then never
// again, so this must come before, and there is one authority for all tests.
func trust(t *testing.T) *testcert.Authority {
	t.Helper()
	if trusted == nil {
		trusted = testcert.NewAuthority(t)
		roots := filepath.Join(t.TempDir(), "roots.pem")
		if err := os.WriteFile(roots, trusted.PEM(), 0o600); err != nil {
			t.Fatal(err)
		}
		t.Setenv("SSL_CERT_FILE", roots)
	}
	return trusted
}

// DialTLS connects to a server that has a certificate for the name, from an authority that the computer
// trusts, and to no other. The other functions of dial.go are for its connections too.
func TestDialTLS(t *testing.T) {
	authority := trust(t)
	for _, test := range []struct {
		name      string
		authority *testcert.Authority
		host      string
		ok        bool
	}{
		{"trusted", authority, "127.0.0.1", true},
		{"for another host", authority, "example.com", false},
		{"from another authority", testcert.NewAuthority(t), "127.0.0.1", false},
	} {
		t.Run(test.name, func(t *testing.T) {
			dir := t.TempDir()
			certificate, key := filepath.Join(dir, "certificate.pem"), filepath.Join(dir, "key.pem")
			test.authority.Write(certificate, key, test.host)
			pair, err := tls.LoadX509KeyPair(certificate, key)
			if err != nil {
				t.Fatal(err)
			}
			l := tls.NewListener(listen(t), &tls.Config{Certificates: []tls.Certificate{pair}})
			received := make(chan string, 1)
			go func() {
				server, err := l.Accept()
				if err != nil {
					received <- err.Error()
					return
				}
				defer server.Close()
				all, _ := io.ReadAll(io.LimitReader(server, 100_000))
				received <- string(all)
				io.WriteString(server, strings.ToUpper(string(all)))
			}()
			c, ok := tcp.DialTLS(l.Addr().String())
			if ok != test.ok {
				t.Fatalf("DialTLS = %d, %v", c, ok)
			}
			if !ok {
				if got := <-received; got != "" {
					t.Errorf("the server received %q", got)
				}
				return
			}
			defer tcp.CloseDialed(c)
			sent := strings.Repeat("0123456789abcdef", 6250)
			if !tcp.WriteDialed(c, sent) {
				t.Fatal("WriteDialed failed")
			}
			if got := <-received; got != sent {
				t.Errorf("the server received %d bytes, not what was sent", len(got))
			}
			if got := readAll(t, tcp.ReadDialed, c, len(sent)); got != strings.ToUpper(sent) {
				t.Error("not what the server sent")
			}
			if data, ok := tcp.ReadDialed(c, 100); ok {
				t.Errorf("ReadDialed = %q after the end", data)
			}
		})
	}
}

// A server that does not speak TLS gets nothing of the program, and DialTLS fails.
func TestDialTLSPlain(t *testing.T) {
	l := listen(t)
	go func() {
		if server, err := l.Accept(); err == nil {
			io.WriteString(server, "220 this is another protocol\r\n")
			server.Close()
		}
	}()
	if c, ok := tcp.DialTLS(l.Addr().String()); ok {
		t.Errorf("DialTLS = %d", c)
	}
}

// The end of a connection is the end of what the server sends only if the server says so inside TLS.
// Anybody on the way can end the connection below. Then there is no more data, but EndedDialed is false.
func TestDialTLSEnds(t *testing.T) {
	dir := t.TempDir()
	certificate, key := filepath.Join(dir, "certificate.pem"), filepath.Join(dir, "key.pem")
	trust(t).Write(certificate, key, "127.0.0.1")
	pair, err := tls.LoadX509KeyPair(certificate, key)
	if err != nil {
		t.Fatal(err)
	}
	for _, cut := range []bool{false, true} {
		for _, version := range []uint16{tls.VersionTLS12, tls.VersionTLS13} {
			l := listen(t)
			go func() {
				below, err := l.Accept()
				if err != nil {
					return
				}
				server := tls.Server(below, &tls.Config{Certificates: []tls.Certificate{pair}, MaxVersion: version})
				io.WriteString(server, "abc")
				if cut {
					below.Close()
				} else {
					server.Close()
				}
			}()
			c, ok := tcp.DialTLS(l.Addr().String())
			if !ok {
				t.Fatal("DialTLS failed")
			}
			defer tcp.CloseDialed(c)
			if got := readAll(t, tcp.ReadDialed, c, 3); got != "abc" {
				t.Errorf("got %q", got)
			}
			if data, ok := tcp.ReadDialed(c, 100); ok {
				t.Errorf("ReadDialed = %q after the end", data)
			}
			if tcp.EndedDialed(c) == cut {
				t.Errorf("EndedDialed = %v, cut = %v", !cut, cut)
			}
		}
	}
}
