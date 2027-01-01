package wandler

import (
	"bufio"
	"crypto/tls"
	"io"
	"log"
	"net"
	"net/http"
	"net/http/httptest"
	"os"
	"path/filepath"
	"testing"

	"github.com/iasakura/wandler/internal/testcert"
)

// trustForAsk returns an authority that the computer trusts, as far as this process knows. The process reads
// the roots of the system once, so it is the same authority for all tests.
func trustForAsk(t testing.TB) *testcert.Authority {
	t.Helper()
	if trustedForAsk == nil {
		trustedForAsk = testcert.NewAuthority(t)
	}
	roots := filepath.Join(t.TempDir(), "roots.pem")
	if err := os.WriteFile(roots, trustedForAsk.PEM(), 0o600); err != nil {
		t.Fatal(err)
	}
	t.Setenv("SSL_CERT_FILE", roots)
	return trustedForAsk
}

var trustedForAsk *testcert.Authority

// tlsFor has a certificate for host from a.
func tlsFor(t testing.TB, a *testcert.Authority, host string) *tls.Config {
	t.Helper()
	dir := t.TempDir()
	certificateFile, keyFile := filepath.Join(dir, "certificate.pem"), filepath.Join(dir, "key.pem")
	a.Write(certificateFile, keyFile, host)
	pair, err := tls.LoadX509KeyPair(certificateFile, keyFile)
	if err != nil {
		t.Fatal(err)
	}
	return &tls.Config{Certificates: []tls.Certificate{pair}}
}

// With TLS, Ask gets the response of an HTTPS server that the computer trusts, and sends nothing to
// another.
func TestAskTLS(t *testing.T) {
	authority := trustForAsk(t)
	over := AskConfig{TLS: true}

	t.Run("net/http", func(t *testing.T) {
		for _, c := range []struct {
			name   string
			config *tls.Config // or nil for a server without TLS
			ask    AskConfig
			want   string
		}{
			{"trusted", tlsFor(t, authority, "127.0.0.1"), over, `200 "HTTP/1.1 127.0.0.1" A="b"`},
			{"for another host", tlsFor(t, authority, "example.com"), over, "none"},
			{"from another authority", tlsFor(t, testcert.NewAuthority(t), "127.0.0.1"), over, "none"},
			{"server without TLS", nil, over, "none"},
		} {
			requests := 0
			s := httptest.NewUnstartedServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
				requests++
				host, _, _ := net.SplitHostPort(r.Host)
				w.Header()["Content-Type"] = nil
				w.Header().Set("A", "b")
				io.WriteString(w, r.Proto+" "+host)
			}))
			s.Config.ErrorLog = log.New(io.Discard, "", 0) // failed handshakes
			if c.config != nil {
				s.TLS = c.config
				s.EnableHTTP2 = true // for clients that ask for it, which Ask does not
				s.StartTLS()
			} else {
				s.Start()
			}
			got := show(Ask(address(s), &Request{Method: "GET", Target: "/"}, c.ask))
			s.Close() // waits for the handler
			if got != c.want {
				t.Errorf("%s: %s, not %s", c.name, got, c.want)
			}
			if (requests == 1) != (c.want != "none") {
				t.Errorf("%s: %d requests", c.name, requests)
			}
		}
	})

	// Without TLS, Ask gets no response from a server that speaks TLS, but an error of TLS or of HTTP.
	t.Run("without TLS", func(t *testing.T) {
		s := httptest.NewUnstartedServer(http.NotFoundHandler())
		s.Config.ErrorLog = log.New(io.Discard, "", 0)
		s.StartTLS()
		defer s.Close()
		if answer, ok := Ask(address(s), &Request{Method: "GET", Target: "/"}, AskConfig{}); ok && answer.Status != 400 {
			t.Errorf("Ask = %s", show(answer, ok))
		}
	})

	t.Run("kept", func(t *testing.T) {
		s := httptest.NewUnstartedServer(nil)
		s.TLS = tlsFor(t, authority, "127.0.0.1")
		testAskKeeps(t, s, s.StartTLS, over)
	})

	// A response without a length is whole only if TLS has ended (RFC 9112, 9.8). One with a length may
	// come from a server that just closes the connection.
	t.Run("end", func(t *testing.T) {
		config := tlsFor(t, authority, "127.0.0.1")
		for _, c := range []struct {
			answer string
			cut    bool // the connection ends below TLS
			want   string
		}{
			{"HTTP/1.1 200 OK\r\n\r\nabc", false, `200 "abc"`},
			{"HTTP/1.1 200 OK\r\n\r\nabc", true, "none"},
			{"HTTP/1.1 200 OK\r\ncontent-length: 3\r\n\r\nabc", true, `200 "abc"`},
			{"HTTP/1.1 200 OK\r\ncontent-length: 4\r\n\r\nabc", true, "none"},
			{"HTTP/1.1 200 OK\r\ntransfer-encoding: chunked\r\n\r\n3\r\nabc\r\n0\r\n\r\n", true, `200 "abc"`},
			{"HTTP/1.1 200 OK\r\ntransfer-encoding: chunked\r\n\r\n3\r\nabc\r\n", true, "none"},
		} {
			l, err := net.Listen("tcp", "127.0.0.1:0")
			if err != nil {
				t.Fatal(err)
			}
			go func() {
				below, err := l.Accept()
				if err != nil {
					return
				}
				server := tls.Server(below, config)
				http.ReadRequest(bufio.NewReader(server))
				io.WriteString(server, c.answer)
				if c.cut {
					below.Close()
				} else {
					server.Close()
				}
			}()
			got := show(Ask(l.Addr().String(), &Request{Method: "GET", Target: "/"}, over))
			if got != c.want {
				t.Errorf("%q, cut = %v: %s, not %s", c.answer, c.cut, got, c.want)
			}
			l.Close()
		}
	})
}
