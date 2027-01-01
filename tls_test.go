package wandler_test

import (
	"crypto/tls"
	"io"
	"net"
	"net/http"
	"path/filepath"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/internal/testcert"
	"github.com/iasakura/wandler/tcp"
)

// A tlsServer is ServeAll on a listener for clients that speak TLS.
type tlsServer struct {
	url      string
	listener uint64
	returned chan struct{} // closed when ServeAll has returned
	config   *tls.Config   // for its clients
}

func serveTLS(t *testing.T, h wandler.HandlerFunc) *tlsServer {
	t.Helper()
	authority := testcert.NewAuthority(t)
	certificate, key := filepath.Join(t.TempDir(), "certificate.pem"), filepath.Join(t.TempDir(), "key.pem")
	authority.Write(certificate, key, "127.0.0.1")
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	number, ok := tcp.AddTLSListener(l, certificate, key)
	if !ok {
		t.Fatal("AddTLSListener failed")
	}
	s := &tlsServer{"https://" + l.Addr().String(), number, make(chan struct{}),
		&tls.Config{RootCAs: authority.Roots()}}
	go func() {
		defer close(s.returned)
		wandler.ServeAll(number, h, wandler.Config{})
	}()
	t.Cleanup(func() { tcp.CloseListener(number) })
	return s
}

// client is a client of the standard library. It chooses the version of HTTP with ALPN, as it would for
// any server.
func (s *tlsServer) client(t *testing.T, http2 bool) *http.Client {
	var protocols http.Protocols
	protocols.SetHTTP1(true)
	protocols.SetHTTP2(http2)
	transport := &http.Transport{TLSClientConfig: s.config.Clone(), Protocols: &protocols}
	t.Cleanup(transport.CloseIdleConnections)
	return &http.Client{Transport: transport, Timeout: 20 * time.Second}
}

// The clients of the standard library speak HTTP/1.1 and HTTP/2 inside TLS with the same server, one
// request after the other and many at once, with bodies that are larger than a record of TLS, the windows
// of HTTP/2 and the buffers of the operating system.
func TestTLS(t *testing.T) {
	s := serveTLS(t, func(w *wandler.ResponseWriter, r *wandler.Request) {
		w.AddHeader("X-Proto", r.Proto)
		w.Write(r.Method + " " + r.Target + " " + r.Body)
	})
	for _, test := range []struct {
		name, proto, alpn string
		http2             bool
	}{
		{"HTTP1", "HTTP/1.1", "", false}, // a client that speaks HTTP/1.1 only says nothing
		{"HTTP2", "HTTP/2.0", "h2", true},
	} {
		t.Run(test.name, func(t *testing.T) {
			client := s.client(t, test.http2)
			ask := func(path string, size int) {
				body := strings.Repeat("x", size)
				response, err := client.Post(s.url+path, "text/plain", strings.NewReader(body))
				if err != nil {
					t.Error(err)
					return
				}
				defer response.Body.Close()
				got, err := io.ReadAll(response.Body)
				if string(got) != "POST "+path+" "+body || err != nil {
					t.Errorf("%s: %d bytes for %d, %v", path, len(got), size, err)
				}
				if response.Proto != test.proto || response.Header.Get("X-Proto") != test.proto ||
					response.TLS.NegotiatedProtocol != test.alpn {
					t.Errorf("%s: %s, for the handler %s, by ALPN %s", path, response.Proto,
						response.Header.Get("X-Proto"), response.TLS.NegotiatedProtocol)
				}
			}
			for _, size := range []int{0, 1, 16_383, 16_384, 65_536, 1_000_000} {
				ask("/one", size)
			}
			var all sync.WaitGroup
			for i := range 20 {
				all.Go(func() { ask("/many", i*20_000) })
			}
			all.Wait()
		})
	}
}

// A server that stops answers the request that has begun, and returns while clients have idle connections
// and while one has not done its handshake.
func TestTLSStop(t *testing.T) {
	for _, http2 := range []bool{false, true} {
		begun, finish := make(chan struct{}), make(chan struct{})
		s := serveTLS(t, func(w *wandler.ResponseWriter, r *wandler.Request) {
			if r.Target == "/slow" {
				close(begun)
				<-finish
			}
			w.Write("answer")
		})
		idle, busy := s.client(t, http2), s.client(t, http2)
		response, err := idle.Get(s.url)
		if got := bodyOf(t, response, err); got != "answer" {
			t.Errorf("got %q", got)
		}
		silent, err := net.Dial("tcp", strings.TrimPrefix(s.url, "https://"))
		if err != nil {
			t.Fatal(err)
		}
		defer silent.Close()
		answered := make(chan string)
		go func() {
			response, err := busy.Get(s.url + "/slow")
			if err != nil {
				answered <- err.Error()
				return
			}
			defer response.Body.Close()
			body, _ := io.ReadAll(response.Body)
			answered <- string(body)
		}()
		<-begun
		tcp.CloseListener(s.listener)
		close(finish)
		if got := <-answered; got != "answer" {
			t.Errorf("the client received %q", got)
		}
		busy.CloseIdleConnections()
		select {
		case <-s.returned:
		case <-time.After(20 * time.Second):
			t.Error("ServeAll did not return")
		}
	}
}
