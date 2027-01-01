package main

import (
	"crypto/tls"
	"fmt"
	"io"
	"log"
	"net"
	"net/http"
	"net/http/httptest"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/internal/testcert"
	"github.com/iasakura/wandler/tcp"
)

// checker is an HTTP server that accepts some credentials. It sends what it is asked to asked.
// If certificate is not nil, it is an HTTPS server with this certificate, which also speaks HTTP/2.
func checker(t *testing.T, certificate *tls.Certificate) (address string, asked chan string) {
	asked = make(chan string, 100)
	s := httptest.NewUnstartedServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		credentials := r.Header.Get("Authorization")
		asked <- r.Method + " " + r.URL.Path + " " + credentials
		switch credentials {
		case "Bearer let-me-in":
			io.WriteString(w, "welcome")
		case "Bearer elsewhere":
			http.Redirect(w, r, "/login", http.StatusFound)
		case "Bearer broken":
			w.Header().Set("Content-Length", "100") // the server closes the connection after 3 bytes
			io.WriteString(w, "abc")
		default:
			w.WriteHeader(http.StatusForbidden)
		}
	}))
	s.Config.ErrorLog = log.New(io.Discard, "", 0) // failed handshakes
	if certificate != nil {
		s.TLS = &tls.Config{Certificates: []tls.Certificate{*certificate}}
		s.EnableHTTP2 = true
		s.StartTLS()
	} else {
		s.Start()
	}
	t.Cleanup(s.Close)
	return s.Listener.Addr().String(), asked
}

func serve(t *testing.T, g *guard) (url string) {
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	go wandler.Serve(tcp.AddListener(l), g, wandler.Config{})
	return "http://" + l.Addr().String()
}

func get(t *testing.T, url string, credentials ...string) (status int, body string) {
	t.Helper()
	r, err := http.NewRequest("GET", url, nil)
	if err != nil {
		t.Fatal(err)
	}
	r.Header["Authorization"] = credentials
	resp, err := http.DefaultClient.Do(r)
	if err != nil {
		t.Fatal(err)
	}
	defer resp.Body.Close()
	got, err := io.ReadAll(resp.Body)
	if err != nil {
		t.Fatal(err)
	}
	return resp.StatusCode, string(got)
}

func TestGuard(t *testing.T) {
	address, asked := checker(t, nil)
	url := serve(t, &guard{checker: address, content: "the plan"})
	for _, c := range []struct {
		credentials string
		status      int
		body        string
	}{
		{"Bearer let-me-in", 200, "the plan"},
		{"Bearer guess", 403, "Forbidden\n"},
		{"Bearer elsewhere", 403, "Forbidden\n"},
		{"Bearer broken", 502, "Bad Gateway\n"},
		{"Bearer let-me-in", 200, "the plan"},
	} {
		if status, body := get(t, url, c.credentials); status != c.status || body != c.body {
			t.Errorf("%q: %d %q, not %d %q", c.credentials, status, body, c.status, c.body)
		}
		if question := <-asked; question != "GET /check "+c.credentials {
			t.Errorf("the checker got %q for %q", question, c.credentials)
		}
	}
	for _, credentials := range [][]string{nil, {"Bearer let-me-in", "Bearer let-me-in"}} {
		if status, body := get(t, url, credentials...); status != 401 || body != "Unauthorized\n" {
			t.Errorf("%q: %d %q, not 401", credentials, status, body)
		}
	}
	if len(asked) != 0 {
		t.Errorf("the checker got %q for a request without credentials", <-asked)
	}
}

// With no checker at all, nobody gets the document.
func TestNoChecker(t *testing.T) {
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	nobody := l.Addr().String()
	l.Close()
	url := serve(t, &guard{checker: nobody, content: "the plan"})
	if status, body := get(t, url, "Bearer let-me-in"); status != 502 || body != "Bad Gateway\n" {
		t.Errorf("%d %q, not 502", status, body)
	}
}

// TestMain lets run start this program again as a process that is guard.
func TestMain(m *testing.M) {
	if os.Getenv("GUARD_MAIN") != "" {
		main()
		return
	}
	os.Exit(m.Run())
}

// runs counts the calls of run. starting is locked while one of them has a listener or starts a process:
// a process that starts has the open files of this one for a moment, and would keep the listener open.
var (
	runs     int
	starting sync.Mutex
)

// freeAddress returns an address at which nobody listens. It is at a loopback address that only this call
// of this process uses, so nobody else takes the port before guard does. Where the computer has one
// loopback address only, that can happen. The caller has locked starting.
func freeAddress(t *testing.T) string {
	t.Helper()
	runs++
	pid := os.Getpid()
	l, err := net.Listen("tcp", fmt.Sprintf("127.%d.%d.%d:0", 1+pid/256%254, pid%256, 1+runs%254))
	if err != nil {
		l, err = net.Listen("tcp", "127.0.0.1:0")
	}
	if err != nil {
		t.Fatal(err)
	}
	defer l.Close()
	return l.Addr().String()
}

// run starts guard as a process of its own with these arguments, and roots as the authorities that it
// trusts. It returns where guard listens when it does.
func run(t *testing.T, roots string, arguments ...string) (url string) {
	t.Helper()
	starting.Lock()
	defer starting.Unlock()
	address := freeAddress(t)
	c := exec.Command(os.Args[0], append(arguments, "-listen="+address)...)
	c.Env = append(os.Environ(), "GUARD_MAIN=1", "SSL_CERT_FILE="+roots)
	var output strings.Builder
	c.Stderr = &output
	if err := c.Start(); err != nil { // returns when the new process has closed the files of this one
		t.Fatal(err)
	}
	t.Cleanup(func() {
		c.Process.Kill()
		c.Wait()
		if t.Failed() {
			t.Logf("guard wrote: %s", output.String())
		}
	})
	for range 1000 {
		if conn, err := net.Dial("tcp", address); err == nil {
			conn.Close()
			return "http://" + address
		}
		time.Sleep(10 * time.Millisecond)
	}
	t.Fatal("guard does not listen")
	return ""
}

// The whole program with its settings asks over HTTPS, and only a server whose certificate it trusts. It
// never falls back to HTTP.
func TestSettings(t *testing.T) {
	dir := t.TempDir()
	authority := testcert.NewAuthority(t)
	roots := filepath.Join(dir, "roots.pem")
	if err := os.WriteFile(roots, authority.PEM(), 0o600); err != nil {
		t.Fatal(err)
	}
	certificate := func(a *testcert.Authority, host string) *tls.Certificate {
		certificateFile, keyFile := filepath.Join(dir, "certificate.pem"), filepath.Join(dir, "key.pem")
		a.Write(certificateFile, keyFile, host)
		pair, err := tls.LoadX509KeyPair(certificateFile, keyFile)
		if err != nil {
			t.Fatal(err)
		}
		return &pair
	}
	for _, c := range []struct {
		name        string
		certificate *tls.Certificate
		scheme      string
		status      int
	}{
		{"HTTPS", certificate(authority, "127.0.0.1"), "https", 200},
		{"certificate for another host", certificate(authority, "example.com"), "https", 502},
		{"certificate from another authority", certificate(testcert.NewAuthority(t), "127.0.0.1"), "https", 502},
		{"HTTPS, but the checker speaks HTTP", nil, "https", 502},
		{"HTTP", nil, "http", 200},
		{"HTTP by default", nil, "", 200},
	} {
		t.Run(c.name, func(t *testing.T) {
			t.Parallel()
			address, asked := checker(t, c.certificate)
			url := run(t, roots, "-checker="+address, "-checker-scheme="+c.scheme)
			if status, body := get(t, url, "Bearer let-me-in"); status != c.status {
				t.Errorf("%d %q, not %d", status, body, c.status)
			}
			if c.status == 200 {
				if status, body := get(t, url, "Bearer guess"); status != 403 {
					t.Errorf("%d %q, not 403", status, body)
				}
			} else if len(asked) != 0 {
				t.Errorf("the checker got %q", <-asked)
			}
		})
	}
}

// A scheme that guard does not know ends it, so a mistake in the setting does not lead to HTTP.
func TestUnknownScheme(t *testing.T) {
	c := exec.Command(os.Args[0], "-checker-scheme=HTTPS", "-listen=127.0.0.1:0")
	c.Env = append(os.Environ(), "GUARD_MAIN=1")
	output, err := c.CombinedOutput()
	if err == nil || !strings.Contains(string(output), "neither http nor https") {
		t.Errorf("%v: %s", err, output)
	}
}
