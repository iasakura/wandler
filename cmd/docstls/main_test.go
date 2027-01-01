package main

import (
	"crypto/tls"
	"fmt"
	"io"
	"net"
	"net/http"
	"path/filepath"
	"strings"
	"testing"

	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/examples/docs"
	"github.com/iasakura/wandler/internal/testcert"
	"github.com/iasakura/wandler/tcp"
)

// TestBothVersions logs in and reads the document with the client of net/http, inside TLS, once with
// HTTP/1.1 and once with HTTP/2.
func TestBothVersions(t *testing.T) {
	authority := testcert.NewAuthority(t)
	dir := t.TempDir()
	certificate, key := filepath.Join(dir, "certificate.pem"), filepath.Join(dir, "key.pem")
	authority.Write(certificate, key, "127.0.0.1")
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	number, ok := tcp.AddTLSListener(l, certificate, key)
	if !ok {
		t.Fatal("cannot use the certificate")
	}
	defer tcp.CloseListener(number)
	passwords := map[string]string{"alice": "a-secret"}
	contents := map[string]string{"plan": "The plan is secret.\n"}
	readers := map[docs.Access]bool{{Doc: "plan", User: "alice"}: true}
	go wandler.ServeAll(number, docs.New(newToken, passwords, contents, readers), wandler.Config{})

	for _, major := range []int{1, 2} {
		t.Run(fmt.Sprintf("HTTP%d", major), func(t *testing.T) {
			var protocols http.Protocols
			protocols.SetHTTP1(major == 1)
			protocols.SetHTTP2(major == 2)
			transport := &http.Transport{
				TLSClientConfig: &tls.Config{RootCAs: authority.Roots()},
				Protocols:       &protocols,
			}
			defer transport.CloseIdleConnections()
			client := &http.Client{Transport: transport}

			url := "https://" + l.Addr().String()
			login, err := client.Post(url+"/login/alice", "text/plain", strings.NewReader("a-secret"))
			if err != nil {
				t.Fatal(err)
			}
			login.Body.Close()
			if login.StatusCode != 200 || len(login.Cookies()) != 1 || login.ProtoMajor != major {
				t.Fatalf("the login: %s %s, %v", login.Proto, login.Status, login.Cookies())
			}
			for _, test := range []struct {
				cookie *http.Cookie
				status int
				body   string
			}{
				{login.Cookies()[0], 200, "The plan is secret.\n"},
				{&http.Cookie{Name: "token", Value: "guess"}, 403, "Forbidden\n"},
			} {
				req, _ := http.NewRequest("GET", url+"/docs/plan", nil)
				req.AddCookie(test.cookie)
				resp, err := client.Do(req)
				if err != nil {
					t.Fatal(err)
				}
				body, err := io.ReadAll(resp.Body)
				resp.Body.Close()
				if err != nil || resp.StatusCode != test.status || string(body) != test.body {
					t.Errorf("token %s: %s, %q, %v", test.cookie.Value, resp.Status, body, err)
				}
			}
		})
	}
}

func TestHex(t *testing.T) {
	for _, n := range []uint64{0, 1, 0xf, 0x10, 0x0123456789abcdef, 1<<64 - 1, random()} {
		if got, want := hex(n), fmt.Sprintf("%016x", n); got != want {
			t.Errorf("hex(%d) = %s, not %s", n, got, want)
		}
	}
	if a, b := newToken(), newToken(); a == b || len(a) != 32 {
		t.Errorf("tokens %q, %q", a, b)
	}
}
