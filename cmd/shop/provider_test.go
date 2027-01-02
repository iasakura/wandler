package main

import (
	"io"
	"net"
	"net/http"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"github.com/iasakura/wandler/internal/testcert"
)

// build compiles the command in this directory.
func build(t *testing.T, directory string) string {
	t.Helper()
	program := filepath.Join(t.TempDir(), "program")
	if out, err := exec.Command("go", "build", "-o", program, directory).CombinedOutput(); err != nil {
		t.Fatalf("%v: %s", err, out)
	}
	return program
}

// The program asks cmd/provider over HTTPS with the key from the environment. Without the right key the provider
// charges nothing, and the order waits.
func TestProviderOverHTTPS(t *testing.T) {
	dir := t.TempDir()
	authority := testcert.NewAuthority(t)
	roots, certificate, key := filepath.Join(dir, "roots.pem"), filepath.Join(dir, "certificate.pem"), filepath.Join(dir, "key.pem")
	if err := os.WriteFile(roots, authority.PEM(), 0o600); err != nil {
		t.Fatal(err)
	}
	authority.Write(certificate, key, "127.0.0.1")
	free := func() string {
		l, err := net.Listen("tcp", "127.0.0.1:0")
		if err != nil {
			t.Fatal(err)
		}
		defer l.Close()
		return l.Addr().String()
	}
	run := func(environment []string, program string, arguments ...string) {
		c := exec.Command(program, arguments...)
		c.Env = append(os.Environ(), environment...)
		c.Stderr = t.Output()
		if err := c.Start(); err != nil {
			t.Fatal(err)
		}
		t.Cleanup(func() { c.Process.Kill(); c.Wait() })
	}
	provider := free()
	run(nil, build(t, "../provider"), "-listen="+provider, "-key=s3cret", "-certificate="+certificate, "-private-key="+key)
	program := build(t, ".")
	for _, c := range []struct{ key, answer string }{{"s3cret", "paid\n"}, {"wrong", "pending\n"}} {
		address := free()
		run([]string{"PROVIDER_KEY=" + c.key, "SSL_CERT_FILE=" + roots}, program,
			"-listen="+address, "-provider="+provider, "-provider-scheme=https")
		ask := func(method, path, token, body string) *http.Response {
			for range 200 {
				r, err := http.NewRequest(method, "http://"+address+path, strings.NewReader(body))
				if err != nil {
					t.Fatal(err)
				}
				r.Header.Set("Cookie", "token="+token)
				if resp, err := http.DefaultClient.Do(r); err == nil {
					t.Cleanup(func() { resp.Body.Close() })
					return resp
				}
				time.Sleep(20 * time.Millisecond)
			}
			t.Fatalf("%s does not answer", address)
			return nil
		}
		token := ""
		for _, cookie := range ask("POST", "/login/alice", "", "alice-secret").Cookies() {
			token = cookie.Value
		}
		if got, err := io.ReadAll(ask("PUT", "/orders/k1", token, "100").Body); err != nil || string(got) != c.answer {
			t.Errorf("with the key %q: %q, not %q", c.key, got, c.answer)
		}
	}
}

// The program does not start with a scheme that it does not know, or a key that it cannot send.
func TestProviderSettings(t *testing.T) {
	program := build(t, ".")
	for _, c := range []struct{ argument, message string }{
		{"-provider-scheme=ftp", "provider-scheme is neither http nor https"},
		{"-provider-key=s3cret\n", "provider-key: it has a space, a line break"},
	} {
		out, err := exec.Command(program, "-listen=127.0.0.1:0", c.argument).CombinedOutput()
		if err == nil || !strings.Contains(string(out), c.message) {
			t.Errorf("%q: %v, %s", c.argument, err, out)
		}
	}
}
