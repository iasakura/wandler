package main

import (
	"io"
	"net"
	"net/http"
	"os/exec"
	"path/filepath"
	"strings"
	"syscall"
	"testing"
	"time"
)

// The program, with a database in memory, settles an order when the provider is there again, and ends when it is told
// to, although another order waits.
func TestJobs(t *testing.T) {
	program := filepath.Join(t.TempDir(), "shop")
	if out, err := exec.Command("go", "build", "-o", program, ".").CombinedOutput(); err != nil {
		t.Fatalf("%v: %s", err, out)
	}
	free := func() string {
		l, err := net.Listen("tcp", "127.0.0.1:0")
		if err != nil {
			t.Fatal(err)
		}
		defer l.Close()
		return l.Addr().String()
	}
	address, provider := free(), free()
	for argument, want := range map[string]string{
		"-asking=x": "asking is not a number of orders", "-asking=1001": "asking is not a number of orders",
		"-interval=10": "interval", "-interval=0s": "more than 0", "-interval=-1s": "more than 0",
	} {
		out, err := exec.Command(program, "-listen="+address, argument).CombinedOutput()
		if err == nil || !strings.Contains(string(out), want) {
			t.Errorf("with %s: %v, %s", argument, err, out)
		}
	}

	server := exec.Command(program, "-listen="+address, "-provider="+provider, "-interval=50ms")
	server.Stderr = t.Output()
	if err := server.Start(); err != nil {
		t.Fatal(err)
	}
	ended := make(chan error, 1)
	go func() { ended <- server.Wait() }()
	t.Cleanup(func() { server.Process.Kill() })
	token := ""
	send := func(method, path, body string) string {
		req, err := http.NewRequest(method, "http://"+address+path, strings.NewReader(body))
		if err != nil {
			t.Fatal(err)
		}
		req.AddCookie(&http.Cookie{Name: "token", Value: token})
		resp, err := http.DefaultClient.Do(req)
		if err != nil {
			return ""
		}
		defer resp.Body.Close()
		for _, c := range resp.Cookies() {
			token = c.Value
		}
		answer, _ := io.ReadAll(resp.Body)
		return string(answer)
	}
	await := func(what string, done func() bool) {
		t.Helper()
		for end := time.Now().Add(10 * time.Second); !done(); time.Sleep(20 * time.Millisecond) {
			if time.Now().After(end) {
				t.Fatalf("waited too long for %s", what)
			}
		}
	}
	await("the program", func() bool { return send("POST", "/login/alice", "alice-secret") == "Logged in\n" })
	for _, key := range []string{"k1", "k2"} {
		if got := send("PUT", "/orders/"+key, "5"); got != "pending\n" {
			t.Errorf("without a provider: %q", got)
		}
	}

	l, err := net.Listen("tcp", provider)
	if err != nil {
		t.Fatal(err)
	}
	defer l.Close()
	go http.Serve(l, http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		if r.Method == "PUT" && r.URL.Path == "/charges/north/k1" && r.Header.Get("Authorization") == "Bearer demo" {
			io.WriteString(w, `{"state":"paid"}`)
		} else {
			w.WriteHeader(503)
		}
	}))
	await("the outcome", func() bool { return send("GET", "/orders/k1", "") == "paid 5\n" })
	if got := send("GET", "/orders/k2", ""); got != "placed 5\n" {
		t.Errorf("the order that the provider does not answer is %q", got)
	}
	http.DefaultClient.CloseIdleConnections()
	server.Process.Signal(syscall.SIGTERM)
	select {
	case err := <-ended:
		if err != nil {
			t.Errorf("the program ended with %v", err)
		}
	case <-time.After(10 * time.Second):
		t.Error("the program does not end")
	}
}
