package main

import (
	"io"
	"net"
	"net/http"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
	"time"
)

// The program, with a database in memory and sessions that last two seconds.
func TestLifetime(t *testing.T) {
	program := filepath.Join(t.TempDir(), "shop")
	if out, err := exec.Command("go", "build", "-o", program, ".").CombinedOutput(); err != nil {
		t.Fatalf("%v: %s", err, out)
	}

	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	address := l.Addr().String()
	l.Close()
	for _, lifetime := range []string{"x", "-1", "12h", "1099511627777", "99999999999999999999"} {
		out, err := exec.Command(program, "-listen="+address, "-lifetime="+lifetime).CombinedOutput()
		if err == nil || !strings.Contains(string(out), "lifetime is not a number of seconds") {
			t.Errorf("with the lifetime %s: %v, %s", lifetime, err, out)
		}
	}

	server := exec.Command(program, "-listen="+address, "-lifetime=2")
	server.Stderr = t.Output()
	if err := server.Start(); err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { server.Process.Kill(); server.Wait() })
	url := "http://" + address
	login := func() *http.Response {
		resp, err := http.Post(url+"/login/alice", "text/plain", strings.NewReader("alice-secret"))
		if err == nil {
			resp.Body.Close()
		}
		return resp
	}
	resp := login()
	for end := time.Now().Add(10 * time.Second); resp == nil; resp = login() {
		if time.Now().After(end) {
			t.Fatal("the program does not answer")
		}
		time.Sleep(20 * time.Millisecond)
	}
	start := time.Now()
	if resp.StatusCode != 200 || len(resp.Cookies()) != 1 {
		t.Fatalf("login: %d, %q", resp.StatusCode, resp.Header)
	}

	// The clock of the login has shown a second that had begun, so the session may be over up to a second
	// before two seconds have passed.
	accepted, refused := 0, 0
	for refused < 3 {
		req, _ := http.NewRequest("GET", url+"/orders/k", nil)
		req.AddCookie(resp.Cookies()[0])
		asked := time.Since(start)
		answer, err := http.DefaultClient.Do(req)
		if err != nil {
			t.Fatal(err)
		}
		io.Copy(io.Discard, answer.Body)
		answer.Body.Close()
		switch {
		case answer.StatusCode == 404 && refused == 0 && asked < 2*time.Second:
			accepted++
		case answer.StatusCode == 403 && time.Since(start) > 900*time.Millisecond:
			refused++
		default:
			t.Fatalf("after %v: %d, when %d requests had been accepted and %d refused", asked,
				answer.StatusCode, accepted, refused)
		}
		time.Sleep(100 * time.Millisecond)
	}
	if accepted == 0 {
		t.Error("the session was never good")
	}
}
