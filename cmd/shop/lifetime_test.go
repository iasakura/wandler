package main

import (
	"fmt"
	"io"
	"math/rand/v2"
	"net"
	"net/http"
	"os/exec"
	"path/filepath"
	"strconv"
	"strings"
	"testing"
	"time"
)

// The program, with a database in memory and sessions that last three seconds. The computer's clock may
// be set while the test runs. So the test looks at the times that the responses show, and not at its own
// clock: a session is good while they are less than three seconds after that of the login, and once it was
// refused it stays so, whatever they are then.
func TestLifetime(t *testing.T) {
	const lifetime = 3
	program := filepath.Join(t.TempDir(), "shop")
	if out, err := exec.Command("go", "build", "-o", program, ".").CombinedOutput(); err != nil {
		t.Fatalf("%v: %s", err, out)
	}
	for _, lifetime := range []string{"x", "-1", "12h", "1099511627777", "99999999999999999999"} {
		out, err := exec.Command(program, "-listen=127.0.0.1:0", "-lifetime="+lifetime).CombinedOutput()
		if err == nil || !strings.Contains(string(out), "lifetime is not a number of seconds") {
			t.Errorf("with the lifetime %s: %v, %s", lifetime, err, out)
		}
	}

	url := "http://" + startAlone(t, program, fmt.Sprint("-lifetime=", lifetime))
	// send returns the response and the time that it shows.
	send := func(req *http.Request) (*http.Response, int64) {
		t.Helper()
		resp, err := http.DefaultClient.Do(req)
		if err != nil {
			t.Fatal(err)
		}
		io.Copy(io.Discard, resp.Body)
		resp.Body.Close()
		shown, err := strconv.ParseInt(resp.Header.Get("Shop-Time"), 10, 64)
		if err != nil {
			t.Fatalf("the response has the time %q", resp.Header.Get("Shop-Time"))
		}
		return resp, shown
	}
	// If the test or the clock does not get on evenly, a session may be over before the first request.
	for accepted, attempt := 0, 1; accepted == 0; attempt++ {
		if attempt > 5 {
			t.Fatal("no session was good")
		}
		login, _ := http.NewRequest("POST", url+"/login/alice", strings.NewReader("alice-secret"))
		resp, start := send(login)
		if resp.StatusCode != 200 || len(resp.Cookies()) != 1 {
			t.Fatalf("login: %d, %q", resp.StatusCode, resp.Header)
		}
		cookie := resp.Cookies()[0]
		refused := 0
		for end := time.Now().Add(30 * time.Second); refused < 3; time.Sleep(50 * time.Millisecond) {
			if time.Now().After(end) {
				t.Fatal("the session does not end")
			}
			req, _ := http.NewRequest("GET", url+"/orders/k", nil)
			req.AddCookie(cookie)
			resp, shown := send(req)
			switch {
			case resp.StatusCode == 404 && refused == 0 && shown < start+lifetime:
				accepted++
			case resp.StatusCode == 403 && (refused > 0 || shown >= start+lifetime):
				refused++
			default:
				t.Fatalf("%d at the time %d, after the login at %d; %d requests had been accepted and %d refused",
					resp.StatusCode, shown, start, accepted, refused)
			}
		}
	}
}

// startAlone starts program until the end of the test, and returns the address on which it listens.
// Another program may take the address before this one does. Then this one ends, and is started with
// another.
func startAlone(t *testing.T, program string, arguments ...string) string {
	t.Helper()
	for range 20 {
		address := freeAddress(t)
		server := exec.Command(program, append(arguments, "-listen="+address)...)
		server.Stderr = t.Output()
		if err := server.Start(); err != nil {
			t.Fatal(err)
		}
		ended := make(chan bool)
		go func() {
			server.Wait()
			close(ended)
		}()
		t.Cleanup(func() {
			server.Process.Kill()
			<-ended
		})
		if listens(address, ended) {
			return address
		}
		server.Process.Kill()
	}
	t.Fatal("the program does not listen")
	return ""
}

// listens waits until somebody answers at address, and returns whether the program that closes ended when
// it ends still runs a moment later.
func listens(address string, ended chan bool) bool {
	for range 1000 {
		c, err := net.Dial("tcp", address)
		if err == nil {
			c.Close()
			break
		}
		select {
		case <-ended:
			return false
		case <-time.After(20 * time.Millisecond):
		}
	}
	select {
	case <-ended:
		return false
	case <-time.After(200 * time.Millisecond):
		return true
	}
}

// freeAddress returns an address that nobody listens on. Its port is not one of those that the operating
// system gives to outgoing connections: one of them could take it while the node is down.
func freeAddress(t *testing.T) string {
	t.Helper()
	for range 100 {
		address := fmt.Sprint("127.0.0.1:", 20000+rand.N(10000))
		l, err := net.Listen("tcp", address)
		if err == nil {
			l.Close()
			return address
		}
	}
	t.Fatal("no free port")
	return ""
}
