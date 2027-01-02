//go:build pgx

package main

import (
	"fmt"
	"io"
	"math/rand/v2"
	"net/http"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/iasakura/wandler/internal/nodes"
	"github.com/iasakura/wandler/secret"
)

// This test runs two processes on one real PostgreSQL, which WANDLER_PG_DSN names. Users log in, read and log out, each
// at another node than before, while the processes are killed and lose their connections to the database, and check what
// Wandler/Examples/DocsDbNodes.lean promises them. The test makes a table of its own and drops it at the end:
//
//	WANDLER_PG_DSN=postgres://localhost/postgres go test -tags pgx ./cmd/docsdb
func TestPostgres(t *testing.T) {
	db := nodes.Open(t)
	const users = 3
	const plan = "The plan is secret.\n"
	put := func(table, key, value string) {
		if _, err := db.Exec("INSERT INTO "+db.Table+" VALUES ($1, $2, $3)", []byte(table), []byte(key), []byte(value)); err != nil {
			t.Fatal(err)
		}
	}
	put("contents", "plan", plan)
	for u := range users {
		put("passwords", fmt.Sprint("user-", u), secret.Hash(fmt.Sprint("secret-", u)))
		put("readers/plan", fmt.Sprint("user-", u), "")
	}
	both := db.Two(t)
	stop := make(chan bool)
	var trouble, clients sync.WaitGroup
	trouble.Go(func() { db.Trouble(both, stop) })
	for u := range users {
		clients.Go(func() {
			name, password := fmt.Sprint("user-", u), fmt.Sprint("secret-", u)
			for i := range 8 {
				here, there := both[i%2], both[1-i%2]
				// Only a few, as after account.MaxFailures of them the right password is of no use either. One that got no
				// answer may have been counted.
				if i < 3 {
					if status, token := until(t, here, there, "POST", "/login/"+name, "", "not-"+password); status != 403 || token != "" {
						t.Errorf("login with a wrong password: %d %q", status, token)
					}
				}
				// two sessions, as a login that got no answer may leave another
				_, one := until(t, here, there, "POST", "/login/"+name, "", password)
				_, other := until(t, there, here, "POST", "/login/"+name, "", password)
				for _, token := range []string{one, other} {
					if status, answer := until(t, there, here, "GET", "/docs/plan", token, ""); status != 200 || answer != plan {
						t.Errorf("read after the login: %d %q", status, answer)
					}
				}
				// A logout that is sent again may find that it was done.
				status, _ := until(t, there, here, "POST", "/logout", one, "")
				if status != 200 && status != 403 {
					t.Errorf("logout: %d", status)
				}
				if status, answer := until(t, here, there, "GET", "/docs/plan", one, ""); status != 403 {
					t.Errorf("read after the logout: %d %q", status, answer)
				}
				if status, _ := until(t, here, there, "GET", "/docs/plan", other, ""); status != 200 {
					t.Errorf("the other session: %d", status)
				}
				until(t, here, there, "POST", "/logout-all", other, "")
				if status, answer := until(t, there, here, "GET", "/docs/plan", other, ""); status != 403 {
					t.Errorf("read after the logout from all sessions: %d %q", status, answer)
				}
			}
		})
	}
	clients.Wait()
	close(stop)
	trouble.Wait()
	if starts := both[0].Starts() + both[1].Starts(); starts < 3 {
		t.Errorf("too little happened: %d starts of the nodes", starts)
	}
	// Who reads the table finds no password and no token.
	var found int
	if err := db.QueryRow("SELECT count(*) FROM " + db.Table +
		" WHERE tab = 'sessions' AND length(k) <> 64 OR position('secret-'::bytea in v) > 0").Scan(&found); err != nil || found != 0 {
		t.Errorf("%d rows have a password or a token, %v", found, err)
	}
}

var client = &http.Client{Timeout: 20 * time.Second, Transport: &http.Transport{DisableKeepAlives: true}}

// until sends a request to the two nodes in turn, until one gives an answer other than 503. It returns the body of the
// answer, or for a login the token.
func until(t *testing.T, first, second *nodes.Node, method, path, token, body string) (int, string) {
	t.Helper()
	both := []*nodes.Node{first, second}
	end := time.Now().Add(60 * time.Second)
	for i := 0; time.Now().Before(end); i++ {
		r, err := http.NewRequest(method, "http://"+both[i%2].Address()+path, strings.NewReader(body))
		if err != nil {
			t.Error(err)
			return 0, ""
		}
		if token != "" {
			r.Header.Set("Authorization", "Bearer "+token)
		}
		if response, err := client.Do(r); err == nil {
			answer, err := io.ReadAll(response.Body)
			response.Body.Close()
			if err == nil && response.StatusCode != 503 {
				if strings.HasPrefix(path, "/login/") {
					for _, cookie := range response.Cookies() {
						return response.StatusCode, cookie.Value
					}
					return response.StatusCode, ""
				}
				return response.StatusCode, string(answer)
			}
		}
		time.Sleep(rand.N(20 * time.Millisecond))
	}
	t.Errorf("%s %s: no answer", method, path)
	return 0, ""
}
