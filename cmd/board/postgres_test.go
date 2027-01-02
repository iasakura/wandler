//go:build pgx

package main

import (
	"fmt"
	"io"
	"math/rand/v2"
	"net/http"
	"net/url"
	"regexp"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/iasakura/wandler/internal/nodes"
)

// This test runs two processes on one real PostgreSQL, which WANDLER_PG_DSN names. Users write posts, delete some of them,
// and read, each at another node than before, while the processes are killed and lose their connections to the database, and
// check what Wandler/Examples/BoardGuarantees.lean promises them. The test makes a table of its own and drops it at the end:
//
//	WANDLER_PG_DSN=postgres://localhost/postgres go test -tags pgx ./cmd/board
func TestPostgres(t *testing.T) {
	db := nodes.Open(t)
	both := db.Two(t)
	const users, posts = 3, 45
	tokens := make([]string, users)
	for u := range users {
		form := url.Values{"name": {fmt.Sprint("user-", u)}, "password": {fmt.Sprint("secret-", u)}}
		until(t, both, "/register", "", "", form)
		if _, _, tokens[u] = until(t, both, "/login", "", "", form); tokens[u] == "" {
			t.Fatal("the login gives no token")
		}
	}
	stop := make(chan bool)
	var trouble, clients sync.WaitGroup
	trouble.Go(func() { db.Trouble(both, stop) })
	for u := range users {
		clients.Go(func() {
			me, token := fmt.Sprint("user-", u), tokens[u]
			other := tokens[(u+1)%users]
			for i := range posts {
				here := []*nodes.Node{both[i%2], both[1-i%2]}
				there := []*nodes.Node{here[1], here[0]}
				// until sends the form again if it got no answer, so the post may be there more than once.
				text := fmt.Sprintf("<b>%d & %d</b>", u, i)
				if status, _, _ := until(t, here, "/posts", token, "", url.Values{"text": {text}}); status != 303 {
					t.Errorf("post: %d", status)
				}
				mine := postsWith(t, there, text)
				if len(mine) == 0 {
					t.Errorf("%q is not there after it was posted", text)
				}
				for number, author := range mine {
					if author != me {
						t.Errorf("%q is by %s, not by %s", text, author, me)
					}
					deletion := "/posts/" + number + "/delete"
					if status, _, _ := until(t, here, deletion, other, "", url.Values{}); status != 403 {
						t.Errorf("another user deletes the post: %d", status)
					}
					if status, _, _ := until(t, there, deletion, token, "cross-site", url.Values{}); status != 403 {
						t.Errorf("another site deletes the post: %d", status)
					}
				}
				if still := postsWith(t, here, text); len(still) < len(mine) {
					t.Errorf("%q: %d posts, and %d before", text, len(still), len(mine))
				}
				if i%3 != 0 {
					continue
				}
				for number := range mine {
					// A deletion that is sent again may find that it was done.
					if status, _, _ := until(t, here, "/posts/"+number+"/delete", token, "", url.Values{}); status != 303 && status != 404 {
						t.Errorf("delete: %d", status)
					}
				}
				for number := range postsWith(t, there, text) {
					if _, deleted := mine[number]; deleted {
						t.Errorf("the post %s is there after it was deleted", number)
					}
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
	for u := range users {
		for i := range posts {
			if got := postsWith(t, both, fmt.Sprintf("<b>%d & %d</b>", u, i)); i%3 != 0 && len(got) == 0 {
				t.Errorf("the post %d of user-%d is gone", i, u)
			}
		}
	}
}

var (
	article = regexp.MustCompile(`(?s)<article id="post-(\d+)"><h2>([^<]*)</h2><p class="time">[^<]*</p><p class="text">([^<]*)</p>`)
	older   = regexp.MustCompile(`<a href="(/\?before=\d+)">Older posts</a>`)
)

// postsWith reads the whole list, each page from another node than the one before. It returns the numbers and the authors
// of the posts with this text.
func postsWith(t *testing.T, both []*nodes.Node, text string) map[string]string {
	t.Helper()
	written := strings.NewReplacer("&", "&amp;", "<", "&lt;", ">", "&gt;").Replace(text)
	found := map[string]string{}
	path := "/"
	for i := 0; ; i++ {
		status, page, _ := until(t, []*nodes.Node{both[i%2], both[1-i%2]}, path, "", "", nil)
		if status != 200 {
			t.Errorf("GET %s: %d", path, status)
			return found
		}
		for _, post := range article.FindAllStringSubmatch(page, -1) {
			if post[3] == written {
				found[post[1]] = post[2]
			}
		}
		next := older.FindStringSubmatch(page)
		if next == nil {
			return found
		}
		path = next[1]
	}
}

var client = &http.Client{
	Timeout:       20 * time.Second,
	Transport:     &http.Transport{DisableKeepAlives: true},
	CheckRedirect: func(*http.Request, []*http.Request) error { return http.ErrUseLastResponse },
}

// until sends a request to the nodes in turn, until one gives an answer other than 503: a form, or a GET if form is nil. It
// returns the status, the body of the answer and the token that it sets. site is the field Sec-Fetch-Site, if it is not "".
func until(t *testing.T, both []*nodes.Node, path, token, site string, form url.Values) (int, string, string) {
	t.Helper()
	method := "POST"
	if form == nil {
		method = "GET"
	}
	end := time.Now().Add(60 * time.Second)
	for i := 0; time.Now().Before(end); i++ {
		r, err := http.NewRequest(method, "http://"+both[i%len(both)].Address()+path, strings.NewReader(form.Encode()))
		if err != nil {
			t.Error(err)
			return 0, "", ""
		}
		r.Header.Set("Content-Type", "application/x-www-form-urlencoded")
		if token != "" {
			r.AddCookie(&http.Cookie{Name: "token", Value: token})
		}
		if site != "" {
			r.Header.Set("Sec-Fetch-Site", site)
		}
		if response, err := client.Do(r); err == nil {
			answer, err := io.ReadAll(response.Body)
			response.Body.Close()
			if err == nil && response.StatusCode != 503 {
				issued := ""
				for _, cookie := range response.Cookies() {
					issued = cookie.Value
				}
				return response.StatusCode, string(answer), issued
			}
		}
		time.Sleep(rand.N(20 * time.Millisecond))
	}
	t.Errorf("%s %s: no answer", method, path)
	return 0, "", ""
}
