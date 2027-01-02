package board_test

import (
	"encoding/xml"
	"fmt"
	"io"
	"net"
	"net/http"
	"net/url"
	"strings"
	"sync"
	"testing"

	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/account"
	"github.com/iasakura/wandler/examples/board"
	"github.com/iasakura/wandler/kv"
	"github.com/iasakura/wandler/kv/store"
	"github.com/iasakura/wandler/static"
	"github.com/iasakura/wandler/tcp"
)

const style = "body { margin: 0 }\n"

// start starts a server on a new database and returns its URL.
func start(t *testing.T) string {
	t.Helper()
	kv.Use(store.NewMemory())
	return serve(t)
}

// serve starts a server on the database that package kv uses.
func serve(t *testing.T) string {
	t.Helper()
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	stop := func() {
		t.Error("stop was called")
		select {}
	}
	sheet := static.New("text/css; charset=utf-8", style, 3600)
	handler := board.New(account.New(3600, false, stop), sheet, stop, wandler.NewHealth())
	go wandler.Serve(tcp.AddListener(l), handler, wandler.Config{})
	return "http://" + l.Addr().String()
}

// A browser keeps the cookie of one user, and does not follow a redirection, so that a test sees it.
type browser struct {
	t     *testing.T
	url   string
	token string
	site  string // the field Sec-Fetch-Site of its next requests, if it is not ""
}

func (b *browser) send(method, path string, form url.Values) (int, string, http.Header) {
	b.t.Helper()
	r, err := http.NewRequest(method, b.url+path, strings.NewReader(form.Encode()))
	if err != nil {
		b.t.Fatal(err)
	}
	if method == "POST" {
		r.Header.Set("Content-Type", "application/x-www-form-urlencoded")
		r.Header.Set("Origin", b.url)
	}
	if b.site != "" {
		r.Header.Set("Sec-Fetch-Site", b.site)
	}
	if b.token != "" {
		r.AddCookie(&http.Cookie{Name: "token", Value: b.token})
	}
	client := &http.Client{CheckRedirect: func(*http.Request, []*http.Request) error { return http.ErrUseLastResponse }}
	response, err := client.Do(r)
	if err != nil {
		b.t.Fatal(err)
	}
	defer response.Body.Close()
	body, err := io.ReadAll(response.Body)
	if err != nil {
		b.t.Fatal(err)
	}
	for _, c := range response.Cookies() {
		if c.Name != "token" || !c.HttpOnly || c.SameSite != http.SameSiteStrictMode {
			b.t.Errorf("the cookie %v", c)
		}
		b.token = c.Value
	}
	return response.StatusCode, string(body), response.Header
}

// check sends a request and checks the status of the answer.
func (b *browser) check(method, path string, form url.Values, status int) string {
	b.t.Helper()
	got, body, _ := b.send(method, path, form)
	if got != status {
		b.t.Fatalf("%s %s: %d, not %d: %s", method, path, got, status, body)
	}
	return body
}

// enter registers a user and logs in.
func enter(t *testing.T, url, name string) *browser {
	t.Helper()
	b := &browser{t: t, url: url}
	b.check("POST", "/register", fields("name", name, "password", "secret of "+name), 201)
	b.check("POST", "/login", fields("name", name, "password", "secret of "+name), 303)
	if b.token == "" {
		t.Fatal("the login gives no token")
	}
	return b
}

func fields(namesAndValues ...string) url.Values {
	form := url.Values{}
	for i := 0; i < len(namesAndValues); i += 2 {
		form.Set(namesAndValues[i], namesAndValues[i+1])
	}
	return form
}

// An article is a post as a page shows it.
type article struct {
	ID    string `xml:"id,attr"`
	By    string `xml:"h2"`
	Lines []struct {
		Class string `xml:"class,attr"`
		Text  string `xml:",chardata"`
		Other []struct {
			XMLName xml.Name
		} `xml:",any"`
	} `xml:"p"`
	Form struct {
		Action string `xml:"action,attr"`
	} `xml:"form"`
}

func (a article) text() string { return a.Lines[1].Text }

// read reads a page of the list. older is the link to the next page, or "".
func read(t *testing.T, page string) (articles []article, older string) {
	t.Helper()
	d := xml.NewDecoder(strings.NewReader(page))
	d.Strict = false
	d.AutoClose = xml.HTMLAutoClose
	d.Entity = xml.HTMLEntity
	var html struct {
		Main struct {
			Articles []article `xml:"article"`
			Links    []struct {
				Href string `xml:"href,attr"`
			} `xml:"a"`
		} `xml:"body>main"`
	}
	if err := d.Decode(&html); err != nil {
		t.Fatalf("%v: %s", err, page)
	}
	for _, a := range html.Main.Articles {
		if len(a.Lines) != 2 || a.Lines[0].Class != "time" || a.Lines[1].Class != "text" || len(a.Lines[1].Other) != 0 {
			t.Fatalf("an article with other parts: %+v", a)
		}
	}
	if len(html.Main.Links) > 0 {
		older = html.Main.Links[0].Href
	}
	return html.Main.Articles, older
}

func (b *browser) list() []article {
	b.t.Helper()
	all, older := read(b.t, b.check("GET", "/", nil, 200))
	for older != "" {
		var more []article
		more, older = read(b.t, b.check("GET", older, nil, 200))
		all = append(all, more...)
	}
	return all
}

func TestBoard(t *testing.T) {
	url := start(t)
	guest := &browser{t: t, url: url}
	if got := guest.list(); len(got) != 0 {
		t.Errorf("an empty board has %v", got)
	}
	guest.check("GET", "/login", nil, 200)
	guest.check("GET", "/health", nil, 200)
	guest.check("GET", "/?before=x", nil, 400)
	guest.check("GET", "/?before=10000000000000001", nil, 400)
	guest.check("POST", "/posts", fields("text", "hello"), 403)
	guest.check("POST", "/logout", nil, 303)
	guest.check("POST", "/register", fields("name", "a b", "password", "long enough"), 400)
	guest.check("POST", "/register", fields("name", "alice", "password", "short"), 400)
	guest.check("POST", "/login", fields("name", "alice", "password", "secret of alice"), 403)

	alice, bob := enter(t, url, "alice"), enter(t, url, "bob")
	guest.check("POST", "/register", fields("name", "alice", "password", "another one"), 409)
	alice.check("POST", "/posts", fields("text", "first"), 303)
	bob.check("POST", "/posts", fields("text", "second"), 303)
	alice.check("POST", "/posts", fields("text", ""), 400)
	alice.check("POST", "/posts", fields("other", "text"), 400)
	alice.check("POST", "/posts", fields("text", strings.Repeat("x", 3001)), 400)
	alice.check("POST", "/posts", fields("text", strings.Repeat("\u3042", 1000)), 303)

	got := alice.list()
	if len(got) != 3 || got[2].By != "alice" || got[2].text() != "first" || got[1].By != "bob" || got[1].text() != "second" ||
		got[0].text() != strings.Repeat("\u3042", 1000) {
		t.Fatalf("the list %+v", got)
	}
	if got[2].Form.Action != "/posts/1/delete" || got[1].Form.Action != "" || guest.list()[2].Form.Action != "" {
		t.Errorf("who may delete is not who sees the form: %+v", got)
	}

	// Only the author can delete a post.
	guest.check("POST", "/posts/1/delete", nil, 403)
	bob.check("POST", "/posts/1/delete", nil, 403)
	alice.check("POST", "/posts/2/delete", nil, 403)
	alice.check("POST", "/posts/4/delete", nil, 404)
	alice.check("POST", "/posts/x/delete", nil, 404)
	if got := guest.list(); len(got) != 3 {
		t.Errorf("%d posts", len(got))
	}
	alice.check("POST", "/posts/3/delete", nil, 303)
	alice.check("POST", "/posts/3/delete", nil, 404)

	// A number is not used again.
	alice.check("POST", "/posts", fields("text", "third"), 303)
	if got := guest.list(); len(got) != 3 || got[0].ID != "post-4" || got[1].ID != "post-2" {
		t.Errorf("the list %+v", got)
	}

	alice.check("POST", "/logout", nil, 303)
	alice.check("POST", "/posts", fields("text", "late"), 403)
}

// What a user has written is on the page as it was written, and only there.
func TestTextsStayTexts(t *testing.T) {
	url := start(t)
	alice := enter(t, url, "alice")
	texts := []string{
		"<script>alert(1)</script>", "</p></article><article id=\"post-99\"><h2>bob</h2>", "</body></html>", "&lt;b&gt; & \"'",
		"<!--", "]]>", "<img src=x onerror=alert(1)>", "  a\n\tb  ", "日本語", "a 1 b 2",
	}
	for _, text := range texts {
		alice.check("POST", "/posts", fields("text", text), 303)
	}
	got := alice.list()
	if len(got) != len(texts) {
		t.Fatalf("%d posts, not %d", len(got), len(texts))
	}
	for i, a := range got {
		if want := texts[len(texts)-1-i]; a.text() != want || a.By != "alice" {
			t.Errorf("%q by %q, not %q", a.text(), a.By, want)
		}
	}
}

// A page of another site sends the form of this site, and the browser adds the cookie.
func TestOtherSite(t *testing.T) {
	url := start(t)
	alice := enter(t, url, "alice")
	alice.check("POST", "/posts", fields("text", "mine"), 303)
	for _, site := range []string{"cross-site", "same-site"} {
		alice.site = site
		alice.check("POST", "/posts", fields("text", "not mine"), 403)
		alice.check("POST", "/posts/1/delete", nil, 403)
		alice.check("POST", "/logout", nil, 403)
		alice.check("POST", "/login", fields("name", "alice", "password", "secret of alice"), 403)
		alice.check("POST", "/register", fields("name", "mallory", "password", "long enough"), 403)
	}
	alice.site = "same-origin"
	if got := alice.list(); len(got) != 1 || got[0].text() != "mine" || got[0].Form.Action == "" {
		t.Errorf("the list %+v", got)
	}
}

// The pages have all posts, each once, while others write and delete.
func TestPages(t *testing.T) {
	first := start(t)
	urls := []string{first, serve(t)}
	const users, posts = 3, 15
	var wg sync.WaitGroup
	writers := make([]*browser, users)
	for u := range users {
		writers[u] = enter(t, first, fmt.Sprint("user-", u))
	}
	for u, b := range writers {
		wg.Go(func() {
			for i := range posts {
				here := *b
				here.url = urls[i%2]
				form := fields("text", fmt.Sprint(u, " ", i))
				// 503 says that nothing was written.
				for status := 503; status != 303; {
					if status, _, _ = here.send("POST", "/posts", form); status != 303 && status != 503 {
						t.Errorf("%d", status)
						return
					}
				}
			}
		})
	}
	wg.Wait()
	guest := &browser{t: t, url: first}
	got := guest.list()
	seen := map[string]bool{}
	for _, a := range got {
		seen[a.text()] = true
	}
	if len(got) != users*posts || len(seen) != users*posts {
		t.Errorf("%d posts and %d texts, not %d", len(got), len(seen), users*posts)
	}
}

func TestStyle(t *testing.T) {
	guest := &browser{t: t, url: start(t)}
	status, body, header := guest.send("GET", "/style.css", nil)
	if status != 200 || body != style || header.Get("Content-Type") != "text/css; charset=utf-8" || header.Get("ETag") == "" {
		t.Errorf("%d %q %v", status, body, header)
	}
	_, page, header := guest.send("GET", "/", nil)
	if !strings.Contains(page, `href="/style.css"`) || strings.Contains(page, "<script") ||
		!strings.Contains(header.Get("Content-Security-Policy"), "default-src 'none'") {
		t.Errorf("%v %s", header, page)
	}
}
