package browser_test

import (
	"net"
	"net/http"
	"net/url"
	"strings"
	"testing"

	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/browser"
	"github.com/iasakura/wandler/tcp"
)

func TestPaths(t *testing.T) {
	// net/url resolves a path as a browser does, except for these bytes.
	base := &url.URL{Scheme: "http", Host: "here", Path: "/form"}
	for _, path := range []string{"/", "/a", "/a/b?c=d&e=%2F", "/?next=//a", "/a#b"} {
		u, err := base.Parse(path)
		if !browser.IsPath(path) || err != nil || u.Host != "here" || u.Scheme != "http" {
			t.Errorf("%q is a path of this site", path)
		}
	}
	for _, path := range []string{"", "a", "//a", "/\\a", "http://a/", "javascript:alert(1)", "/\t/a", "/a b", "/é", "/a\r\nb", "\\/a"} {
		if browser.IsPath(path) {
			t.Errorf("%q is no path", path)
		}
	}
}

// ask sends r to a server with the handler, and returns the response without following it.
func ask(t *testing.T, handler func(w *wandler.ResponseWriter, r *wandler.Request), change func(r *http.Request)) *http.Response {
	t.Helper()
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	m := wandler.NewMux()
	m.Handle("POST", "/form", func(w *wandler.ResponseWriter, r *wandler.Request, _ []wandler.Param) { handler(w, r) })
	h := tcp.AddListener(l)
	go wandler.Serve(h, m, wandler.Config{})
	defer tcp.CloseListener(h)
	r, err := http.NewRequest("POST", "http://"+l.Addr().String()+"/form", nil)
	if err != nil {
		t.Fatal(err)
	}
	change(r)
	response, err := http.DefaultTransport.RoundTrip(r)
	if err != nil {
		t.Fatal(err)
	}
	response.Body.Close()
	return response
}

func TestSeeOther(t *testing.T) {
	for path, want := range map[string]string{"/posts?page=2": "/posts?page=2", "//elsewhere/": "/", "": "/", "/a\r\nb: c": "/"} {
		response := ask(t, func(w *wandler.ResponseWriter, r *wandler.Request) { browser.SeeOther(w, path) }, func(*http.Request) {})
		if response.StatusCode != 303 || response.Header.Get("Location") != want {
			t.Errorf("%q: %d %q", path, response.StatusCode, response.Header.Get("Location"))
		}
	}
}

func TestCookies(t *testing.T) {
	for _, c := range []browser.Cookie{
		{Name: "token", Value: "abc=="},
		{Name: "__Host-a", Value: "", IsSecure: true, MaxAge: 3600, HasMaxAge: true},
		{Name: "theme", Value: "dark", IsLax: true, HasMaxAge: true},
	} {
		response := ask(t, func(w *wandler.ResponseWriter, r *wandler.Request) { browser.SetCookie(w, c) }, func(*http.Request) {})
		got := response.Cookies()
		if len(got) != 1 {
			t.Fatalf("%+v: %q", c, response.Header)
		}
		sameSite := http.SameSiteStrictMode
		if c.IsLax {
			sameSite = http.SameSiteLaxMode
		}
		maxAge := int(c.MaxAge)
		if c.HasMaxAge && maxAge == 0 {
			maxAge = -1 // net/http has -1 for "Max-Age=0"
		}
		if got[0].Name != c.Name || got[0].Value != c.Value || got[0].Path != "/" || !got[0].HttpOnly || got[0].Secure != c.IsSecure ||
			got[0].SameSite != sameSite || got[0].MaxAge != maxAge {
			t.Errorf("%+v is read as %+v", c, got[0])
		}
	}
	for _, c := range []browser.Cookie{{Name: "", Value: "a"}, {Name: "a b", Value: "c"}, {Name: "a", Value: "b; Path=/x"}, {Name: "a", Value: "é"}} {
		func() {
			defer func() {
				if recover() == nil {
					t.Errorf("%+v: no panic", c)
				}
			}()
			browser.SetCookie(nil, c)
		}()
	}
}

// IsFromOtherSite says what net/http says of the same request.
func TestIsFromOtherSite(t *testing.T) {
	const absent = "absent"
	protection := http.NewCrossOriginProtection()
	for _, site := range []string{absent, "same-origin", "same-site", "cross-site", "none", "Same-Origin"} {
		for _, origin := range []string{absent, "http://HOST", "https://HOST", "null", "http://elsewhere", "http://HOST.elsewhere", "http://HOST:1"} {
			var want, got bool
			passed := false
			guarded := browser.Guard(func(*wandler.ResponseWriter, *wandler.Request, []wandler.Param) { passed = true })
			response := ask(t, func(w *wandler.ResponseWriter, r *wandler.Request) {
				got = browser.IsFromOtherSite(r)
				guarded(w, r, nil)
			}, func(r *http.Request) {
				if site != absent {
					r.Header.Set("Sec-Fetch-Site", site)
				}
				if origin != absent {
					r.Header.Set("Origin", strings.Replace(origin, "HOST", r.URL.Host, 1))
				}
				r.Host = r.URL.Host
				want = protection.Check(r) != nil
			})
			if got != want || passed == want || (response.StatusCode == 403) != want {
				t.Errorf("Sec-Fetch-Site %q, Origin %q: %t, and net/http says %t", site, origin, got, want)
			}
		}
	}
}
