// Package browser has what an application for browsers needs besides its pages (package html): the answer to a form,
// cookies, and a way to tell the requests that a page of another site has made.
//
//	m.Handle("POST", "/posts", browser.Guard(s.servePost))
//
//	func (s *server) servePost(w *wandler.ResponseWriter, r *wandler.Request, values []wandler.Param) {
//		... // change the database
//		browser.SeeOther(w, "/")
//	}
//
// It is verified: Wandler/Http/Browser.lean says what it does and what browsers do, and Wandler/Proof/Browser.lean has the
// proofs.
package browser

import (
	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/input"
)

// SeeOther answers a form: the browser goes to path with a GET (303). So a reload does not send the form again.
//
// path is one of this site, with or without a query, such as "/posts?page=2". If it is not, the browser goes to "/". So
// path may come from the client: it does not lead to another site.
func SeeOther(w *wandler.ResponseWriter, path string) {
	w.WriteHeader(303)
	w.AddHeader("Location", here(path))
}

func here(path string) string {
	if !IsPath(path) {
		return "/"
	}
	return path
}

// IsPath says whether path begins with one slash, and has only visible ASCII characters. A browser takes "//a" and
// "/\a" for the site a, and leaves out a line break or a tab.
func IsPath(path string) bool {
	n := uint64(len(path))
	if n == 0 || path[0] != '/' {
		return false
	}
	if n > 1 && (path[1] == '/' || path[1] == '\\') {
		return false
	}
	return areVisible(path)
}

// areVisible says whether text has only visible ASCII characters.
func areVisible(text string) bool {
	n := uint64(len(text))
	for i := uint64(0); i < n; i++ {
		if !isVisible(text[i]) {
			return false
		}
	}
	return true
}

func isVisible(b byte) bool {
	return ' ' < b && b <= '~'
}

// A Cookie is what a server asks a browser to keep, and to send with each request to this server.
//
// Scripts cannot read it (HttpOnly), and it goes to all paths of this host and to no other host.
type Cookie struct {
	// Name has 1 to 64 letters, digits, "-" and "_" (input.IsName).
	Name string
	// Value has only the characters of IsCookieValue.
	Value string
	// MaxAge is how many seconds the browser keeps the cookie. With 0 it forgets it at once. Without HasMaxAge it
	// keeps it until the browser is closed.
	MaxAge    uint64
	HasMaxAge bool
	// IsSecure lets the browser send the cookie only over TLS, and to localhost.
	IsSecure bool
	// IsLax lets the browser send the cookie also when a link of another site leads here (SameSite=Lax). Without it, the
	// browser sends the cookie only with requests that come from pages of this site (SameSite=Strict).
	IsLax bool
}

// Encode returns the value of the field Set-Cookie.
func (c Cookie) Encode() string {
	sameSite := "Strict"
	if c.IsLax {
		sameSite = "Lax"
	}
	text := c.Name + "=" + c.Value + "; Path=/; HttpOnly; SameSite=" + sameSite
	if c.IsSecure {
		text = text + "; Secure"
	}
	if c.HasMaxAge {
		text = text + "; Max-Age=" + wandler.FormatUint(c.MaxAge)
	}
	return text
}

// SetCookie adds the cookie to the response. It panics if Name or Value is not as Cookie says.
func SetCookie(w *wandler.ResponseWriter, c Cookie) {
	if !input.IsName(c.Name) || !IsCookieValue(c.Value) {
		panic("browser: invalid cookie")
	}
	w.AddHeader("Set-Cookie", c.Encode())
}

// IsCookieValue says whether text has only characters that a cookie may have: visible ASCII characters except `"`, `,`,
// `;` and `\`.
func IsCookieValue(text string) bool {
	n := uint64(len(text))
	for i := uint64(0); i < n; i++ {
		if !isCookieByte(text[i]) {
			return false
		}
	}
	return true
}

func isCookieByte(b byte) bool {
	return isVisible(b) && b != '"' && b != ',' && b != ';' && b != '\\'
}

// IsFromOtherSite says whether a page of another site has made the browser send r. A server should not change anything for
// such a request: the user may not know of it, and the browser may have sent the cookies of the user with it.
//
// A browser says where a request is from in the field Sec-Fetch-Site, or if the server does not speak TLS in Origin. A
// request with neither is not from a page: a program sent it, or the user typed the address, or followed a link. So a
// GET must not change anything.
//
// The server must get the same Host as the browser sends. A proxy before it should not change it.
func IsFromOtherSite(r *wandler.Request) bool {
	site, sites := r.Header("Sec-Fetch-Site")
	if sites > 0 {
		return site != "same-origin" && site != "none"
	}
	origin, origins := r.Header("Origin")
	if origins == 0 {
		return false
	}
	host, _ := r.Header("Host")
	return origin != "http://"+host && origin != "https://"+host
}

// Guard returns the function of a route that gives next only the requests that are not from a page of another site
// (IsFromOtherSite). It answers those with a 403 itself. An application should have it on every route that changes
// something.
func Guard(next func(w *wandler.ResponseWriter, r *wandler.Request, values []wandler.Param)) func(w *wandler.ResponseWriter, r *wandler.Request, values []wandler.Param) {
	return func(w *wandler.ResponseWriter, r *wandler.Request, values []wandler.Param) {
		if IsFromOtherSite(r) {
			w.WriteHeader(403)
			w.Write("This request was not made on a page of this site.\n")
			return
		}
		next(w, r, values)
	}
}
