package html

import "github.com/iasakura/wandler"

// A Document is a page.
type Document struct {
	// Language is that of the page, such as "en" or "ja".
	Language string
	// Title is what a browser shows as the name of the page.
	Title string
	// Head is what the element head has beside the title and the encoding, such as a link to a style sheet.
	Head Content
	Body Content
}

// Encode returns the page as HTML, in UTF-8.
func (d Document) Encode() string {
	return "<!DOCTYPE html><html lang=\"" + escape(d.Language) + "\"><head><meta charset=\"utf-8\"><title>" +
		escape(d.Title) + "</title>" + d.Head.written + "</head><body>" + d.Body.written + "</body></html>"
}

// policy allows the page to load style sheets and images from its own site only, and to send forms only there. It allows
// no script, and no other page may show this one in a frame. Without it the page would be the same: it is for a mistake
// that nobody has thought of.
const policy = "default-src 'none'; style-src 'self'; img-src 'self'; form-action 'self'; frame-ancestors 'none'; base-uri 'none'"

// Respond answers with the status and the page. A handler calls it once, and may add other fields to w. The page is for
// this request only: the client, and every cache on the way, is told not to keep it.
func Respond(w *wandler.ResponseWriter, status uint64, d Document) {
	w.WriteHeader(status)
	w.AddHeader("Content-Type", "text/html; charset=utf-8")
	w.AddHeader("Content-Security-Policy", policy)
	w.AddHeader("X-Content-Type-Options", "nosniff")
	w.AddHeader("Cache-Control", "no-store")
	w.Write(d.Encode())
}
