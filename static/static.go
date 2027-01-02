// Package static answers requests for a file whose content is a part of the program, such as a style sheet:
//
//	//go:embed style.css
//	var style string
//
//	sheet := static.New("text/css; charset=utf-8", style, 3600)
//	m.Handle("GET", "/style.css", sheet.ServeRoute)
//
// A browser keeps the file. For maxAge seconds it uses it without asking. After that it asks whether the file is
// still the same, with the entity tag that came with it (RFC 9110, 13.1.2), and gets a 304 without the content if so.
//
// The tag is the SHA-256 of the content, so all servers that have the same content give it the same tag. Whoever
// changes the file should give it another path too, if the browsers must not use the old one for the rest of maxAge.
//
// The requests for a part of the file (Range) get the whole, which is allowed (RFC 9110, 14.2).
//
// The translation to Lean does not know go:embed. So in a program that is proved, a function returns the variable, and it
// is trusted (docs/trusted.md).
//
// It is verified: Wandler/Http/Static.lean says what it does, for every content, and Wandler/Proof/Static.lean has the
// proofs.
package static

import (
	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/input"
	"github.com/iasakura/wandler/secret"
)

// A File has a content that never changes. Any number of requests may use it at a time.
type File struct {
	contentType  string
	content      string
	tag          string
	cacheControl string
}

// New makes a File. contentType is the value of Content-Type, such as "text/css; charset=utf-8". New panics if no field
// may have this value (wandler.ValidHeader).
//
// A browser may use the file for maxAge seconds without asking whether it is still the same. With 0 it asks each time.
func New(contentType string, content string, maxAge uint64) *File {
	if !wandler.ValidHeader("Content-Type", contentType) {
		panic("static: invalid content type")
	}
	digest := secret.Digest(content)
	tag := ""
	// This is always so, as the digest is 64 hexadecimal digits. But the model of package secret does not say it.
	if input.IsName(digest) {
		tag = "\"" + digest + "\""
	}
	return &File{
		contentType:  contentType,
		content:      content,
		tag:          tag,
		cacheControl: "max-age=" + wandler.FormatUint(maxAge),
	}
}

// Serve answers r, which should be a GET or a HEAD, with the content, or with 304 if the client has it. The server
// leaves the content out if r is a HEAD.
func (f *File) Serve(w *wandler.ResponseWriter, r *wandler.Request) {
	w.AddHeader("Cache-Control", f.cacheControl)
	if f.tag != "" {
		w.AddHeader("ETag", f.tag)
		if names(r, f.tag) {
			w.WriteHeader(304)
			return
		}
	}
	w.AddHeader("Content-Type", f.contentType)
	w.AddHeader("X-Content-Type-Options", "nosniff")
	w.Write(f.content)
}

// ServeRoute is Serve, for a route of a wandler.Mux. A Mux answers a HEAD only if it has a route for it.
func (f *File) ServeRoute(w *wandler.ResponseWriter, r *wandler.Request, values []wandler.Param) {
	f.Serve(w, r)
}

// names says whether the client has a file with this tag, by the field If-None-Match: "*", or a list of tags, such as
//
//	"5d41", W/"402a"
//
// The tag begins and ends with a quote and has no comma or quote between, so it is in the list if it is anywhere in the
// text. A "W/" before it means that the client got it from a proxy that has changed how the content is sent, such as
// compressed it. It does not count here. Of several such fields only the first counts.
func names(r *wandler.Request, tag string) bool {
	value, _ := r.Header("if-none-match")
	return value == "*" || contains(value, tag)
}

// contains says whether part is somewhere in text.
func contains(text string, part string) bool {
	size := uint64(len(part))
	for i := uint64(0); i+size <= uint64(len(text)); i++ {
		if text[i:i+size] == part {
			return true
		}
	}
	return false
}
