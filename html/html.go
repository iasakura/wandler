// Package html makes pages out of values. What a user has sent can be put into a page as text or as the value of an
// attribute, and stays that: a reader of the page finds the same elements, with the same texts in them. So a user cannot
// add an element, an attribute or a script to the page of another one.
//
//	html.Respond(w, 200, html.Document{
//		Language: "en",
//		Title:    "Notes",
//		Head:     html.Void("link", html.Attr("rel", "stylesheet"), html.Attr("href", "/style.css")),
//		Body: html.Group(
//			html.Element("h1", nil, html.Text("Notes")),
//			html.Element("p", []html.Attribute{html.Attr("class", "note")}, html.Text(note)),
//		),
//	})
//
// There is no function for what would undo this: none for the elements script, style, iframe and the like, for attributes
// with a script or a style in them, such as onclick, or for text that is HTML already. An attribute with a URL can only
// have one that IsSafeURL accepts, so none that begins with "javascript:".
//
// What a page means is defined in Wandler/Html/Whatwg.lean, after the HTML Standard. The functions are proved to follow it
// (Wandler/Proof/Html.lean, and Document.reads in Wandler/Html/Encode.lean).
package html

// A Content is a part of a page: any number of elements, and text between them. The zero Content is nothing. A Content does
// not change, so it can be used in several places and in several goroutines.
type Content struct {
	written string
}

// An Attribute is one of an element, such as class="note".
type Attribute struct {
	written string
}

// Text returns s as text. s should be UTF-8. A control character, other than a tab and the ends of lines, becomes U+FFFD.
func Text(s string) Content {
	return Content{written: escape(s)}
}

// Element returns an element with a start tag, content and an end tag, such as <p class="note">…</p>. name is one of
//
//	a abbr article aside b blockquote button caption cite code dd details div dl dt em fieldset figcaption figure footer
//	form h1 h2 h3 h4 h5 h6 header i kbd label legend li main mark nav ol option p q s samp section select small span strong
//	sub summary sup table tbody td tfoot th thead time tr u ul var
//
// and Element panics if it is another one. Attributes must have different names. For textarea there is TextArea. The
// standard does not allow every element in every other one: a browser moves a div in a p out of it, for example.
func Element(name string, attributes []Attribute, children ...Content) Content {
	if !isElement(name) {
		panic("html: no such element")
	}
	tag := startTag(name, attributes)
	return Content{written: tag + join(children) + "</" + name + ">"}
}

// Void returns an element that has no content and no end tag: br, hr, img, input, link, meta or wbr. It panics if name is
// another one.
func Void(name string, attributes ...Attribute) Content {
	if !isVoid(name) {
		panic("html: no such void element")
	}
	return Content{written: startTag(name, attributes)}
}

// TextArea returns the element textarea with text in it. In a form, a browser sends each end of a line of it as "\r\n".
func TextArea(attributes []Attribute, text string) Content {
	// A reader ignores a newline after the start tag, so text may begin with one.
	return Content{written: startTag("textarea", attributes) + "\n" + escape(text) + "</textarea>"}
}

// Group returns the parts one after the other.
func Group(parts ...Content) Content {
	return Content{written: join(parts)}
}

// Each returns part(0), part(1) and so on, with length parts.
//
//	html.Each(uint64(len(names)), func(i uint64) html.Content { return html.Element("li", nil, html.Text(names[i])) })
func Each(length uint64, part func(i uint64) Content) Content {
	var b []byte
	for i := uint64(0); i < length; i++ {
		b = append(b, part(i).written...)
	}
	return Content{written: string(b)}
}

// Attr returns an attribute. name is one of
//
//	alt aria-current aria-describedby aria-hidden aria-label aria-labelledby autocomplete autofocus charset checked class
//	cols colspan content datetime dir disabled enctype for height id inputmode label lang max maxlength media method min
//	minlength multiple name open pattern placeholder readonly rel required role rows rowspan scope selected size start
//	step title type value width
//
// or, with a URL as its value, action, cite, formaction, href or src. Attr panics if it is another one. If the value of one
// with a URL is not safe (IsSafeURL), it becomes "#". Attributes that are only there or not, such as required, have the
// value "".
func Attr(name string, value string) Attribute {
	if isURLAttribute(name) {
		if !IsSafeURL(value) {
			return Attribute{written: " " + name + "=\"#\""}
		}
	} else if !isAttribute(name) {
		panic("html: no such attribute")
	}
	return Attribute{written: " " + name + "=\"" + escape(value) + "\""}
}

// IsSafeURL says whether a browser that opens url loads something and does not run what url has. It is true if url begins
// with "/", "?", "#", "http://", "https://" or "mailto:". So it is false for some others that are safe, such as "a.html".
func IsSafeURL(url string) bool {
	return hasPrefix(url, "/") || hasPrefix(url, "?") || hasPrefix(url, "#") || hasPrefix(url, "http://") ||
		hasPrefix(url, "https://") || hasPrefix(url, "mailto:")
}

func hasPrefix(s string, prefix string) bool {
	n := uint64(len(prefix))
	return uint64(len(s)) >= n && s[:n] == prefix
}

// startTag returns the start tag of an element, with a blank before each attribute.
func startTag(name string, attributes []Attribute) string {
	b := []byte("<" + name)
	for i := uint64(0); i < uint64(len(attributes)); i++ {
		b = append(b, attributes[i].written...)
	}
	return string(b) + ">"
}

func join(parts []Content) string {
	var b []byte
	for i := uint64(0); i < uint64(len(parts)); i++ {
		b = append(b, parts[i].written...)
	}
	return string(b)
}

// escape returns s as it is written in text and in the value of an attribute.
func escape(s string) string {
	n := uint64(len(s))
	var b []byte
	start := uint64(0) // s[start:i] is not written yet
	for i := uint64(0); i < n; i++ {
		if !isPlain(s[i]) {
			b = append(b, s[start:i]...)
			b = append(b, reference(s[i])...)
			start = i + 1
		}
	}
	if start == 0 {
		return s
	}
	b = append(b, s[start:]...)
	return string(b)
}

// isPlain says whether a byte is written as it is.
func isPlain(b byte) bool {
	if b < ' ' {
		return b == '\t' || b == '\n'
	}
	return b != '"' && b != '&' && b != '<' && b != '>' && b != 0x7F
}

// reference returns how a byte that is not plain is written.
func reference(b byte) string {
	if b == '"' {
		return "&quot;"
	}
	if b == '&' {
		return "&amp;"
	}
	if b == '<' {
		return "&lt;"
	}
	if b == '>' {
		return "&gt;"
	}
	if b == '\r' {
		// A browser would take "\r" itself for "\n".
		return "&#13;"
	}
	return "\xEF\xBF\xBD" // U+FFFD
}
