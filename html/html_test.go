package html

import (
	"encoding/xml"
	"io"
	"strings"
	"testing"
)

// A node is what another reader of HTML finds: encoding/xml in its mode for HTML.
type node struct {
	name       string
	attributes [][2]string
	text       string
	children   []*node
}

func read(t *testing.T, page string) *node {
	t.Helper()
	d := xml.NewDecoder(strings.NewReader(page))
	d.Strict = false
	d.AutoClose = xml.HTMLAutoClose
	d.Entity = xml.HTMLEntity
	root := &node{}
	open := []*node{root}
	for {
		token, err := d.Token()
		if err == io.EOF {
			break
		}
		if err != nil {
			t.Fatalf("%q: %v", page, err)
		}
		last := open[len(open)-1]
		switch x := token.(type) {
		case xml.StartElement:
			n := &node{name: x.Name.Local}
			for _, a := range x.Attr {
				n.attributes = append(n.attributes, [2]string{a.Name.Local, a.Value})
			}
			last.children = append(last.children, n)
			open = append(open, n)
		case xml.EndElement:
			open = open[:len(open)-1]
		case xml.CharData:
			last.text += string(x)
		}
	}
	return root
}

// hostile are texts that a user may send to get something else than text into the page.
var hostile = []string{
	"<script>alert(1)</script>", "</p></body>", `" onclick="alert(1)`, "' onclick='alert(1)", "&lt;b&gt;", "&#60;b&#62;",
	"<!--", "]]>", "<img src=x onerror=alert(1)>", "</textarea><b>", "</title><b>", "a\tb\nc", "日本語 é", "&amp", "&", `"`, "",
}

func TestTextsStayTexts(t *testing.T) {
	for _, s := range hostile {
		page := Document{Language: "en", Title: s, Body: Group(
			Element("p", []Attribute{Attr("title", s), Attr("class", "post")}, Text(s)),
			TextArea([]Attribute{Attr("name", "text")}, s),
			Void("input", Attr("value", s)),
		)}.Encode()
		if !strings.HasPrefix(page, "<!DOCTYPE html><html") {
			t.Errorf("%q", page)
		}
		html := read(t, page).children[0]
		head, body := html.children[0], html.children[1]
		if len(html.children) != 2 || len(head.children) != 2 || len(body.children) != 3 {
			t.Fatalf("%q: other elements in %q", s, page)
		}
		p, area, input := body.children[0], body.children[1], body.children[2]
		if head.children[1].text != s || p.text != s || area.text != "\n"+s || len(p.children)+len(area.children) != 0 {
			t.Errorf("%q: other texts in %q", s, page)
		}
		if len(p.attributes) != 2 || p.attributes[0] != [2]string{"title", s} || len(input.attributes) != 1 ||
			input.attributes[0] != [2]string{"value", s} {
			t.Errorf("%q: other attributes in %q", s, page)
		}
	}
}

func TestEncode(t *testing.T) {
	got := Group(Text("a\x00\r\n\x7f"), Element("a", []Attribute{Attr("href", "/?a=1&b=2")}, Text("x"), Void("br")),
		Each(2, func(i uint64) Content { return Element("li", nil, Text("ab"[i:i+1])) }), Content{}).written
	want := "a\uFFFD&#13;\n\uFFFD" + `<a href="/?a=1&amp;b=2">x<br></a><li>a</li><li>b</li>`
	if got != want {
		t.Errorf("got %q, want %q", got, want)
	}
}

func TestURLs(t *testing.T) {
	for _, url := range []string{"/", "/a", "?a=b", "#x", "http://a", "https://a", "mailto:a@b", "//a"} {
		if !IsSafeURL(url) || Attr("href", url).written != ` href="`+url+`"` {
			t.Errorf("%q", url)
		}
	}
	for _, url := range []string{"", "javascript:alert(1)", " javascript:alert(1)", "JavaScript:alert(1)", "java\nscript:alert(1)",
		"data:text/html,x", "vbscript:x", "HTTP://a", "a"} {
		if IsSafeURL(url) || Attr("href", url).written != ` href="#"` {
			t.Errorf("%q", url)
		}
	}
}

func TestPanics(t *testing.T) {
	for name, f := range map[string]func(){
		"script":   func() { Element("script", nil) },
		"style":    func() { Element("style", nil) },
		"iframe":   func() { Element("iframe", nil) },
		"body":     func() { Element("body", nil) },
		"textarea": func() { Element("textarea", nil) },
		"upper":    func() { Element("P", nil) },
		"broken":   func() { Element("p><script", nil) },
		"void p":   func() { Void("p") },
		"onclick":  func() { Attr("onclick", "x") },
		"style=":   func() { Attr("style", "x") },
		"srcdoc":   func() { Attr("srcdoc", "x") },
	} {
		func() {
			defer func() {
				if recover() == nil {
					t.Errorf("%s: no panic", name)
				}
			}()
			f()
		}()
	}
}

// Every name that the functions accept is in the documentation of Element, Void and Attr, and every name there is accepted:
// the proofs compare the code with the grammar.
func TestNames(t *testing.T) {
	for _, name := range strings.Fields("a abbr article aside b blockquote button caption cite code dd details div dl dt em " +
		"fieldset figcaption figure footer form h1 h2 h3 h4 h5 h6 header i kbd label legend li main mark nav ol option p q s " +
		"samp section select small span strong sub summary sup table tbody td tfoot th thead time tr u ul var") {
		if !isElement(name) {
			t.Errorf("no element %s", name)
		}
	}
	for _, name := range strings.Fields("alt aria-current aria-describedby aria-hidden aria-label aria-labelledby autocomplete " +
		"autofocus charset checked class cols colspan content datetime dir disabled enctype for height id inputmode label lang " +
		"max maxlength media method min minlength multiple name open pattern placeholder readonly rel required role rows rowspan " +
		"scope selected size start step title type value width") {
		if !isAttribute(name) || isURLAttribute(name) {
			t.Errorf("no attribute %s", name)
		}
	}
}

// BenchmarkPage makes a page with 50 posts.
func BenchmarkPage(b *testing.B) {
	b.ReportAllocs()
	for b.Loop() {
		n := len(Document{Language: "en", Title: "Board", Body: Element("ul", nil, Each(50, func(i uint64) Content {
			return Element("li", []Attribute{Attr("class", "post")}, Element("p", nil, Text(strings.Repeat("Some <text>. ", 20))),
				Element("a", []Attribute{Attr("href", "/posts/1")}, Text("Open")))
		}))}.Encode())
		b.SetBytes(int64(n))
	}
}
