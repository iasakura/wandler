package board

import (
	"github.com/iasakura/wandler"
	"github.com/iasakura/wandler/html"
)

// A post is what a user has written.
type post struct {
	number uint64
	author string
	time   uint64
	text   string
}

// page returns a page with a title, what is at the top of it beside the name of the site, and its content.
func page(title string, top html.Content, content html.Content) html.Document {
	return html.Document{
		Language: "en",
		Title:    title,
		Head: html.Group(
			html.Void("meta", html.Attr("name", "viewport"), html.Attr("content", "width=device-width")),
			html.Void("link", html.Attr("rel", "stylesheet"), html.Attr("href", "/style.css")),
		),
		Body: html.Group(
			html.Element("header", nil, link("/", "Board"), top),
			html.Element("main", nil, content),
		),
	}
}

// link returns a link to a page of this site.
func link(path string, text string) html.Content {
	return html.Element("a", []html.Attribute{html.Attr("href", path)}, html.Text(text))
}

// paragraph returns a text for which the style sheet has a class.
func paragraph(class string, text string) html.Content {
	return html.Element("p", []html.Attribute{html.Attr("class", class)}, html.Text(text))
}

// form returns a form that sends the fields to path, with a button.
func form(path string, fields html.Content, button string) html.Content {
	return html.Element("form", []html.Attribute{html.Attr("method", "post"), html.Attr("action", path)},
		fields,
		html.Element("button", nil, html.Text(button)),
	)
}

// field returns an input of a form with its label. kind is "text" or "password".
func field(label string, name string, kind string) html.Content {
	return html.Element("label", nil, html.Text(label),
		html.Void("input", html.Attr("name", name), html.Attr("type", kind), html.Attr("required", "")))
}

// listPage shows posts, which are the newest ones before some number. If isUser is true, viewer has logged in.
func listPage(viewer string, isUser bool, posts []post) html.Document {
	content := html.Each(uint64(len(posts)), func(i uint64) html.Content { return article(viewer, isUser, posts[i]) })
	if !isUser {
		return page("Board", link("/login", "Log in"), html.Group(content, after(posts)))
	}
	return page("Board",
		html.Group(html.Text(viewer), form("/logout", html.Group(), "Log out")),
		html.Group(
			form("/posts", html.TextArea([]html.Attribute{html.Attr("name", "text"), html.Attr("maxlength", "1000"),
				html.Attr("rows", "4"), html.Attr("aria-label", "New post"), html.Attr("required", "")}, ""), "Post"),
			content,
			after(posts),
		),
	)
}

// article shows one post. Its author can delete it.
func article(viewer string, isUser bool, p post) html.Content {
	deletion := html.Content{}
	if isUser && viewer == p.author {
		deletion = form("/posts/"+wandler.FormatUint(p.number)+"/delete", html.Group(), "Delete")
	}
	return html.Element("article", []html.Attribute{html.Attr("id", "post-"+wandler.FormatUint(p.number))},
		html.Element("h2", nil, html.Text(p.author)),
		paragraph("time", wandler.FormatDate(p.time)),
		paragraph("text", p.text),
		deletion,
	)
}

// after is at the end of a list: a link to the posts that are older than the last one of a full page.
func after(posts []post) html.Content {
	n := uint64(len(posts))
	if n == 0 {
		return paragraph("end", "There are no posts here.")
	}
	if n < pageSize {
		return paragraph("end", "There are no older posts.")
	}
	return link("/?before="+wandler.FormatUint(posts[n-1].number), "Older posts")
}

// entrancePage has the forms to log in and to register. message says what has happened, or is "".
func entrancePage(message string) html.Document {
	fields := html.Group(field("Name", "name", "text"), field("Password", "password", "password"))
	return page("Log in", html.Group(), html.Group(
		paragraph("message", message),
		html.Element("h2", nil, html.Text("Log in")),
		form("/login", fields, "Log in"),
		html.Element("h2", nil, html.Text("New here?")),
		paragraph("hint", "A name has up to 64 letters, digits, - and _. A password has at least 8 characters."),
		form("/register", fields, "Register"),
	))
}

// messagePage says that something was not done.
func messagePage(message string) html.Document {
	return page("Board", html.Group(), paragraph("message", message))
}
