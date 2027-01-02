package html

// isElement says whether Element makes an element with this name. The first names are those that pages have most of.
func isElement(name string) bool {
	return name == "a" || name == "p" || name == "li" || name == "td" || name == "div" || name == "span" ||
		name == "tr" || name == "th" || name == "ul" || name == "form" || name == "button" || name == "label" ||
		name == "time" || name == "strong" || name == "em" || name == "option" || name == "article" ||
		name == "section" || name == "header" || name == "footer" || name == "main" || name == "nav" ||
		name == "h1" || name == "h2" || name == "h3" || name == "h4" || name == "h5" || name == "h6" ||
		name == "ol" || name == "table" || name == "thead" || name == "tbody" || name == "tfoot" ||
		name == "caption" || name == "select" || name == "fieldset" || name == "legend" || name == "dl" ||
		name == "dt" || name == "dd" || name == "blockquote" || name == "code" || name == "small" ||
		name == "abbr" || name == "aside" || name == "b" || name == "cite" || name == "details" ||
		name == "figcaption" || name == "figure" || name == "i" || name == "kbd" || name == "mark" ||
		name == "q" || name == "s" || name == "samp" || name == "sub" || name == "summary" || name == "sup" ||
		name == "u" || name == "var"
}

// isVoid says whether Void makes an element with this name.
func isVoid(name string) bool {
	return name == "input" || name == "br" || name == "img" || name == "link" || name == "meta" || name == "hr" ||
		name == "wbr"
}

// isAttribute says whether Attr makes an attribute with this name and any value.
func isAttribute(name string) bool {
	return name == "class" || name == "id" || name == "name" || name == "type" || name == "value" ||
		name == "method" || name == "for" || name == "title" || name == "datetime" || name == "rel" ||
		name == "required" || name == "placeholder" || name == "maxlength" || name == "minlength" ||
		name == "rows" || name == "cols" || name == "alt" || name == "width" || name == "height" ||
		name == "lang" || name == "charset" || name == "content" || name == "autocomplete" || name == "autofocus" ||
		name == "checked" || name == "disabled" || name == "selected" || name == "readonly" ||
		name == "multiple" || name == "min" || name == "max" || name == "step" || name == "size" ||
		name == "pattern" || name == "label" || name == "colspan" || name == "rowspan" || name == "scope" ||
		name == "start" || name == "open" || name == "dir" || name == "enctype" || name == "inputmode" ||
		name == "media" || name == "role" || name == "aria-label" || name == "aria-labelledby" ||
		name == "aria-describedby" || name == "aria-current" || name == "aria-hidden"
}

// isURLAttribute says whether the value of the attribute is a URL.
func isURLAttribute(name string) bool {
	return name == "href" || name == "action" || name == "src" || name == "formaction" || name == "cite"
}
