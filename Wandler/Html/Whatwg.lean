/-
The HTML Standard (https://html.spec.whatwg.org), chapter 13, "The HTML syntax": which bytes are a page, and what a
reader finds in them. Only for a part of HTML: the pages that Wandler writes.

`IsDocument text root` says that the bytes `text` are a page, and that `root` is its element `html` with all that is in it.
`Wandler/Html/Unique.lean` proves that a text has one reading.

To review this file, put section 13.1 of the standard, "Writing HTML documents", beside it. Each definition has the number
of its section. A part of HTML that is not here is left out on purpose:

* the elements `script`, `style`, `template`, `iframe`, `object`, `embed`, `noscript`, `svg`, `math`, `base` and the like.
  So a page of this grammar has no script, and there is no place where the text of an element means something else than
  text;
* attributes whose values are programs or styles, such as `onclick` and `style`, and `http-equiv`. An attribute with a URL
  has one that `IsSafeUrl` allows, so none with the scheme `javascript`;
* other ways to write the same, such as tags left out, upper case, attributes without quotation marks, and comments.

A reader sees what is in the page by going through its bytes once (13.2.5, "Tokenization"), which is what the grammar
describes. A browser then makes the tree of the page (13.2.6). If an element is where the standard does not allow it, such as
a `div` in a `p`, the browser moves it. This changes no text into an element or an attribute.

The bytes are UTF-8. What a browser does with bytes that are not never hides one of the bytes below `0x80`, and all marks of
HTML are below it (Encoding Standard, 8.1.1). So the grammar can be about bytes.
-/
module

public import Wandler.Http.Cut

@[expose] public section

namespace Wandler.Html

/-! ## What a page consists of -/

structure Attribute where
  name : Bytes
  value : Bytes
deriving Repr, DecidableEq

/-- A part of a page: an element, or one byte of a text. So two texts next to each other are the same as one. -/
inductive Node where
  | byte (byte : Byte)
  | element (name : Bytes) (attributes : List Attribute) (children : List Node)
deriving Repr

/-- What is in an element, in the order of the page. -/
abbrev Content := List Node

/-! ## 13.1.3 Text and 13.1.4 Character references -/

/-- The control characters that a page must not have: all but tab, line feed and carriage return. -/
def IsControl (byte : Byte) : Prop := (byte.toNat < 0x20 ∧ byte ∉ ascii "\t\n\r") ∨ byte.toNat = 0x7F

instance (byte : Byte) : Decidable (IsControl byte) := by unfold IsControl; infer_instance

/-- The character references of this grammar. The standard asks writers not to use the last one, and says how it is read
(13.2.5.84): without it a reader would take a carriage return for a line feed (13.2.3.5). -/
def references : List (Bytes × Byte) :=
  [(ascii "&quot;", 0x22), (ascii "&amp;", 0x26), (ascii "&lt;", 0x3C), (ascii "&gt;", 0x3E), (ascii "&#13;", 0x0D)]

/-- How a byte of a text, or of the value of an attribute, is written. -/
inductive IsByte : Bytes → Byte → Prop where
  | plain {byte : Byte} (notControl : ¬ IsControl byte) (noMark : byte ∉ ascii "\"&<>\r") : IsByte [byte] byte
  | reference {written : Bytes} {byte : Byte} (isReference : (written, byte) ∈ references) : IsByte written byte

/-- How a text is written. -/
inductive IsText : Bytes → Bytes → Prop where
  | nothing : IsText [] []
  | more {written rest : Bytes} {byte : Byte} {text : Bytes} (isByte : IsByte written byte) (isRest : IsText rest text) :
      IsText (written ++ rest) (byte :: text)

/-! ## 13.1.2.3 Attributes -/

/-- Attributes that may have any value. -/
def plainAttributes : List Bytes :=
  ["class", "id", "name", "type", "value", "method", "for", "title", "datetime", "rel", "required", "placeholder",
    "maxlength", "minlength", "rows", "cols", "alt", "width", "height", "lang", "charset", "content", "autocomplete",
    "autofocus", "checked", "disabled", "selected", "readonly", "multiple", "min", "max", "step", "size", "pattern",
    "label", "colspan", "rowspan", "scope", "start", "open", "dir", "enctype", "inputmode", "media", "role", "aria-label",
    "aria-labelledby", "aria-describedby", "aria-current", "aria-hidden"].map ascii

/-- Attributes whose value is a URL. -/
def urlAttributes : List Bytes := ["href", "action", "src", "formaction", "cite"].map ascii

/-- How the URLs in a page begin. `schemeOf_safe` in `Wandler/Html/Url.lean` says what it is for: no browser finds another
scheme than `http`, `https` and `mailto` in them. -/
def IsSafeUrl (url : Bytes) : Prop :=
  ∃ start ∈ ["/", "?", "#", "http://", "https://", "mailto:"].map ascii, start <+: url

instance (url : Bytes) : Decidable (IsSafeUrl url) := by unfold IsSafeUrl; infer_instance

/-- An attribute that a page may have. -/
def Attribute.Allowed (attr : Attribute) : Prop :=
  attr.name ∈ plainAttributes ∨ attr.name ∈ urlAttributes ∧ IsSafeUrl attr.value

instance (attr : Attribute) : Decidable attr.Allowed := by unfold Attribute.Allowed; infer_instance

/-- How the attributes of an element are written: ` name="value"` for each. -/
inductive IsAttributes : Bytes → List Attribute → Prop where
  | nothing : IsAttributes [] []
  | more {value rest : Bytes} {attr : Attribute} {attributes : List Attribute} (isAllowed : attr.Allowed)
      (isValue : IsText value attr.value) (isRest : IsAttributes rest attributes) :
      IsAttributes (ascii " " ++ attr.name ++ ascii "=\"" ++ value ++ ascii "\"" ++ rest) (attr :: attributes)

/-! ## 13.1.2 Elements -/

/-- Elements that have no content and no end tag. -/
def voidElements : List Bytes := ["input", "br", "img", "link", "meta", "hr", "wbr"].map ascii

/-- Elements whose content is elements and text. `html`, `head` and `body` are in a document only once, as
`IsDocument` has them. -/
def normalElements : List Bytes :=
  ["html", "head", "body", "a", "p", "li", "td", "div", "span", "tr", "th", "ul", "form", "button", "label", "time", "strong",
    "em", "option", "article", "section", "header", "footer", "main", "nav", "h1", "h2", "h3", "h4", "h5", "h6", "ol",
    "table", "thead", "tbody", "tfoot", "caption", "select", "fieldset", "legend", "dl", "dt", "dd", "blockquote", "code",
    "small", "abbr", "aside", "b", "cite", "details", "figcaption", "figure", "i", "kbd", "mark", "q", "s", "samp", "sub",
    "summary", "sup", "u", "var"].map ascii

/-- 13.1.2.1, a start tag of the element `name`: `<name`, the attributes, `>`. No two attributes have the same name. -/
inductive IsStartTag (name : Bytes) : Bytes → List Attribute → Prop where
  | mk {written : Bytes} {attributes : List Attribute} (areAttributes : IsAttributes written attributes)
      (different : (attributes.map Attribute.name).Nodup) :
      IsStartTag name (ascii "<" ++ name ++ written ++ ascii ">") attributes

/-- 13.1.2.2, the end tag. -/
def endTag (name : Bytes) : Bytes := ascii "</" ++ name ++ ascii ">"

/-- How a part of a page is written: texts and elements, one after the other. -/
inductive IsContent : Bytes → Content → Prop where
  | nothing : IsContent [] []
  | byte {written rest : Bytes} {byte : Byte} {content : Content}
      (isByte : IsByte written byte) (isRest : IsContent rest content) :
      IsContent (written ++ rest) (.byte byte :: content)
  | void {name tag rest : Bytes} {attributes : List Attribute} {content : Content}
      (isVoid : name ∈ voidElements) (isTag : IsStartTag name tag attributes) (isRest : IsContent rest content) :
      IsContent (tag ++ rest) (.element name attributes [] :: content)
  | normal {name tag inside rest : Bytes} {attributes : List Attribute} {children content : Content}
      (isNormal : name ∈ normalElements) (isTag : IsStartTag name tag attributes)
      (isInside : IsContent inside children) (isRest : IsContent rest content) :
      IsContent (tag ++ inside ++ endTag name ++ rest) (.element name attributes children :: content)
  /-- The content of `title` is text. -/
  | title {tag inside rest text : Bytes} {attributes : List Attribute} {content : Content}
      (isTag : IsStartTag (ascii "title") tag attributes) (isInside : IsText inside text)
      (isRest : IsContent rest content) :
      IsContent (tag ++ inside ++ endTag (ascii "title") ++ rest)
        (.element (ascii "title") attributes (text.map .byte) :: content)
  /-- The content of `textarea` is text. 13.1.2.5: "A single newline may be placed immediately after the start tag of pre and
  textarea elements. This does not affect the processing of the element." -/
  | textarea {tag inside rest text : Bytes} {attributes : List Attribute} {content : Content}
      (isTag : IsStartTag (ascii "textarea") tag attributes) (isInside : IsText inside text)
      (isRest : IsContent rest content) :
      IsContent (tag ++ ascii "\n" ++ inside ++ endTag (ascii "textarea") ++ rest)
        (.element (ascii "textarea") attributes (text.map .byte) :: content)

/-! ## 13.1 Documents -/

/-- A page: 13.1.1, the DOCTYPE, and then the element `html`. -/
inductive IsDocument : Bytes → Node → Prop where
  | mk {text : Bytes} {attributes : List Attribute} {children : Content}
      (isContent : IsContent text [.element (ascii "html") attributes children]) :
      IsDocument (ascii "<!DOCTYPE html>" ++ text) (.element (ascii "html") attributes children)

end Wandler.Html
