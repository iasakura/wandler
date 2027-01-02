/-
The pages of examples/board (`examples/board/pages.go`), with the functions of `Wandler/Html/Encode.lean`. What users have
written is in them only as `text`.
-/
module

public import Wandler.Account.Model
public import Wandler.Html.Http
public import Wandler.Http.Date

@[expose] public section

namespace Wandler.Board

open Account (UserName Seconds)
open Html (Content text element void textArea attr)

/-- What a user has written. -/
structure Post where
  /-- 1 is the first post that was ever written. -/
  number : Nat
  author : UserName
  /-- what the clock of the server showed -/
  time : Seconds
  text : Bytes
deriving DecidableEq

/-- How many posts a page has. -/
abbrev pageSize : Nat := 20

/-! ## Parts of pages -/

/-- A link to a page of this site. -/
def link (path label : Bytes) : Content := element (ascii "a") [attr (ascii "href") path] (text label)

/-- A text for which the style sheet has a class. -/
def paragraph (className words : Bytes) : Content := element (ascii "p") [attr (ascii "class") className] (text words)

/-- A form that sends the fields to `path`, with a button. -/
def form (path : Bytes) (fields : Content) (button : Bytes) : Content :=
  element (ascii "form") [attr (ascii "method") (ascii "post"), attr (ascii "action") path]
    (fields ++ element (ascii "button") [] (text button))

/-- An input of a form, with its label. -/
def field (label name kind : Bytes) : Content :=
  element (ascii "label") [] (text label ++
    void (ascii "input") [attr (ascii "name") name, attr (ascii "type") kind, attr (ascii "required") []])

/-- A page with a title, what is at the top of it beside the name of the site, and its content. -/
def page (title : Bytes) (top content : Content) : Html.Document where
  language := ascii "en"
  title := title
  head := void (ascii "meta") [attr (ascii "name") (ascii "viewport"), attr (ascii "content") (ascii "width=device-width")] ++
    void (ascii "link") [attr (ascii "rel") (ascii "stylesheet"), attr (ascii "href") (ascii "/style.css")]
  body := element (ascii "header") [] (link (ascii "/") (ascii "Board") ++ top) ++ element (ascii "main") [] content

/-! ## The list -/

/-- One post, as `viewer` sees it, who is `none` if the client has not logged in. Its author can delete it. -/
def article (viewer : Option UserName) (post : Post) : Content :=
  element (ascii "article") [attr (ascii "id") (ascii "post-" ++ Bytes.ofNat post.number)]
    (element (ascii "h2") [] (text post.author) ++
      paragraph (ascii "time") (dateText post.time) ++
      paragraph (ascii "text") post.text ++
      if viewer = some post.author then
        form (ascii "/posts/" ++ Bytes.ofNat post.number ++ ascii "/delete") [] (ascii "Delete")
      else [])

/-- The end of a list: after a full page, a link to the posts that are older than the last one of the page. -/
def after (posts : List Post) : Content :=
  match posts.getLast? with
  | none => paragraph (ascii "end") (ascii "There are no posts here.")
  | some last =>
    if posts.length < pageSize then paragraph (ascii "end") (ascii "There are no older posts.")
    else link (ascii "/?before=" ++ Bytes.ofNat last.number) (ascii "Older posts")

/-- Some posts, with a form for a new one if the client has logged in. -/
def listPage (viewer : Option UserName) (posts : List Post) : Html.Document :=
  let list := posts.flatMap (article viewer) ++ after posts
  match viewer with
  | none => page (ascii "Board") (link (ascii "/login") (ascii "Log in")) list
  | some user =>
    page (ascii "Board") (text user ++ form (ascii "/logout") [] (ascii "Log out"))
      (form (ascii "/posts")
        (textArea [attr (ascii "name") (ascii "text"), attr (ascii "maxlength") (ascii "1000"),
          attr (ascii "rows") (ascii "4"), attr (ascii "aria-label") (ascii "New post"), attr (ascii "required") []] [])
        (ascii "Post") ++ list)

/-! ## The other pages -/

/-- The forms to log in and to register, with a message. -/
def entrancePage (message : Bytes) : Html.Document :=
  let fields := field (ascii "Name") (ascii "name") (ascii "text") ++
    field (ascii "Password") (ascii "password") (ascii "password")
  page (ascii "Log in") []
    (paragraph (ascii "message") message ++
      element (ascii "h2") [] (text (ascii "Log in")) ++
      form (ascii "/login") fields (ascii "Log in") ++
      element (ascii "h2") [] (text (ascii "New here?")) ++
      paragraph (ascii "hint")
        (ascii "A name has up to 64 letters, digits, - and _. A password has at least 8 characters.") ++
      form (ascii "/register") fields (ascii "Register"))

/-- A page that says that something was not done. -/
def messagePage (message : Bytes) : Html.Document := page (ascii "Board") [] (paragraph (ascii "message") message)

end Wandler.Board
