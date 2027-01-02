/-
What the users of `cmd/board` can rely on, in every execution of any number of its processes that use one database,
which may crash and start again at any time.

This file is for readers who want to know what was proved. Each theorem speaks only of requests and of answers that
clients see. Its words are defined in the first section of `Wandler/Examples/BoardHistory.lean`, and the pages in
`Wandler/Examples/BoardPages.lean`.

What the theorems assume:

* `execution`: clients and the program have done what `history` says, by the operational semantics of Go, of the network
  and of the database (`DbNodesExecution`, `Wandler/Kv/Nodes.lean`). `seen history` is the same in terms of HTTP: requests
  that arrived, and responses that left whole, at all nodes together.
* `opens`: when the program first starts, the database has no accounts and no posts.

What the theorems say:

* `posts_are_text`: who reads the HTML of a list, by the grammar of `Wandler/Html/Whatwg.lean`, finds the page of some
  posts, and nothing else. What users have written is in this page only as text: no post adds an element, an attribute
  or a script.
* `posts_were_asked`: every post on a page was sent in a form, with a token from a login as the user who is shown as
  its author, and not on a page of another site.
* `posted_posts_stay`: once a client was told that its post is written, everyone who begins to read the list later finds
  it under the name of the user who sent it, whichever nodes answer, and whatever crashed in between, unless its author has
  asked to delete it. It is a new article, and not an older one with the same text.
* `only_authors_delete`: if a post was on a page, and is not in a list that a client began to read later, then a request to
  delete it arrived that has a token from a login as its author, and that no page of another site has made.
* `other_sites_change_nothing`: if a page of another site makes a browser send a form or another POST request, all that
  clients see besides this request and its answer is what they could also see if it had never been sent. That holds
  also if the browser sends the cookie of a user who has logged in. `Request.IsFromPage` (`Wandler/Http/Browser.lean`)
  says what is believed of browsers.

What they do not say: that a request is answered, or answered with 200. A server may answer 503 at any time. That nobody
can guess a token, or read it on its way, is in no theorem: this server speaks HTTP, and belongs behind a proxy that
speaks HTTPS. What a browser does with a page beyond reading it, such as how it uses the style sheet, is not modelled.
-/
module

public import Wandler.Examples.BoardHistory
public import Wandler.Examples.BoardServer

@[expose] public section

noncomputable section

namespace Wandler.Board

open Perennial
open Account (UserName)
open Html (shown)
open Perennial.github_com.iasakura.wandler.cmd.board (program Assumptions nodes_serve)

/-- What clients see of the events `history` of the network: requests and responses. -/
def seen (history : List NetEvent) : List Event := httpOf Limits.default history

/-- An empty database is one with which the program can start. -/
theorem opens_empty : Opens ∅ := fun _ _ _ => GMap.lookup_empty _

section executions
attribute [local instance] dbExts dbExtsSemantics dbExtsInterp dbExts_hasTcp dbExts_hasKv
  dbExts_hasSecret dbExts_hasClock dbExts_hasReflect dbExtsCrashInterp

variable [GoGlobalContext] [GoLocalContext] [go.Semantics] [Assumptions]
  {store : KvStore} {history : List NetEvent} {system : DistCfg}

/-- **Posts are text.** The answer with the status 200 to a request for the list is an HTML document that can be read in
only one way, as the page `listPage viewer posts` of at most 20 posts. -/
theorem posts_are_text (execution : DbNodesExecution program store history system) (opens : Opens store)
    {requestId : ReqId} {request : Request} {response : Response} {before : Nat}
    (arrived : .req requestId request ∈ seen history) (sent : .resp requestId response ∈ seen history)
    (isList : IsList request before) (ok : response.status = 200) :
    ∃ (viewer : Option UserName) (posts : List Post), posts.length ≤ pageSize ∧
      ∀ root, Html.IsDocument response.body root ↔ root = (listPage viewer posts).root :=
  list_is_page (nodes_serve execution opens) arrived sent isList ok

/-- **Nothing is made up.** Every article on a page is the text of a form that was sent with a token of its author. -/
theorem posts_were_asked (execution : DbNodesExecution program store history system) (opens : Opens store)
    {requestId : ReqId} {before : Nat} {page : List Article} {article : Article}
    (got : GotPage (seen history) requestId before page) (mem : article ∈ page) :
    ∃ (postId : ReqId) (request : Request) (words : Bytes),
      .req postId request ∈ seen history ∧ IsPosting request words ∧ article.text = shown words ∧
        request.isFromOtherSite = false ∧
        IsTokenOf (isSecure := false) (seen history) (Account.tokenOf request) article.author :=
  article_was_asked (nodes_serve execution opens) got mem

/-- **What was posted stays.** A client that sent a text with `token` was told that its post is written. Later a client, the
same or another, began to read the whole list. Then there is an article with this text, by the user to whom the token
belongs, which was on no page before. It is in the list, or its author has asked to delete it. -/
theorem posted_posts_stay (execution : DbNodesExecution program store history system) (opens : Opens store)
    {postId firstId : ReqId} {token : Account.Token} {words : Bytes} {articles : List Article}
    (told : ToldPosted (seen history) postId token words) (isLater : ArrivesAfter (seen history) firstId postId)
    (got : GotAll (seen history) firstId articles) :
    ∃ article : Article, article.text = shown words ∧
      IsTokenOf (isSecure := false) (seen history) token article.author ∧ IsNew (seen history) postId article ∧
      (article ∈ articles ∨ AuthorDeleted (isSecure := false) (seen history) article) :=
  posted_stays (nodes_serve execution opens) told isLater got

/-- **Only its author deletes a post.** An article was on a page, and is not in a list that a client began to read later.
Then its author has asked to delete it. -/
theorem only_authors_delete (execution : DbNodesExecution program store history system) (opens : Opens store)
    {pageId firstId : ReqId} {before : Nat} {page articles : List Article} {article : Article}
    (was : GotPage (seen history) pageId before page) (mem : article ∈ page)
    (isLater : ArrivesAfter (seen history) firstId pageId) (got : GotAll (seen history) firstId articles)
    (gone : article ∉ articles) : AuthorDeleted (isSecure := false) (seen history) article :=
  (shown_stays (nodes_serve execution opens) was mem isLater got).resolve_left gone

/-- **Other sites change nothing.** A page of the origin `page`, which is not this site, has made a browser send the
request. Then the application also produces what clients see without this request and its answer. -/
theorem other_sites_change_nothing (execution : DbNodesExecution program store history system) (opens : Opens store)
    {requestId : ReqId} {request : Request} {page : Origin} (arrived : .req requestId request ∈ seen history)
    (isPost : request.method = ascii "POST") (isFrom : request.IsFromPage page) (other : ¬ page.IsAt request.host) :
    Perennial.github_com.iasakura.wandler.cmd.board.app.ProducesOnWire (without (seen history) requestId) :=
  other_site_changes_nothing (nodes_serve execution opens) arrived isPost isFrom other

end executions

end Wandler.Board
