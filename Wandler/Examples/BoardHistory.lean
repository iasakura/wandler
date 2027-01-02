/-
What clients of the board can rely on, for the model (`Wandler/Examples/Board.lean`).

The first section has the words in which the theorems speak of requests and answers. The theorems are about every history
that the model produces (`Serves`). That the histories of the program are among them is in
`Wandler/Examples/BoardServer.lean`, and `Wandler/Examples/BoardGuarantees.lean` puts the two together and says what each
theorem means.

The proofs go from an answer to the state in which its request acted (`Wandler/App/Moments.lean`). `Run.kept` follows a
post from there to a later state: it is still there, or its author has deleted it.
-/
module

public import Wandler.App.Before
public import Wandler.App.Pages
public import Wandler.App.Without
public import Wandler.Examples.Board
public import Wandler.Html.Unique

@[expose] public section

noncomputable section

namespace Wandler.Board

open Account (UserName Password Token Seconds)
open Html (shown element text attr Content Node)

/-! ## Words for what clients see -/

section words
variable (isSecure : Bool) (lifetime : Nat) (sheet : StaticFile)

/-- Clients see `history` in one run of the board, which had no users and no posts at first. -/
def Serves (history : List Event) : Prop := Wf history ∧ (app isSecure lifetime sheet).ProducesOnWire history

/-- `GET /?before=N`, which asks for the newest posts with a number less than `before`. Without `before=N` that is
`numbers`, which is more than the number of any post. -/
def IsList (request : Request) (before : Nat) : Prop :=
  request.method = ascii "GET" ∧ request.pathSegments = some [[]] ∧ beforeOf request = some before

/-- `POST /posts`, with a form that has the text. -/
def IsPosting (request : Request) (text : Bytes) : Prop :=
  request.method = ascii "POST" ∧ request.pathSegments = some [ascii "posts"] ∧ formValue request (ascii "text") = text

/-- `POST /posts/NUMBER/delete` -/
def IsDeleting (request : Request) (number : Nat) : Prop :=
  request.method = ascii "POST" ∧
    ∃ digits, request.pathSegments = some [ascii "posts", digits, ascii "delete"] ∧ digits.toNat? = some number

/-- `POST /login`, with a form that has the name and the password. -/
def IsLogin (request : Request) (user : UserName) (password : Password) : Prop :=
  request.method = ascii "POST" ∧ request.pathSegments = some [ascii "login"] ∧
    formValue request (ascii "name") = user ∧ formValue request (ascii "password") = password

/-- What a browser shows of a post. In a text, `shown` has U+FFFD instead of each control character. -/
structure Article where
  number : Nat
  author : Bytes
  time : Bytes
  text : Bytes

def Post.article (post : Post) : Article := ⟨post.number, shown post.author, shown (dateText post.time), shown post.text⟩

/-- A browser that reads `body` finds the page `listPage viewer posts`, and so shows the articles of these posts. The page
has what users have written only as text: see `article`. -/
def Shows (body : Bytes) (articles : List Article) : Prop :=
  ∃ (viewer : Option UserName) (posts : List Post),
    Html.IsDocument body (listPage viewer posts).root ∧ articles = posts.map Post.article

/-- A client got a page of the list, as the answer to the request `requestId`. -/
def GotPage (history : List Event) (requestId : ReqId) (before : Nat) (articles : List Article) : Prop :=
  ∃ (request : Request) (response : Response),
    .req requestId request ∈ history ∧ .resp requestId response ∈ history ∧ IsList request before ∧
      response.status = 200 ∧ Shows response.body articles

/-- A client got the whole list, page by page. The first page is the answer to the request `firstId`. Each other page
begins after the last article of the page before, and the client asked for it when it had that page. The last page has
less than 20 articles. `articles` are those of all these pages together. -/
def GotAll (history : List Event) (firstId : ReqId) (articles : List Article) : Prop :=
  GotPages history (fun requestId before limit (_ : Unit) articles =>
    limit = pageSize ∧ GotPage history requestId before articles) Article.number firstId numbers () articles

/-- A client that has sent `text` with `token` was told that the post is written: the answer to the request `postId` sends
the browser to the list. -/
def ToldPosted (history : List Event) (postId : ReqId) (token : Token) (text : Bytes) : Prop :=
  ∃ (request : Request) (response : Response),
    .req postId request ∈ history ∧ .resp postId response ∈ history ∧ IsPosting request text ∧
      Account.tokenOf request = token ∧ response.status = 303

/-- The article is on no page that a client got before the request `postId` arrived. -/
def IsNew (history : List Event) (postId : ReqId) (article : Article) : Prop :=
  ∀ (pageId : ReqId) (before : Nat) (page : List Article),
    GotPage history pageId before page → ArrivesAfter history postId pageId → article ∉ page

/-- `token` is from a login as `user`: such a request has arrived, and if its answer has left, it has the cookie with the
token. (`token` may be another one with the same SHA-256 as that of the cookie. Nobody knows two such tokens.) -/
def IsTokenOf (history : List Event) (token : Token) (user : UserName) : Prop :=
  ∃ (loginId : ReqId) (login : Request) (password : Password) (issued : Token),
    .req loginId login ∈ history ∧ IsLogin login user password ∧ Secret.digest issued = Secret.digest token ∧
      ∀ response, .resp loginId response ∈ history → Account.sessionCookie isSecure issued ∈ response.fields

/-- The author of the article has asked to delete it, and not on a page of another site. -/
def AuthorDeleted (history : List Event) (article : Article) : Prop :=
  ∃ (deleteId : ReqId) (delete : Request),
    .req deleteId delete ∈ history ∧ IsDeleting delete article.number ∧ delete.isFromOtherSite = false ∧
      IsTokenOf isSecure history (Account.tokenOf delete) article.author

end words

/-! ## Pages -/

theorem text_injective {words other : Bytes} (same : text words = text other) : shown words = shown other := by
  unfold text at same
  generalize shown words = left at *
  generalize shown other = right at *
  clear words other
  induction left generalizing right with
  | nil => cases right with
    | nil => rfl
    | cons _ _ => cases same
  | cons byte left ih => cases right with
    | nil => cases same
    | cons _ right =>
      simp only [List.map_cons, List.cons.injEq, Node.byte.injEq] at same
      rw [same.1, ih right same.2]

/-- The element of a post. -/
def articleNode (viewer : Option UserName) (post : Post) : Node :=
  .element (ascii "article") [attr (ascii "id") (ascii "post-" ++ Bytes.ofNat post.number)]
    (element (ascii "h2") [] (text post.author) ++
      paragraph (ascii "time") (dateText post.time) ++
      paragraph (ascii "text") post.text ++
      if viewer = some post.author then
        form (ascii "/posts/" ++ Bytes.ofNat post.number ++ ascii "/delete") [] (ascii "Delete")
      else [])

theorem article_eq (viewer : Option UserName) (post : Post) : article viewer post = [articleNode viewer post] := rfl

theorem number_shown (number : Nat) : shown (ascii "post-" ++ Bytes.ofNat number) = ascii "post-" ++ Bytes.ofNat number := by
  refine Html.shown_eq fun byte mem => ?_
  rcases List.mem_append.1 mem with mem | mem
  · have all : ∀ byte ∈ ascii "post-", ¬ Html.IsControl byte := by decide +kernel
    exact all _ mem
  · have all : ∀ byte : Byte, Byte.isDigit byte = true → ¬ Html.IsControl byte := by decide +kernel
    exact all _ (Bytes.ofNat_digit mem)

theorem articleNode_injective {viewer other : Option UserName} {post post' : Post}
    (same : articleNode viewer post = articleNode other post') : post.article = post'.article := by
  unfold articleNode at same
  simp only [Node.element.injEq, _root_.true_and, element, paragraph, List.cons_append, List.nil_append, List.cons.injEq,
    List.append_assoc] at same
  obtain ⟨⟨isNumber, -⟩, author, time, words, -⟩ := same
  have isNumber := congrArg Html.Attribute.value isNumber
  have notUrl : ¬ (ascii "id" ∈ Html.urlAttributes) := by decide
  simp only [attr, notUrl, _root_.false_and, ↓reduceIte, number_shown] at isNumber
  have isNumber := List.append_cancel_left isNumber
  unfold Post.article
  have isNumber := congrArg Bytes.toNat? isNumber
  rw [Bytes.toNat?_ofNat, Bytes.toNat?_ofNat] at isNumber
  rw [Option.some.inj isNumber, text_injective author, text_injective time, text_injective words]

def isArticle : Node → Bool
  | .element name _ _ => name = ascii "article"
  | .byte _ => false

theorem articles_of_list (viewer : Option UserName) (posts : List Post) (first : Content)
    (noArticle : first.filter isArticle = []) :
    (first ++ (posts.flatMap (article viewer) ++ after posts)).filter isArticle = posts.map (articleNode viewer) := by
  have last : (after posts).filter isArticle = [] := by
    unfold after
    split
    · rfl
    · split <;> rfl
  rw [List.filter_append, List.filter_append, noArticle, last, List.append_nil, List.nil_append]
  clear last
  induction posts with
  | nil => rfl
  | cons post posts ih => rw [List.flatMap_cons, List.filter_append, ih]; rfl

theorem mapped_same {viewer other : Option UserName} {posts posts' : List Post}
    (same : posts.map (articleNode viewer) = posts'.map (articleNode other)) :
    posts.map Post.article = posts'.map Post.article := by
  induction posts generalizing posts' with
  | nil => cases posts' with
    | nil => rfl
    | cons _ _ => cases same
  | cons post posts ih => cases posts' with
    | nil => cases same
    | cons post' posts' =>
      simp only [List.map_cons, List.cons.injEq] at same ⊢
      exact ⟨articleNode_injective same.1, ih same.2⟩

/-- A browser finds only one list in a page. -/
theorem listPage_injective {viewer other : Option UserName} {posts posts' : List Post}
    (same : (listPage viewer posts).root = (listPage other posts').root) :
    posts.map Post.article = posts'.map Post.article := by
  have main (viewer : Option UserName) (posts : List Post) : ∃ top first : Content, first.filter isArticle = [] ∧
      (listPage viewer posts).root =
        (page (ascii "Board") top (first ++ (posts.flatMap (article viewer) ++ after posts))).root := by
    cases viewer with
    | none => exact ⟨_, [], rfl, rfl⟩
    | some user => exact ⟨_, _, rfl, rfl⟩
  obtain ⟨top, first, isFirst, isPage⟩ := main viewer posts
  obtain ⟨top', first', isFirst', isPage'⟩ := main other posts'
  rw [isPage, isPage'] at same
  simp only [Html.Document.root, page, element, Node.element.injEq, _root_.true_and, List.cons_append, List.nil_append,
    List.cons.injEq, and_true] at same
  have content := congrArg (List.filter isArticle) same.2
  rw [articles_of_list _ _ _ isFirst, articles_of_list _ _ _ isFirst'] at content
  exact mapped_same content

theorem Shows.unique {body : Bytes} {articles others : List Article} (shows : Shows body articles)
    (also : Shows body others) : articles = others := by
  obtain ⟨_, _, is, rfl⟩ := shows
  obtain ⟨_, _, is', rfl⟩ := also
  exact listPage_injective (is.unique is')

/-! ## Requests -/

section requests
variable {isSecure : Bool} {sheet : StaticFile} {request : Request}

theorem routes_unambiguous : Unambiguous (routes isSecure sheet) := of_decide_eq_true rfl

/-- The request asks for the action, and is not of another site if the action changes something. -/
def Asks (request : Request) : Action → Prop
  | .account (.login user password) => IsLogin request user password ∧ request.isFromOtherSite = false
  | .account (.register user password) => Account.IsAccount user password
  | .account (.changePassword _ _ _) => False
  | .post token text =>
    IsPosting request text ∧ Account.tokenOf request = token ∧ request.isFromOtherSite = false
  | .delete token number =>
    IsDeleting request number ∧ Account.tokenOf request = token ∧ request.isFromOtherSite = false
  | _ => True

theorem matches_delete {segments : List Bytes}
    (isMatch : Pattern.matches [.constant (ascii "posts"), .named (ascii "number"), .constant (ascii "delete")] segments) :
    ∃ digits, segments = [ascii "posts", digits, ascii "delete"] ∧
      segmentOf (Pattern.values [.constant (ascii "posts"), .named (ascii "number"), .constant (ascii "delete")] segments)
        (ascii "number") = digits := by
  match segments, isMatch with
  | [first, digits, last], isMatch =>
    simp only [Pattern.matches, PatternSegment.matches] at isMatch
    refine ⟨digits, ?_, ?_⟩
    · simp_all
    · simp [Pattern.values, segmentOf, Param.values]
  | [], isMatch => cases isMatch
  | [_], isMatch => simp [Pattern.matches] at isMatch
  | [_, _], isMatch => simp [Pattern.matches] at isMatch
  | _ :: _ :: _ :: _ :: _, isMatch => simp [Pattern.matches] at isMatch

theorem procedure_asks (request : Request) :
    (routedProcedure (routes isSecure sheet) request).AllActions (Asks request) := by
  have once {action : Action} (asks : Asks request action) :
      (act isSecure action).AllActions (Asks request) := ⟨asks, fun _ => trivial⟩
  have behind {next : Request → List Param → Procedure Action Result} {values : List Param}
      (asks : request.isFromOtherSite = false → (next request values).AllActions (Asks request)) :
      (guarded next request values).AllActions (Asks request) := by
    unfold guarded
    split
    · trivial
    · next own => exact asks (Bool.eq_false_iff.2 own)
  rcases routedProcedure_cases (routes isSecure sheet) request with
    ⟨route, mem, values, ⟨method, segments, path, isMatch, rfl⟩, does⟩ | ⟨response, -, does⟩
  · rw [does]
    simp only [routes, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · dsimp only; split
      · exact once trivial
      · trivial
    · trivial
    · dsimp only
      refine behind fun own => once (action := .account (.login _ _)) ⟨⟨method, ?_, rfl, rfl⟩, own⟩
      rw [path, Pattern.matches_constant isMatch]
    · dsimp only
      refine behind fun own => ?_
      split
      · next isAccount => exact once (action := .account (.register _ _)) isAccount
      · trivial
    · dsimp only
      exact behind fun own => once (action := .account (.logout _)) trivial
    · dsimp only
      refine behind fun own => ?_
      split
      · refine once (action := .post _ _) ⟨⟨method, ?_, rfl⟩, rfl, own⟩
        rw [path, Pattern.matches_constant isMatch]
      · trivial
    · dsimp only
      refine behind fun own => ?_
      split
      · next number isNumber =>
        obtain ⟨digits, rfl, same⟩ := matches_delete isMatch
        rw [same] at isNumber
        exact once (action := .delete _ _) ⟨⟨method, digits, path, (Option.filter_eq_some_iff.1 isNumber).1⟩, rfl, own⟩
      · trivial
    · trivial
    · exact once trivial
  · rw [does]; trivial

/-- What the list does. -/
theorem procedure_list {before : Nat} (isList : IsList request before) :
    routedProcedure (routes isSecure sheet) request = act isSecure (.list (Account.tokenOf request) before) := by
  obtain ⟨method, path, isBefore⟩ := isList
  refine (routedProcedure_only (route := (routes isSecure sheet)[0]'(by simp [routes])) routes_unambiguous path
    (by simp) ?_ ?_).trans ?_
  · simp [routes, Route.matches, Pattern.matches, PatternSegment.matches, method]
  · simp [routes, Route.matches, Pattern.matches, PatternSegment.matches, method, ascii]
  · simp [routes, isBefore]

theorem procedure_posting {words : Bytes} (isPosting : IsPosting request words) :
    routedProcedure (routes isSecure sheet) request =
      if request.isFromOtherSite then .respond crossSite
      else if IsPostText words then act isSecure (.post (Account.tokenOf request) words)
      else .respond badText := by
  obtain ⟨method, path, rfl⟩ := isPosting
  refine (routedProcedure_only (route := (routes isSecure sheet)[5]'(by simp [routes])) routes_unambiguous path
    (by simp) ?_ ?_).trans ?_
  · simp [routes, Route.matches, Pattern.matches, PatternSegment.matches, method]
  · simp [routes, Route.matches, Pattern.matches, PatternSegment.matches, method, ascii]
  · rfl

theorem procedure_login {user : UserName} {password : Password} (isLogin : IsLogin request user password)
    (own : request.isFromOtherSite = false) :
    routedProcedure (routes isSecure sheet) request = act isSecure (.account (.login user password)) := by
  obtain ⟨method, path, rfl, rfl⟩ := isLogin
  refine (routedProcedure_only (route := (routes isSecure sheet)[2]'(by simp [routes])) routes_unambiguous path
    (by simp) ?_ ?_).trans ?_
  · simp [routes, Route.matches, Pattern.matches, PatternSegment.matches, method]
  · simp [routes, Route.matches, Pattern.matches, PatternSegment.matches, method, ascii]
  · simp [routes, guarded, own]

/-- A POST request of another site takes no action. -/
theorem procedure_other_site (isPost : request.method = ascii "POST") (other : request.isFromOtherSite = true) :
    ∃ response, routedProcedure (routes isSecure sheet) request = .respond response := by
  rcases routedProcedure_cases (routes isSecure sheet) request with
    ⟨route, mem, values, ⟨method, segments, path, isMatch, rfl⟩, does⟩ | ⟨response, -, does⟩
  · rw [does]
    have refused (next : Request → List Param → Procedure Action Result) (values : List Param) :
        guarded next request values = .respond crossSite := by unfold guarded; rw [other]; rfl
    have notGet : ¬ ascii "GET" = request.method := by rw [isPost]; decide
    simp only [routes, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact absurd method.symm notGet
      | (dsimp only; exact ⟨_, refused _ _⟩)
  · exact ⟨response, does⟩

end requests

/-! ## Runs -/

section runs
variable {isSecure : Bool} {lifetime : Nat} {sheet : StaticFile} {trace : List (TraceItem (app isSecure lifetime sheet))}
  {history : List Event} {state : State} {pending : (app isSecure lifetime sheet).Pending}

/-- The newest post is the first one, and each has a number of its own. -/
structure Ordered (state : State) : Prop where
  sorted : state.posts.Pairwise fun newer older => older.number < newer.number
  written : ∀ post ∈ state.posts, post.number ≤ state.written
  small : ∀ post ∈ state.posts, post.number < numbers

/-- The state of a run is in order, and users have asked for the posts in it. -/
theorem of_run (run : (app isSecure lifetime sheet).Run trace state pending) :
    Ordered state ∧ ∀ post ∈ state.posts, ∃ (postId : ReqId) (token : Token) (now : Seconds) (before : State),
      .action postId (.post token post.text) .posted before ∈ trace ∧
        before.accounts.userAt token now = some post.author := by
  induction trace using snocInduction generalizing state pending with
  | nil =>
    generalize hU : ([] : List (TraceItem (app isSecure lifetime sheet))) = U at run
    cases run with
    | start => exact ⟨⟨.nil, nofun, nofun⟩, nofun⟩
    | _ => simp at hU
  | snoc trace last ih =>
    obtain ⟨before, _, runBefore, moves⟩ := run.snoc
    obtain ⟨ordered, asked⟩ := ih runBefore
    have asked : ∀ post ∈ before.posts, ∃ (postId : ReqId) (token : Token) (now : Seconds) (earlier : State),
        .action postId (.post token post.text) .posted earlier ∈ trace ++ [last] ∧
          earlier.accounts.userAt token now = some post.author := fun post mem =>
      let ⟨postId, token, now, earlier, here, isUser⟩ := asked post mem
      ⟨postId, token, now, earlier, List.mem_append_left _ here, isUser⟩
    cases last with
    | http _ => cases moves; exact ⟨ordered, asked⟩
    | environment _ _ => exact moves.2.2.elim
    | action requestId action result _ =>
      obtain ⟨rfl, step⟩ := moves
      cases step with
      | @post token words now author isUser few =>
        refine ⟨⟨List.pairwise_cons.2 ⟨fun post mem => Nat.lt_succ_of_le (ordered.written post mem), ordered.sorted⟩,
          fun post mem => ?_, fun post mem => ?_⟩, fun post mem => ?_⟩
        · rcases List.mem_cons.1 mem with rfl | mem
          · exact Nat.le_refl _
          · exact Nat.le_succ_of_le (ordered.written post mem)
        · rcases List.mem_cons.1 mem with rfl | mem
          · exact few
          · exact ordered.small post mem
        · rcases List.mem_cons.1 mem with rfl | mem
          · exact ⟨requestId, token, now, _, List.mem_append_right _ (List.mem_singleton.2 rfl), isUser⟩
          · exact asked post mem
      | delete _ _ =>
        exact ⟨⟨ordered.sorted.sublist List.filter_sublist,
          fun post mem => ordered.written post (List.mem_filter.1 mem).1,
          fun post mem => ordered.small post (List.mem_filter.1 mem).1⟩,
          fun post mem => asked post (List.mem_filter.1 mem).1⟩
      | _ => exact ⟨⟨ordered.sorted, ordered.written, ordered.small⟩, asked⟩

/-- Only its author deletes a post. -/
theorem Step.keeps {after : State} {action : Action} {result : Result} (step : Step lifetime state action result after)
    {post : Post} (mem : post ∈ state.posts) :
    post ∈ after.posts ∨ ∃ (token : Token) (now : Seconds),
      action = .delete token post.number ∧ state.accounts.userAt token now = some post.author := by
  cases step with
  | post _ _ => exact .inl (List.mem_cons_of_mem _ mem)
  | @delete token now other isUser _ =>
    by_cases same : post = other
    · subst same; exact .inr ⟨token, now, rfl, isUser⟩
    · exact .inl (List.mem_filter.2 ⟨mem, decide_eq_true same⟩)
  | _ => exact .inl mem

/-- No number is used again. -/
theorem Step.grows {after : State} {action : Action} {result : Result} (step : Step lifetime state action result after) :
    state.written ≤ after.written := by
  cases step with
  | post _ _ => exact Nat.le_succ _
  | _ => exact Nat.le_refl _

/-- A post that is there at one moment of a run is there at a later one, or its author has deleted it. -/
theorem kept {past rest : List (TraceItem (app isSecure lifetime sheet))} {Wanted : Post → Prop}
    (here : ∀ (state : State) pending, (app isSecure lifetime sheet).Run past state pending →
      ∃ post ∈ state.posts, Wanted post)
    (run : (app isSecure lifetime sheet).Run (past ++ rest) state pending) :
    ∃ post, Wanted post ∧ (post ∈ state.posts ∨
      ∃ (deleteId : ReqId) (token : Token) (now : Seconds) (result : Result) (before : State),
        .action deleteId (.delete token post.number) result before ∈ rest ∧
          before.accounts.userAt token now = some post.author) := by
  induction rest using snocInduction generalizing state pending with
  | nil =>
    rw [List.append_nil] at run
    obtain ⟨post, mem, wanted⟩ := here _ _ run
    exact ⟨post, wanted, .inl mem⟩
  | snoc rest last ih =>
    rw [← List.append_assoc] at run
    obtain ⟨before, _, runBefore, moves⟩ := run.snoc
    obtain ⟨post, wanted, mem | ⟨deleteId, token, now, result, earlier, deleted, isUser⟩⟩ := ih runBefore
    · refine ⟨post, wanted, ?_⟩
      cases last with
      | http _ => cases moves; exact .inl mem
      | environment _ _ => exact moves.2.2.elim
      | action requestId action result _ =>
        obtain ⟨rfl, step⟩ := moves
        refine (step.keeps mem).imp id fun ⟨token, now, isDelete, isUser⟩ => ?_
        subst isDelete
        exact ⟨requestId, token, now, result, _, List.mem_append_right _ (List.mem_singleton.2 rfl), isUser⟩
    · exact ⟨post, wanted, .inr ⟨deleteId, token, now, result, earlier, List.mem_append_left _ deleted, isUser⟩⟩

/-- What the page after `before` has, if it reaches the number of the post. -/
theorem page_has (ordered : Ordered state) {post : Post} (mem : post ∈ state.posts) {before : Nat}
    (inRange : post.number < before)
    (reaches : (state.page before).length < pageSize ∨ ∃ last ∈ state.page before, last.number ≤ post.number) :
    post ∈ state.page before := by
  unfold State.page at *
  have inList : post ∈ state.posts.filter fun post => post.number < before :=
    List.mem_filter.2 ⟨mem, decide_eq_true inRange⟩
  have sorted := ordered.sorted.sublist (List.filter_sublist (p := fun post => decide (post.number < before)))
  generalize state.posts.filter (fun post => decide (post.number < before)) = listed at *
  rcases reaches with short | ⟨last, isLast, less⟩
  · rw [List.length_take] at short
    rw [List.take_of_length_le (by omega)]; exact inList
  · rw [← List.take_append_drop pageSize listed] at inList sorted
    rcases List.mem_append.1 inList with here | later
    · exact here
    · have := (List.pairwise_append.1 sorted).2.2 last isLast post later
      omega

end runs

/-! ## What the pages have -/

theorem page_valid (title : Bytes) {top content : Content} (isTop : Html.valid top = true)
    (isContent : Html.valid content = true) :
    Html.valid (page title top content).head = true ∧ Html.valid (page title top content).body = true := by
  constructor
  · html_valid [page]
  · html_valid [page, link]

theorem article_valid (viewer : Option UserName) (post : Post) : Html.valid (article viewer post) = true := by
  unfold article
  split <;> html_valid [paragraph, form]

theorem after_valid (posts : List Post) : Html.valid (after posts) = true := by
  unfold after
  split
  · html_valid [paragraph]
  · split
    · html_valid [paragraph]
    · html_valid [link]

/-- Who reads the page of the model finds it. -/
theorem listPage_reads (viewer : Option UserName) (posts : List Post) :
    Html.IsDocument (Response.html 200 (listPage viewer posts)).body (listPage viewer posts).root := by
  have list : Html.valid (posts.flatMap (article viewer) ++ after posts) = true :=
    Html.valid_both (Html.valid_flatMap fun post _ => article_valid viewer post) (after_valid posts)
  cases viewer with
  | none =>
    have isPage := page_valid (ascii "Board") (top := link (ascii "/login") (ascii "Log in")) (by html_valid [link]) list
    exact Response.html_reads isPage.1 isPage.2
  | some user =>
    have isPage := page_valid (ascii "Board") (top := text user ++ form (ascii "/logout") [] (ascii "Log out"))
      (by html_valid [form]) (Html.valid_both (content := form (ascii "/posts")
        (Html.textArea [attr (ascii "name") (ascii "text"), attr (ascii "maxlength") (ascii "1000"),
          attr (ascii "rows") (ascii "4"), attr (ascii "aria-label") (ascii "New post"), attr (ascii "required") []] [])
        (ascii "Post")) (by html_valid [form]) list)
    exact Response.html_reads isPage.1 isPage.2

/-! ## From answers to states -/

section answers
variable {isSecure : Bool} {lifetime : Nat} {sheet : StaticFile} {trace : List (TraceItem (app isSecure lifetime sheet))}
  {history : List Event}

theorem not_head {method : Bytes} {request : Request} (same : request.method = method) (other : method ≠ ascii "HEAD") :
    request.method ≠ ascii "HEAD" := same ▸ other

/-- What a request for the list has done, if it has the answer 200: it has read the page in the state `state`. -/
theorem acted_list (explains : (app isSecure lifetime sheet).Explains trace history) {requestId : ReqId}
    {request : Request} {response : Response} {before : Nat} (arrived : .req requestId request ∈ history)
    (sent : .resp requestId response ∈ history) (isList : IsList request before) (ok : response.status = 200) :
    ∃ (viewer : Option UserName) (state : State),
      .action requestId (.list (Account.tokenOf request) before) (.listed viewer (state.page before)) state ∈ trace ∧
        response.body = (Response.html 200 (listPage viewer (state.page before))).body := by
  obtain ⟨result, state, here, status, body⟩ := explains.acted
    (action := .list (Account.tokenOf request) before)
    (respond := Board.response isSecure (.list (Account.tokenOf request) before)) (procedure_list isList) arrived
    (not_head isList.1 (by decide)) sent
  obtain ⟨_, _, _, _, step, _⟩ := explains.at_action here
  rw [ok] at status
  cases step with
  | list => exact ⟨_, state, here, body⟩
  | expired _ => exact absurd status (show ¬ 200 = 403 by omega)
  | unavailable => exact absurd status (show ¬ 200 = 503 by omega)
  | noSession needs _ => rcases needs with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h

/-- What a page shows are posts of one state. -/
theorem acted_page (explains : (app isSecure lifetime sheet).Explains trace history) {requestId : ReqId} {before : Nat}
    {articles : List Article} (got : GotPage history requestId before articles) :
    ∃ (token : Token) (viewer : Option UserName) (state : State),
      .action requestId (.list token before) (.listed viewer (state.page before)) state ∈ trace ∧
        articles = (state.page before).map Post.article := by
  obtain ⟨request, response, arrived, sent, isList, ok, shows⟩ := got
  obtain ⟨viewer, state, here, body⟩ := acted_list explains arrived sent isList ok
  refine ⟨_, viewer, state, here, shows.unique ⟨viewer, _, ?_, rfl⟩⟩
  rw [body]; exact listPage_reads viewer _

/-- Names of users have no control characters. -/
theorem name_shown {user : UserName} (isName : IsName user) : shown user = user := by
  refine Html.shown_eq fun byte mem => ?_
  have all : ∀ byte : Byte, Byte.isAlpha byte ∨ Byte.isDigit byte ∨ byte ∈ ascii "-_" → ¬ Html.IsControl byte := by
    decide +kernel
  exact all byte (isName.2.2 byte mem)

/-- The request of an action in the trace. -/
theorem asked (explains : (app isSecure lifetime sheet).Explains trace history) {requestId : ReqId} {action : Action}
    {result : Result} {state : State} (here : .action requestId action result state ∈ trace) :
    ∃ request : Request, .req requestId request ∈ history ∧ Asks request action := by
  obtain ⟨_, _, run⟩ := explains.run
  obtain ⟨request, arrived, asks⟩ := run.action_allowed (allowed := Asks) procedure_asks here
  exact ⟨request, explains.arrived_iff.2 arrived, asks⟩

/-- The answer to a login that has given a token has the cookie. -/
theorem cookie_sent (explains : (app isSecure lifetime sheet).Explains trace history) {loginId : ReqId} {request : Request}
    {user : UserName} {password : Password} {issued : Token} {isToken : Secret.IsToken issued} {time : Seconds} {state : State}
    (here : .action loginId (.account (.login user password)) (.account (.issued issued isToken time)) state ∈ trace)
    (arrived : .req loginId request ∈ history) (isLogin : IsLogin request user password)
    (own : request.isFromOtherSite = false) {response : Response} (sent : .resp loginId response ∈ history) :
    Account.sessionCookie isSecure issued ∈ response.fields := by
  have notHead := not_head isLogin.1 (by decide)
  have arrived := explains.arrived_iff.1 arrived
  rw [← explains.seen] at sent
  obtain ⟨answer, answered, rfl⟩ := answer_of_sent explains.wf arrived notHead sent
  obtain ⟨_, _, run⟩ := explains.run
  rcases run.acts_once explains.wf (respond := Board.response isSecure (.account (.login user password)))
    (procedure_login isLogin own) arrived here with isPending | ⟨-, isAnswer⟩
  · rw [run.answered_done explains.wf answered] at isPending; cases isPending
  · rw [isAnswer answer answered]
    have inAnswer : Account.sessionCookie isSecure issued ∈ (Board.response isSecure (.account (.login user password))
        (.account (.issued issued isToken time))).fields := List.mem_append_right _ (List.mem_singleton.2 rfl)
    dsimp only
    unfold Response.sentFields
    split
    · exact inAnswer
    · exact List.mem_append_left _ inAnswer

/-- Who is taken for a user has the token of a login as this user. -/
theorem is_user (explains : (app isSecure lifetime sheet).Explains trace history) {requestId : ReqId} {action : Action}
    {result : Result} {state : State} (here : .action requestId action result state ∈ trace) {token : Token} {now : Seconds}
    {user : UserName} (isUser : state.accounts.userAt token now = some user) :
    IsTokenOf isSecure history token user ∧ shown user = user := by
  let has := hasAccounts isSecure lifetime sheet
  obtain ⟨_, _, run⟩ := explains.run
  obtain ⟨past, rest, rfl⟩ := List.append_of_mem here
  obtain ⟨_, _, _, runPast, -⟩ := run.at_action
  rcases has.logged_in runPast isUser with ⟨_, _, _, session⟩ |
    ⟨loginId, password, words, issued, isToken, time, earlier, login, hasText, -, same, -⟩
  · rw [show (has.accounts (app isSecure lifetime sheet).initial).sessions = ∅ from rfl, Perennial.GMap.lookup_empty] at session
    cases session
  · have inTrace := List.mem_append_left
      (.action requestId action result state :: rest) login
    obtain ⟨request, arrived, isLogin, own⟩ := asked explains inTrace
    refine ⟨⟨loginId, request, password, issued, arrived, isLogin, same, fun response sent =>
      cookie_sent explains inTrace arrived isLogin own sent⟩, ?_⟩
    obtain ⟨start, between, rfl⟩ := List.append_of_mem login
    obtain ⟨_, _, _, runStart, -⟩ := runPast.at_action
    rcases has.text_from runStart hasText with
      noText | ⟨registerId, chosen, did, got, before, given, sets, -⟩
    · rw [show (has.accounts (app isSecure lifetime sheet).initial).texts = ∅ from rfl, Perennial.GMap.lookup_empty] at noText
      cases noText
    · cases sets with
      | register =>
        obtain ⟨_, _, isAccount⟩ := asked explains (List.mem_append_left
          (.action requestId action result state :: rest) (List.mem_append_left _ given))
        exact name_shown isAccount.1
      | changePassword =>
        obtain ⟨_, _, never⟩ := asked explains (List.mem_append_left
          (.action requestId action result state :: rest) (List.mem_append_left _ given))
        exact never.elim

/-- If a wanted post is there after one request, one is on the pages that a client gets later, or its author has deleted
it. -/
theorem stays (explains : (app isSecure lifetime sheet).Explains trace history) {firstId laterId : ReqId}
    {number : Nat} {Wanted : Post → Prop} (isNumber : ∀ post, Wanted post → post.number = number)
    {action : Action} {result : Result} {first : State} (here : .action firstId action result first ∈ trace)
    (begins : ∀ state, Step lifetime first action result state → ∃ post ∈ state.posts, Wanted post)
    (small : number < numbers) (later : ArrivesAfter history laterId firstId) {articles : List Article}
    (got : GotAll history laterId articles) :
    ∃ post, Wanted post ∧ (post.article ∈ articles ∨ AuthorDeleted isSecure history post.article) := by
  by_cases deleted : ∃ post, Wanted post ∧ AuthorDeleted isSecure history post.article
  · exact deleted.imp fun _ => And.imp_right .inr
  have wf : Wf history := by rw [← explains.seen]; exact (wf_wire _).2 explains.wf
  obtain ⟨_, mem, post, wanted, rfl⟩ := GotPages.has (less := fun a b => b < a)
    (Wanted := fun item => ∃ post, Wanted post ∧ item = post.article) (key := number) wf
    (fun {requestId before limit _ articles} isPage after inRange reaches => by
      obtain ⟨rfl, isPage⟩ := isPage
      obtain ⟨token, viewer, state, listed, rfl⟩ := acted_page explains isPage
      obtain ⟨_, _, run⟩ := explains.run
      have order := explains.arrivesAfter after
      obtain ⟨past, rest, rfl, isPast, isRest⟩ := run.apart explains.wf order
      obtain ⟨start, between, rfl⟩ := List.append_of_mem (isPast _ _ _ here)
      obtain ⟨more, tail, rfl⟩ := List.append_of_mem (isRest _ _ _ listed)
      have inTrace := fun (item : TraceItem (app isSecure lifetime sheet)) (mem : item ∈ between ++ more) =>
        show item ∈ (start ++ .action firstId action result first :: between) ++
          (more ++ .action requestId (.list token before) (.listed viewer (state.page before)) state :: tail) from
        (List.mem_append.1 mem).elim
          (fun mem => List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ mem)))
          (fun mem => List.mem_append_right _ (List.mem_append_left _ mem))
      obtain ⟨_, _, _, runThere, _⟩ :=
        App.Run.at_action (before := start ++ .action firstId action result first :: between ++ more) (by simpa using run)
      have ordered := (of_run runThere).1
      rw [List.append_cons, List.append_assoc] at runThere
      obtain ⟨post, wanted, isThere | ⟨deleteId, token, now, result, earlier, gone, isUser⟩⟩ :=
        kept (Wanted := Wanted) (fun state pending run => by
          obtain ⟨_, _, _, rfl, step⟩ := run.snoc
          exact begins _ step) runThere
      · obtain rfl := isNumber post wanted
        refine ⟨_, List.mem_map_of_mem (page_has ordered isThere inRange ?_), post, wanted, rfl⟩
        rw [List.length_map] at reaches
        refine reaches.imp id fun ⟨item, mem, less⟩ => ?_
        obtain ⟨last, onPage, rfl⟩ := List.mem_map.1 mem
        exact ⟨last, onPage, Nat.le_of_not_lt less⟩
      · have gone := inTrace _ gone
        obtain ⟨delete, arrived, isDeleting, isToken, own⟩ := asked explains gone
        obtain ⟨isTokenOf, isName⟩ := is_user explains gone isUser
        refine absurd ⟨post, wanted, deleteId, delete, arrived, isDeleting, own, ?_⟩ deleted
        rw [isToken]
        show IsTokenOf isSecure history token (shown post.author)
        rw [isName]; exact isTokenOf) got later small
  exact ⟨post, wanted, .inl mem⟩

/-- A post that is written in the state `state` is on no page that a client got before. -/
theorem new_number (explains : (app isSecure lifetime sheet).Explains trace history) {postId : ReqId} {action : Action}
    {result : Result} {state : State} (here : .action postId action result state ∈ trace) {post : Post}
    (isNumber : post.number = state.written + 1) : IsNew history postId post.article := by
  intro pageId before page got after onPage
  obtain ⟨token, viewer, first, listed, rfl⟩ := acted_page explains got
  obtain ⟨old, onPage, same⟩ := List.mem_map.1 onPage
  have same : old.number = post.number := congrArg Article.number same
  have wasThere := (List.mem_filter.1 (List.mem_of_mem_take onPage)).1
  obtain ⟨_, _, run⟩ := explains.run
  obtain ⟨past, rest, rfl, isPast, isRest⟩ := run.apart explains.wf (explains.arrivesAfter after)
  obtain ⟨start, between, rfl⟩ := List.append_of_mem (isPast _ _ _ listed)
  obtain ⟨more, tail, rfl⟩ := List.append_of_mem (isRest _ _ _ here)
  obtain ⟨_, _, _, runFirst, -⟩ := App.Run.at_action (before := start) (by simpa using run)
  have few := (of_run runFirst).1.written old wasThere
  obtain ⟨_, _, _, runHere, -⟩ := App.Run.at_action
    (before := start ++ .action pageId (.list token before) (.listed viewer (first.page before)) first :: between ++ more)
    (by simpa using run)
  rw [List.append_cons, List.append_assoc] at runHere
  have grown : first.written ≤ state.written :=
    App.Run.stable (A := app isSecure lifetime sheet) (fun state => first.written ≤ state.written)
      (fun _ _ _ _ step least => Nat.le_trans least step.grows)
      (fun _ _ run => by obtain ⟨_, _, _, rfl, step⟩ := run.snoc; exact step.grows) runHere
  omega

end answers

/-! ## What clients see -/

section guarantees
variable {isSecure : Bool} {lifetime : Nat} {sheet : StaticFile} {history : List Event}

theorem list_is_page (serves : Serves isSecure lifetime sheet history) {requestId : ReqId} {request : Request}
    {response : Response} {before : Nat} (arrived : .req requestId request ∈ history)
    (sent : .resp requestId response ∈ history) (isList : IsList request before) (ok : response.status = 200) :
    ∃ (viewer : Option UserName) (posts : List Post), posts.length ≤ pageSize ∧
      ∀ root, Html.IsDocument response.body root ↔ root = (listPage viewer posts).root := by
  obtain ⟨trace, explains⟩ := serves.2.explained serves.1
  obtain ⟨viewer, state, -, body⟩ := acted_list explains arrived sent isList ok
  refine ⟨viewer, state.page before, List.length_take_le .., fun root => ?_⟩
  rw [body]
  exact ⟨fun is => is.unique (listPage_reads viewer _), fun is => is ▸ listPage_reads viewer _⟩

theorem shown_stays (serves : Serves isSecure lifetime sheet history) {firstId laterId : ReqId} {before : Nat}
    {page articles : List Article} {article : Article} (shown : GotPage history firstId before page) (mem : article ∈ page)
    (later : ArrivesAfter history laterId firstId) (got : GotAll history laterId articles) :
    article ∈ articles ∨ AuthorDeleted isSecure history article := by
  obtain ⟨trace, explains⟩ := serves.2.explained serves.1
  obtain ⟨token, viewer, state, here, rfl⟩ := acted_page explains shown
  obtain ⟨post, onPage, rfl⟩ := List.mem_map.1 mem
  have mem := (List.mem_filter.1 (List.mem_of_mem_take onPage)).1
  obtain ⟨_, _, _, run, _, _⟩ := explains.at_action here
  have ordered := (of_run run).1
  obtain ⟨_, rfl, stays⟩ := stays explains (Wanted := (· = post)) (fun _ same => same ▸ rfl) here
    (fun after step => by cases step with | list => exact ⟨post, mem, rfl⟩) (ordered.small post mem) later got
  exact stays

theorem posted_stays (serves : Serves isSecure lifetime sheet history) {postId laterId : ReqId} {token : Token}
    {words : Bytes} {articles : List Article} (told : ToldPosted history postId token words)
    (later : ArrivesAfter history laterId postId) (got : GotAll history laterId articles) :
    ∃ article : Article, article.text = shown words ∧ IsTokenOf isSecure history token article.author ∧
      IsNew history postId article ∧ (article ∈ articles ∨ AuthorDeleted isSecure history article) := by
  obtain ⟨trace, explains⟩ := serves.2.explained serves.1
  obtain ⟨request, response, arrived, sent, isPosting, rfl, ok⟩ := told
  have notHead := not_head isPosting.1 (by decide)
  have does := procedure_posting (isSecure := isSecure) (sheet := sheet) isPosting
  by_cases other : request.isFromOtherSite = true
  · rw [ite_eq_left other] at does
    have status := (explains.responded does arrived notHead sent).1
    rw [ok] at status
    exact absurd status (show ¬ 303 = 403 by omega)
  rw [ite_eq_right other] at does
  by_cases isText : IsPostText words
  · rw [ite_eq_left isText] at does
    obtain ⟨result, state, here, status, -⟩ := explains.acted
      (action := .post (Account.tokenOf request) words)
      (respond := Board.response isSecure (.post (Account.tokenOf request) words)) does arrived notHead sent
    obtain ⟨_, _, _, _, step, _⟩ := explains.at_action here
    rw [ok] at status
    cases step with
    | post _ few =>
      obtain ⟨post, ⟨isNumber, rfl, isAuthor⟩, stays⟩ := stays explains
        (Wanted := fun post => post.number = state.written + 1 ∧ post.text = words ∧
          IsTokenOf isSecure history (Account.tokenOf request) post.article.author) (fun _ wanted => wanted.1) here
        (fun after step => by
          cases step with
          | @post _ _ _ author isUser _ =>
            obtain ⟨isTokenOf, isName⟩ := is_user explains here isUser
            refine ⟨_, List.mem_cons_self, rfl, rfl, ?_⟩
            show IsTokenOf isSecure history _ (shown author)
            rw [isName]; exact isTokenOf) few later got
      exact ⟨post.article, rfl, isAuthor, new_number explains here isNumber, stays⟩
    | expired _ => exact absurd status (show ¬ 303 = 403 by omega)
    | unavailable => exact absurd status (show ¬ 303 = 503 by omega)
    | noSession _ _ => exact absurd status (show ¬ 303 = 403 by omega)
  · rw [ite_eq_right isText] at does
    have status := (explains.responded does arrived notHead sent).1
    rw [ok] at status
    exact absurd status (show ¬ 303 = 400 by omega)

theorem article_was_asked (serves : Serves isSecure lifetime sheet history) {requestId : ReqId} {before : Nat}
    {page : List Article} {article : Article} (got : GotPage history requestId before page) (mem : article ∈ page) :
    ∃ (postId : ReqId) (request : Request) (words : Bytes),
      .req postId request ∈ history ∧ IsPosting request words ∧ article.text = shown words ∧
        request.isFromOtherSite = false ∧ IsTokenOf isSecure history (Account.tokenOf request) article.author := by
  obtain ⟨trace, explains⟩ := serves.2.explained serves.1
  obtain ⟨token, viewer, state, here, rfl⟩ := acted_page explains got
  obtain ⟨post, onPage, rfl⟩ := List.mem_map.1 mem
  have mem := (List.mem_filter.1 (List.mem_of_mem_take onPage)).1
  obtain ⟨_, _, run⟩ := explains.run
  obtain ⟨past, rest, rfl⟩ := List.append_of_mem here
  obtain ⟨_, _, _, runPast, -⟩ := run.at_action
  obtain ⟨postId, _, now, earlier, posted, isUser⟩ := (of_run runPast).2 post mem
  have inTrace := List.mem_append_left
    (.action requestId (.list token before) (.listed viewer (state.page before)) state :: rest) posted
  obtain ⟨request, arrived, isPosting, rfl, own⟩ := asked explains inTrace
  obtain ⟨isTokenOf, isName⟩ := is_user explains inTrace isUser
  refine ⟨postId, request, post.text, arrived, isPosting, rfl, own, ?_⟩
  show IsTokenOf isSecure history _ (shown post.author)
  rw [isName]; exact isTokenOf

theorem other_site_changes_nothing (serves : Serves isSecure lifetime sheet history) {requestId : ReqId} {request : Request}
    (arrived : .req requestId request ∈ history) (isPost : request.method = ascii "POST") {page : Origin}
    (isFrom : request.IsFromPage page) (other : ¬ page.IsAt request.host) :
    (app isSecure lifetime sheet).ProducesOnWire (without history requestId) :=
  serves.2.without fun request' arrived' => by
    obtain rfl := req_unique serves.1 arrived arrived'
    exact procedure_other_site isPost (Request.isFromOtherSite_of_page isFrom other)

end guarantees

end Wandler.Board
