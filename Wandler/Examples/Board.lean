/-
The model of examples/board: a board on which users write posts that everybody can read, for a browser.

    GET  /                      the newest posts, with a form for a new one if the client has logged in
    GET  /?before=N             the newest posts with a number less than N
    GET  /login                 a form to log in, and one to register
    POST /login                 logs in: the form has name and password
    POST /register              makes an account: the form has name and password
    POST /logout                ends the session
    POST /posts                 writes a post: the form has text
    POST /posts/NUMBER/delete   deletes the post NUMBER, if the client has logged in as its author
    GET  /style.css             how the pages look
    GET  /health                200 or 503: whether a load balancer should send requests here

Passwords, tokens and sessions are as in `Wandler/Account/Model.lean`, and the pages are in
`Wandler/Examples/BoardPages.lean`. Each request takes at most one action, which is one step.

This file is the rest of the model, and has no proofs. What clients can rely on is stated in
`Wandler/Examples/BoardGuarantees.lean`.
-/
module

public import Wandler.Account.App
public import Wandler.App.Routes
public import Wandler.Examples.BoardPages
public import Wandler.Http.Browser
public import Wandler.Http.Static
public import Wandler.Json.Http

@[expose] public section

noncomputable section

namespace Wandler.Board

open Account (UserName Password Token Seconds)

/-! ## The state -/

structure State where
  accounts : Account.State := {}
  /-- The posts that are not deleted, the newest first. -/
  posts : List Post := []
  /-- How many posts were ever written. No two posts have one number, also if the first is deleted. -/
  written : Nat := 0

/-- More than the number of any post. -/
abbrev numbers : Nat := 10 ^ 16

/-- The newest posts that have a number less than `before`. -/
def State.page (state : State) (before : Nat) : List Post :=
  (state.posts.filter fun post => post.number < before).take pageSize

/-! ## The actions -/

inductive Action where
  /-- A registration, a login or a logout. -/
  | account (action : Account.Action)
  | list (token : Token) (before : Nat)
  | post (token : Token) (text : Bytes)
  | delete (token : Token) (number : Nat)
  | health

inductive Result where
  | account (result : Account.Result)
  /-- `viewer` is the user who has logged in, if there is one. -/
  | listed (viewer : Option UserName) (posts : List Post)
  | posted
  | deleted
  /-- There is no post with this number. -/
  | missing
  /-- Somebody else has written the post. -/
  | notOwn
  /-- Nobody has logged in. -/
  | noSession
  | healthy (isServing : Bool)

/-- The result of an action that comes with the token of a session which is over. -/
def Action.refusal : Action → Result
  | .account _ => .account .refused
  | _ => .noSession

/-- What the actions do in the state `state`. `now` is what the clock of the server showed. -/
inductive Step (lifetime : Nat) (state : State) : (action : Action) → (result : Result) → (after : State) → Prop
  | account {action : Account.Action} {result : Account.Result} {after : Account.State} :
      Account.Step lifetime state.accounts action result after →
      Step lifetime state (.account action) (.account result) { state with accounts := after }
  | list {token : Token} {before : Nat} {now : Seconds} :
      Step lifetime state (.list token before) (.listed (state.accounts.userAt token now) (state.page before)) state
  | post {token : Token} {text : Bytes} {now : Seconds} {author : UserName} :
      state.accounts.userAt token now = some author → state.written + 1 < numbers →
      Step lifetime state (.post token text) .posted
        { state with
          posts := ⟨state.written + 1, author, now, text⟩ :: state.posts
          written := state.written + 1 }
  | delete {token : Token} {now : Seconds} {post : Post} :
      state.accounts.userAt token now = some post.author → post ∈ state.posts →
      Step lifetime state (.delete token post.number) .deleted { state with posts := state.posts.filter (· ≠ post) }
  | missing {token : Token} {now : Seconds} {user : UserName} {number : Nat} :
      state.accounts.userAt token now = some user → (∀ post ∈ state.posts, post.number ≠ number) →
      Step lifetime state (.delete token number) .missing state
  | notOwn {token : Token} {now : Seconds} {user : UserName} {post : Post} :
      state.accounts.userAt token now = some user → post ∈ state.posts → post.author ≠ user →
      Step lifetime state (.delete token post.number) .notOwn state
  | noSession {action : Action} {token : Token} {now : Seconds} :
      (∃ text, action = .post token text) ∨ (∃ number, action = .delete token number) →
      state.accounts.userAt token now = none → Step lifetime state action .noSession state
  /-- A session is over, and ends for all servers. -/
  | expired {action : Action} {after : Account.State} :
      Account.Expires state.accounts after →
      Step lifetime state action action.refusal { state with accounts := after }
  | health {isServing : Bool} : Step lifetime state .health (.healthy isServing) state
  /-- The database has failed. -/
  | unavailable {action : Action} : Step lifetime state action (.account .unavailable) state

/-! ## The responses -/

/-- The browser goes to the newest posts. -/
def toList : Response := .seeOther (ascii "/")

/-- The response to an action on accounts. A login gives the cookie with the token. Who logs out without a session gets the
same answer as with one. -/
def accountResponse (isSecure : Bool) : Account.Action → Account.Result → Response
  | _, .registered => .html 201 (entrancePage (ascii "You are registered, and can log in now."))
  | _, .taken => .html 409 (entrancePage (ascii "Somebody has this name already."))
  | _, .issued token _ _ => { toList with fields := toList.fields ++ [Account.sessionCookie isSecure token] }
  | .login _ _, .refused => .html 403 (entrancePage (ascii "The name or the password is wrong."))
  | _, .limited =>
    .html 429 (entrancePage (ascii "Too many passwords for this name were wrong. Please try again in a minute."))
  | _, .refused => toList
  | _, .loggedOut => toList
  -- No route of the board changes a password.
  | _, .changed => toList
  | _, .unavailable => .html 503 (messagePage (ascii "This did not work. Please try again."))

def noPost : Response := .html 404 (messagePage (ascii "There is no such post."))

/-- The response to a request that took `action`, with `result`. -/
def response (isSecure : Bool) (action : Action) : Result → Response
  | .account result =>
    match action with
    | .account action => accountResponse isSecure action result
    | _ => .html 503 (messagePage (ascii "This did not work. Please try again."))
  | .listed viewer posts => .html 200 (listPage viewer posts)
  | .posted => toList
  | .deleted => toList
  | .missing => noPost
  | .notOwn => .html 403 (messagePage (ascii "Somebody else has written this post."))
  | .noSession => .html 403 (entrancePage (ascii "Log in first."))
  | .healthy isServing => healthResponse isServing

def badAddress : Response := .html 400 (messagePage (ascii "This address has no posts."))
def badAccount : Response := .html 400 (entrancePage (ascii "This name or this password cannot be used."))
def badText : Response := .html 400 (messagePage (ascii "A post has from 1 to 1000 characters."))

/-! ## What a request does -/

/-- The value of a field of the form that the request has sent, or `[]` if there is none. -/
def formValue (request : Request) (name : Bytes) : Bytes := segmentOf (request.form.getD []) name

/-- What `?before=N` says. Without it the page has the newest posts. -/
def beforeOf (request : Request) : Option Nat := do
  let params ← request.query
  numberOf params (ascii "before") (otherwise := numbers) (most := numbers)

/-- A text that a post can have. -/
def IsPostText (text : Bytes) : Prop := text ≠ [] ∧ text.length ≤ 3000

instance (text : Bytes) : Decidable (IsPostText text) := by unfold IsPostText; infer_instance

section app
variable (isSecure : Bool) (lifetime : Nat) (sheet : StaticFile)

/-- Act once, and answer with the result. -/
abbrev act (action : Action) : Procedure Action Result :=
  .perform action fun result => .respond (response isSecure action result)

/-- The routes, and what each does. The token is that of the request (`Account.tokenOf`). Each route that changes something
has a guard: see `guarded`. -/
def routes : List (Route (RouteProcedure Action Result)) :=
  [ { method := ascii "GET"
      pattern := [.constant []]
      handler := fun request _ =>
        match beforeOf request with
        | some before => act isSecure (.list (Account.tokenOf request) before)
        | none => .respond badAddress },
    { method := ascii "GET"
      pattern := [.constant (ascii "login")]
      handler := fun _ _ => .respond (.html 200 (entrancePage [])) },
    { method := ascii "POST"
      pattern := [.constant (ascii "login")]
      handler := guarded fun request _ =>
        act isSecure (.account (.login (formValue request (ascii "name")) (formValue request (ascii "password")))) },
    { method := ascii "POST"
      pattern := [.constant (ascii "register")]
      handler := guarded fun request _ =>
        if Account.IsAccount (formValue request (ascii "name")) (formValue request (ascii "password")) then
          act isSecure
            (.account (.register (formValue request (ascii "name")) (formValue request (ascii "password"))))
        else .respond badAccount },
    { method := ascii "POST"
      pattern := [.constant (ascii "logout")]
      handler := guarded fun request _ => act isSecure (.account (.logout (Account.tokenOf request))) },
    { method := ascii "POST"
      pattern := [.constant (ascii "posts")]
      handler := guarded fun request _ =>
        if IsPostText (formValue request (ascii "text")) then
          act isSecure (.post (Account.tokenOf request) (formValue request (ascii "text")))
        else .respond badText },
    { method := ascii "POST"
      pattern := [.constant (ascii "posts"), .named (ascii "number"), .constant (ascii "delete")]
      handler := guarded fun request values =>
        match (segmentOf values (ascii "number")).toNat?.filter (· ≤ numbers) with
        | some number => act isSecure (.delete (Account.tokenOf request) number)
        | none => .respond noPost },
    { method := ascii "GET"
      pattern := [.constant (ascii "style.css")]
      handler := fun request _ => .respond (sheet.response request) },
    { method := ascii "GET"
      pattern := [.constant (ascii "health")]
      handler := fun _ _ => act isSecure .health } ]

/-- The application. At first there are no users and no posts. -/
abbrev app : App where
  State := State
  Action := Action
  Result := Result
  initial := {}
  step := Step lifetime
  procedure := routedProcedure (routes isSecure sheet)

/-- Where the model has the accounts of package account. -/
def hasAccounts : (app isSecure lifetime sheet).HasAccounts lifetime where
  accounts := State.accounts
  action := .account
  result := .account
  result_injective same := by cases same; rfl
  own {state after did got} step := by
    generalize isOwn : Action.account did = action at step
    cases step with
    | account step => cases isOwn; exact ⟨_, rfl, .inl step⟩
    | expired expires => cases isOwn; exact ⟨_, rfl, .inr ⟨rfl, expires⟩⟩
    | unavailable => exact ⟨_, rfl, .inl .unavailable⟩
    | noSession needs _ => subst isOwn; rcases needs with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
    | _ => cases isOwn
  others {state after did got} notOwn step := by
    cases step with
    | account _ => exact absurd rfl (notOwn _)
    | expired expires => exact .inl expires
    | _ => exact .inr rfl
  environment change := change.elim

end app

end Wandler.Board
