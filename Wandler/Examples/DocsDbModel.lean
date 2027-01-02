/-
The model of examples/docsdb: documents that users log in to read and share, as in `Wandler/Examples/Docs.lean`, with
the accounts of package account.

    POST /login/NAME     the body is the password; the response has the token
    POST /logout         ends the session
    POST /logout-all     ends all sessions of the user
    POST /password/NAME  the body is a form with the passwords `current` and `new`; changes it, and ends all sessions
    GET  /docs/DOC       the document, if the user may read it
    POST /share/DOC      the user whom the body names may read DOC, if the sender may
    POST /unshare/DOC    the reverse

Passwords, tokens and sessions are as in `Wandler/Account/Model.lean`. This file has only what the application adds: who
may read a document, and what it contains. Nobody can register, so the users are those of the database with which the
server starts.

What holds in every run is in the second part: `read_authorized`, `may_read_logged_in` and `no_read_after_logout`. What
clients can see of it is in `Wandler/Examples/DocsDbHistory.lean`.
-/
module

public import Wandler.Account.App
public import Wandler.App.Routes

@[expose] public section

noncomputable section

namespace Wandler.DocsDb

open Perennial
open Account (UserName Password Text Token Seconds)

abbrev DocName : Type := Bytes

/-! ## The state -/

structure State where
  accounts : Account.State
  readers : GMap DocName (List UserName)
  contents : GMap DocName Bytes

/-- The users who may read `doc`. -/
def State.readersOf (state : State) (doc : DocName) : List UserName := (state.readers !! doc).getD []

def State.content (state : State) (doc : DocName) : Bytes := (state.contents !! doc).getD []

/-- Whoever has `token` may read `doc`, when the clock of the node shows `now`. -/
def State.MayRead (state : State) (token : Token) (now : Seconds) (doc : DocName) : Prop :=
  ∃ user : UserName, state.accounts.userAt token now = some user ∧ user ∈ state.readersOf doc

/-! ## The actions -/

inductive Action where
  /-- A login or a logout. -/
  | account (action : Account.Action)
  | read (token : Token) (doc : DocName)
  | share (token : Token) (doc : DocName) (user : UserName)
  | unshare (token : Token) (doc : DocName) (user : UserName)

inductive Result where
  | account (result : Account.Result)
  | content (bytes : Bytes)
  | shared
  | unshared
  /-- Whoever has the token may not read the document, or the password does not fit. -/
  | denied

/-- The action is one on `doc` by whoever has `token`. -/
def Action.IsOn (action : Action) (token : Token) (doc : DocName) : Prop :=
  action = .read token doc ∨ (∃ user, action = .share token doc user) ∨ ∃ user, action = .unshare token doc user

/-- The result when nobody has a session with the token. -/
def Action.refusal : Action → Result
  | .account _ => .account .refused
  | _ => .denied

/-- What the actions do in the state `state`, and who may do them. A user who may read a document may also share it. -/
inductive Step (lifetime : Nat) (state : State) : (action : Action) → (result : Result) → (after : State) → Prop
  | account {action : Account.Action} {result : Account.Result} {after : Account.State} :
      Account.Step lifetime state.accounts action result after →
      Step lifetime state (.account action) (.account result) { state with accounts := after }
  | read {token : Token} {now : Seconds} {doc : DocName} :
      state.MayRead token now doc → Step lifetime state (.read token doc) (.content (state.content doc)) state
  | share {token : Token} {now : Seconds} {doc : DocName} {user : UserName} :
      state.MayRead token now doc →
      Step lifetime state (.share token doc user) .shared
        { state with readers := <[doc := user :: state.readersOf doc]> state.readers }
  | unshare {token : Token} {now : Seconds} {doc : DocName} {user : UserName} :
      state.MayRead token now doc →
      Step lifetime state (.unshare token doc user) .unshared
        { state with readers := <[doc := (state.readersOf doc).filter (· ≠ user)]> state.readers }
  | denied {action : Action} {token : Token} {now : Seconds} {doc : DocName} :
      action.IsOn token doc → ¬ state.MayRead token now doc → Step lifetime state action .denied state
  /-- An action that is refused because the session is over, which ends it for all nodes. -/
  | expired {action : Action} {after : Account.State} :
      Account.Expires state.accounts after →
      Step lifetime state action action.refusal { state with accounts := after }
  /-- The database has failed. -/
  | unavailable {action : Action} : Step lifetime state action (.account .unavailable) state

/-! ## The responses -/

def Result.response (isSecure : Bool) (lifetime : Nat) : Result → Response
  | .account result => result.response isSecure lifetime
  | .content bytes => { status := 200, body := bytes }
  | .shared => { status := 200, body := ascii "Shared\n" }
  | .unshared => { status := 200, body := ascii "Unshared\n" }
  | .denied => { status := 403, body := ascii "Forbidden\n" }

def badName : Response := { status := 400, body := ascii "Bad user name\n" }

/-! ## What a request does -/

section app
variable (isSecure : Bool) (lifetime : Nat)

/-- Act once, and answer with the result. -/
abbrev act (action : Action) : Procedure Action Result :=
  .perform action fun result => .respond (result.response isSecure lifetime)

/-- The routes, and what each does. The token is that of the request (`Account.tokenOf`). A `share` is the only request
whose text is kept as a key, so the text has to be a name: 1 to 64 letters, digits, `-` and `_`. -/
def routes : List (Route (RouteProcedure Action Result)) :=
  [ { method := ascii "POST"
      pattern := [.constant (ascii "login"), .named (ascii "user")]
      handler := fun request values =>
        act isSecure lifetime (.account (.login (segmentOf values (ascii "user")) request.body)) },
    { method := ascii "POST"
      pattern := [.constant (ascii "logout")]
      handler := fun request _ => act isSecure lifetime (.account (.logout (Account.tokenOf request))) },
    { method := ascii "POST"
      pattern := [.constant (ascii "logout-all")]
      handler := fun request _ => act isSecure lifetime (.account (.logoutAll (Account.tokenOf request))) },
    { method := ascii "POST"
      pattern := [.constant (ascii "password"), .named (ascii "user")]
      handler := fun request values =>
        if Account.minPassword ≤ (Account.formValue request (ascii "new")).length then
          act isSecure lifetime (.account (.changePassword (segmentOf values (ascii "user"))
            (Account.formValue request (ascii "current")) (Account.formValue request (ascii "new"))))
        else .respond Account.badNewPassword },
    { method := ascii "GET"
      pattern := [.constant (ascii "docs"), .named (ascii "doc")]
      handler := fun request values =>
        act isSecure lifetime (.read (Account.tokenOf request) (segmentOf values (ascii "doc"))) },
    { method := ascii "POST"
      pattern := [.constant (ascii "share"), .named (ascii "doc")]
      handler := fun request values =>
        if IsName request.body then
          act isSecure lifetime (.share (Account.tokenOf request) (segmentOf values (ascii "doc")) request.body)
        else .respond badName },
    { method := ascii "POST"
      pattern := [.constant (ascii "unshare"), .named (ascii "doc")]
      handler := fun request values =>
        act isSecure lifetime (.unshare (Account.tokenOf request) (segmentOf values (ascii "doc")) request.body) } ]

/-- The application, which starts in the state `initial`. -/
abbrev app (initial : State) : App where
  State := State
  Action := Action
  Result := Result
  initial := initial
  step := Step lifetime
  procedure := routedProcedure (routes isSecure lifetime)

end app

/-! ## It has accounts -/

section runs
variable {isSecure : Bool} {lifetime : Nat} {initial : State}

def hasAccounts (isSecure : Bool) (lifetime : Nat) (initial : State) :
    (app isSecure lifetime initial).HasAccounts lifetime where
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
    | denied isOn _ => subst isOwn; rcases isOn with h | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
    | _ => cases isOwn
  others {state after did got} notOwn step := by
    cases step with
    | account _ => exact absurd rfl (notOwn _)
    | expired expires => exact .inl expires
    | _ => exact .inr rfl
  environment change := change.elim

/-! ## What a request may do -/

/-- The request asks to change the password of `user` from `current` to `next`. -/
def AsksChange (request : Request) (user : UserName) (current next : Password) : Prop :=
  request.method = ascii "POST" ∧ request.pathSegments = some [ascii "password", user] ∧
    current = Account.formValue request (ascii "current") ∧ next = Account.formValue request (ascii "new")

/-- The actions of a request are those that its method, its path and its body ask for, with the token that came with it.
None is a registration. -/
def Asks (request : Request) : Action → Prop
  | .account (.register _ _) => False
  | .account (.login user password) => request.method = ascii "POST" ∧
      request.pathSegments = some [ascii "login", user] ∧ request.body = password
  | .account (.logout token) => request.method = ascii "POST" ∧ request.pathSegments = some [ascii "logout"] ∧
      token = Account.tokenOf request
  | .account (.logoutAll token) => request.method = ascii "POST" ∧
      request.pathSegments = some [ascii "logout-all"] ∧ token = Account.tokenOf request
  | .account (.changePassword user current next) => AsksChange request user current next
  | .read token doc => request.method = ascii "GET" ∧ request.pathSegments = some [ascii "docs", doc] ∧
      token = Account.tokenOf request
  | .share token doc user => request.method = ascii "POST" ∧ request.pathSegments = some [ascii "share", doc] ∧
      token = Account.tokenOf request ∧ request.body = user
  | .unshare token doc user => request.method = ascii "POST" ∧
      request.pathSegments = some [ascii "unshare", doc] ∧ token = Account.tokenOf request ∧ request.body = user

/-- A request takes one action, or is answered without one. -/
theorem procedure_cases (request : Request) :
    (∃ action, routedProcedure (routes isSecure lifetime) request = act isSecure lifetime action ∧
      Asks request action) ∨
    ∃ response, routedProcedure (routes isSecure lifetime) request = .respond response ∧
      (response = badName ∨ response = Account.badNewPassword ∨ IsMuxResponse response) := by
  rcases routedProcedure_cases (routes isSecure lifetime) request with
    ⟨route, mem, values, ⟨method, segments, path, isMatch, rfl⟩, does⟩ | ⟨response, own, does⟩
  · rw [does]
    simp only [routes, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨user, rfl, -, value⟩ := Pattern.matches_constant_named isMatch
      dsimp only; rw [value]
      exact .inl ⟨_, rfl, method, path, rfl⟩
    · obtain rfl := Pattern.matches_constant isMatch
      exact .inl ⟨_, rfl, method, path, rfl⟩
    · obtain rfl := Pattern.matches_constant isMatch
      exact .inl ⟨_, rfl, method, path, rfl⟩
    · obtain ⟨user, rfl, -, value⟩ := Pattern.matches_constant_named isMatch
      dsimp only; rw [value]
      split
      · exact .inl ⟨_, rfl, method, path, rfl, rfl⟩
      · exact .inr ⟨_, rfl, .inr (.inl rfl)⟩
    all_goals
      obtain ⟨doc, rfl, -, value⟩ := Pattern.matches_constant_named isMatch
      dsimp only; rw [value]
    · exact .inl ⟨_, rfl, method, path, rfl⟩
    · split
      · exact .inl ⟨_, rfl, method, path, rfl, rfl⟩
      · exact .inr ⟨_, rfl, .inl rfl⟩
    · exact .inl ⟨_, rfl, method, path, rfl, rfl⟩
  · exact .inr ⟨response, does, .inr (.inr own)⟩

theorem procedure_asks (request : Request) :
    (routedProcedure (routes isSecure lifetime) request).AllActions (Asks request) := by
  rcases procedure_cases request with ⟨action, does, asks⟩ | ⟨response, does, -⟩
  · rw [does]; exact ⟨asks, fun _ => trivial⟩
  · rw [does]; trivial

/-! ## What holds in every run -/

/-- Authorization: a read that succeeded had the permission at that moment, and got the content that the document had at
that moment. -/
theorem read_authorized {earlier later : List (TraceItem (app isSecure lifetime initial))} {finalState : State}
    {pending : (app isSecure lifetime initial).Pending} {requestId : ReqId} {token : Token} {doc : DocName}
    {bytes : Bytes} {stateBefore : State}
    (run : (app isSecure lifetime initial).Run
      (earlier ++ .action requestId (.read token doc) (.content bytes) stateBefore :: later) finalState pending) :
    ∃ now, stateBefore.MayRead token now doc ∧ bytes = stateBefore.content doc := by
  obtain ⟨_, _, _, _, _, step⟩ := run.at_action
  cases step with
  | read may => exact ⟨_, may, rfl⟩

/-- The text that the password of `user` has to fit, after the actions of `trace`, is one of these: the one that the
database had at the start, or one that somebody has made for a new password, who sent with it a password that fits an
earlier one. So whoever knows none of these passwords cannot make one. -/
inductive TextOf (user : UserName) (trace : List (TraceItem (app isSecure lifetime initial))) : Text → Prop
  | start {text : Text} : initial.accounts.texts !! user = some text → TextOf user trace text
  | changed {former text : Text} {requestId : ReqId} {current next : Password} {stateBefore : State} :
      TextOf user trace former → Secret.fits former current = true →
      .action requestId (.account (.changePassword user current next)) (.account .changed) stateBefore ∈ trace →
      Secret.fits text next = true → TextOf user trace text

theorem TextOf.append {user : UserName} {trace : List (TraceItem (app isSecure lifetime initial))} {text : Text}
    (textOf : TextOf user trace text) (more : List (TraceItem (app isSecure lifetime initial))) :
    TextOf user (trace ++ more) text := by
  induction textOf with
  | start has => exact .start has
  | changed _ fits mem fitsNext ih => exact .changed ih fits (List.mem_append_left _ mem) fitsNext

/-- A user who could read `doc` from the start has logged in, with the right password (`TextOf`). -/
def ReaderLoggedIn (doc : DocName) (trace : List (TraceItem (app isSecure lifetime initial))) : Prop :=
  ∃ (requestId : ReqId) (user : UserName) (password : Password) (text : Text) (result : Result) (stateBefore : State),
    user ∈ initial.readersOf doc ∧ TextOf user trace text ∧ Secret.fits text password = true ∧
    .action requestId (.account (.login user password)) result stateBefore ∈ trace

theorem ReaderLoggedIn.append {doc : DocName} {trace : List (TraceItem (app isSecure lifetime initial))}
    (loggedIn : ReaderLoggedIn doc trace) (more : List (TraceItem (app isSecure lifetime initial))) :
    ReaderLoggedIn doc (trace ++ more) := by
  obtain ⟨i, user, password, text, result, before, reader, hasText, fits, mem⟩ := loggedIn
  exact ⟨i, user, password, text, result, before, reader, hasText.append more, fits, List.mem_append_left _ mem⟩

variable {trace : List (TraceItem (app isSecure lifetime initial))} {state : State}
  {pending : (app isSecure lifetime initial).Pending}

/-- Every text in the database is one of `TextOf`. -/
theorem text_of (run : (app isSecure lifetime initial).Run trace state pending) {user : UserName} {text : Text}
    (hasText : state.accounts.texts !! user = some text) : TextOf user trace text := by
  induction trace using snocInduction generalizing state pending text with
  | nil =>
    generalize hU : ([] : List (TraceItem (app isSecure lifetime initial))) = U at run
    cases run with
    | start => exact .start hasText
    | _ => simp at hU
  | snoc trace item ih =>
    obtain ⟨before, _, runBefore, hasText | ⟨i, password, did, got, rfl, sets, fits, step⟩⟩ :=
      (hasAccounts isSecure lifetime initial).text_from_item run hasText
    · exact (ih runBefore hasText).append _
    cases sets with
    | register =>
      obtain ⟨_, -, asks⟩ := run.action_allowed procedure_asks (List.mem_append_right trace (List.mem_singleton.2 rfl))
      exact asks.elim
    | changePassword =>
      obtain ⟨⟨former, hasFormer, fitsFormer⟩, -⟩ := step.changed
      exact .changed ((ih runBefore hasFormer).append _) fitsFormer
        (List.mem_append_right trace (List.mem_singleton.2 rfl)) fits

/-- Authentication: whoever is taken for a user comes with a token from a login as this user, with the right password
(`TextOf`). -/
theorem user_logged_in (run : (app isSecure lifetime initial).Run trace state pending)
    (noSessions : ∀ digest, initial.accounts.sessions !! digest = none) {token : Token} {now : Seconds}
    {user : UserName} (isUser : state.accounts.userAt token now = some user) :
    ∃ (requestId : ReqId) (password : Password) (text : Text) (result : Result) (stateBefore : State),
      TextOf user trace text ∧ Secret.fits text password = true ∧
      .action requestId (.account (.login user password)) result stateBefore ∈ trace := by
  rcases (hasAccounts isSecure lifetime initial).logged_in run isUser with
    ⟨_, _, _, session⟩ | ⟨i, password, text, _, _, _, before, mem, hasText, fits, _, _⟩
  · exact nomatch (noSessions _).symm.trans session
  refine ⟨i, password, text, _, before, ?_, fits, mem⟩
  obtain ⟨past, rest, rfl⟩ := List.append_of_mem mem
  obtain ⟨_, _, _, run, -, -⟩ := run.at_action
  exact (text_of run hasText).append _

/-- Until a reader logs in, nobody gets a permission for `doc`. -/
theorem readers_or_loggedIn (run : (app isSecure lifetime initial).Run trace state pending)
    (noSessions : ∀ digest, initial.accounts.sessions !! digest = none) (doc : DocName) :
    ReaderLoggedIn doc trace ∨ ∀ user ∈ state.readersOf doc, user ∈ initial.readersOf doc := by
  induction trace using snocInduction generalizing state pending with
  | nil =>
    generalize hU : ([] : List (TraceItem (app isSecure lifetime initial))) = U at run
    cases run with
    | start => exact .inr fun _ reader => reader
    | _ => simp at hU
  | snoc trace item ih =>
    obtain ⟨before, _, run, moves⟩ := run.snoc
    rcases ih run with loggedIn | readers
    · exact .inl (loggedIn.append _)
    have may {token : Token} {now : Seconds} (may : State.MayRead before token now doc) : ReaderLoggedIn doc trace := by
      obtain ⟨user, isUser, reader⟩ := may
      obtain ⟨i, password, text, result, s, hasText, fits, mem⟩ := user_logged_in run noSessions isUser
      exact ⟨i, user, password, text, result, s, readers user reader, hasText, fits, mem⟩
    have insert (other : DocName) (users : List UserName) {token : Token} {now : Seconds}
        (isMay : State.MayRead before token now other) :
        ReaderLoggedIn doc (trace ++ [item]) ∨
          ∀ user ∈ State.readersOf { before with readers := <[other := users]> before.readers } doc,
            user ∈ initial.readersOf doc := by
      by_cases same : other = doc
      · subst same; exact .inl ((may isMay).append _)
      · refine .inr fun user reader => readers user ?_
        unfold State.readersOf at reader ⊢
        rwa [GMap.lookup_insert_ne _ _ same] at reader
    cases item with
    | http _ => cases moves; exact .inr readers
    | environment _ _ => exact moves.2.2.elim
    | action i did got _ =>
      obtain ⟨rfl, step⟩ := moves
      cases step with
      | share isMay => exact insert _ _ isMay
      | unshare isMay => exact insert _ _ isMay
      | _ => exact .inr readers

/-- Whoever may read a document does so after somebody has logged in who could read it from the start. -/
theorem may_read_logged_in (run : (app isSecure lifetime initial).Run trace state pending)
    (noSessions : ∀ digest, initial.accounts.sessions !! digest = none) {token : Token} {now : Seconds} {doc : DocName}
    (may : state.MayRead token now doc) : ReaderLoggedIn doc trace := by
  rcases readers_or_loggedIn run noSessions doc with loggedIn | readers
  · exact loggedIn
  obtain ⟨user, isUser, reader⟩ := may
  obtain ⟨i, password, text, result, s, hasText, fits, mem⟩ := user_logged_in run noSessions isUser
  exact ⟨i, user, password, text, result, s, readers user reader, hasText, fits, mem⟩

/-- No document changes. -/
theorem content_initial (run : (app isSecure lifetime initial).Run trace state pending) (doc : DocName) :
    state.content doc = initial.content doc := by
  refine App.Run.stable (trace := []) (fun state : State => state.content doc = initial.content doc)
    (fun _ _ _ _ step same => ?_) (fun _ _ run => ?_) run fun _ _ change _ => change.elim
  · cases step <;> exact same
  · generalize hU : ([] : List (TraceItem (app isSecure lifetime initial))) = U at run
    cases run with
    | start => rfl
    | _ => simp at hU

/-- Revocation: after a logout, be it from one session or from all, nobody may read anything with the token. -/
theorem no_read_after_logout {before later : List (TraceItem (app isSecure lifetime initial))} {stateBefore : State}
    {requestId : ReqId} {token : Token} {action : Account.Action}
    (isLogout : action = .logout token ∨ action = .logoutAll token)
    (run : (app isSecure lifetime initial).Run
      (before ++ .action requestId (.account action) (.account .loggedOut) stateBefore :: later) state pending)
    (now : Seconds) (doc : DocName) : ¬ state.MayRead token now doc := by
  rintro ⟨user, isUser, -⟩
  have noUser : state.accounts.userAt token now = none := by
    rcases isLogout with rfl | rfl
    · exact (hasAccounts isSecure lifetime initial).no_user_after_logout run now
    · obtain ⟨_, _, _, _, _, step⟩ := run.at_action
      cases step with
      | account step =>
        cases step with
        | logoutAll wasUser =>
          exact (hasAccounts isSecure lifetime initial).no_user_after_logoutAll run wasUser wasUser now
  rw [noUser] at isUser; cases isUser

end runs

end Wandler.DocsDb
