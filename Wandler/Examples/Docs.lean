/-
The model of an example application: documents that users log in to read and share.

A client logs in with a name and a password and gets a token, sends the token with later requests,
and logs out. Each document has a list of the users who may read it.

What to read depends on the question. For authentication, authorization and revocation of the
token that an action is given: `DocState`, `DocStep`, `DocSettings` and the theorems. To know that
the token is the one the client sent: also `UsesRequestCredentials`, which every procedure has to
satisfy. To know that a request does what its user wants, and no more: also the procedures.

The theorems are about any choice of procedures and any interleaving of requests. They are plain
Lean: with `ofApp_good`, they hold for a server whose handlers follow the model.

In `docApp settings procedureOf` only requests change the state. In `docApp settings procedureOf
environment` other things do too, such as an administrator, and each theorem says what it assumes of
them. `Wandler/Examples/DocsEnvironment.lean` has examples.
-/
module

public import Perennial.Std.GMap
public import Wandler.App.Routes
public import Wandler.Http.Input
public import Wandler.Http.Request

@[expose] public section

noncomputable section

namespace Wandler.Docs

open Perennial

abbrev UserName : Type := Bytes
abbrev Password : Type := Bytes
abbrev Token : Type := Bytes
abbrev DocName : Type := Bytes

/-! ## The state -/

inductive TokenStatus where
  /-- It was never issued. -/
  | unused
  | valid (user : UserName)
  /-- It was issued, and its user logged out. -/
  | revoked

/-- Finite maps, because ghost state needs countable types, and because the Go code has maps. What a
map does not have is `unused`, or empty. -/
structure DocState where
  tokens : GMap Token TokenStatus
  readers : GMap DocName (List UserName)
  contents : GMap DocName Bytes

def DocState.tokenStatus (state : DocState) (token : Token) : TokenStatus :=
  (state.tokens.lookup token).getD .unused

/-- The users who may read `doc`. -/
def DocState.readersOf (state : DocState) (doc : DocName) : List UserName :=
  (state.readers.lookup doc).getD []

def DocState.content (state : DocState) (doc : DocName) : Bytes :=
  (state.contents.lookup doc).getD []

/-! ## The actions -/

/-- An action other than `login` says who acts by a token. -/
inductive DocAction where
  | login (user : UserName) (password : Password)
  | logout (token : Token)
  | read (token : Token) (doc : DocName)
  | share (token : Token) (doc : DocName) (user : UserName)
  | unshare (token : Token) (doc : DocName) (user : UserName)

inductive DocResult where
  | issued (token : Token)
  | content (bytes : Bytes)
  | done
  | denied

/-- Whoever has `token` may read `doc`. -/
def MayRead (state : DocState) (token : Token) (doc : DocName) : Prop :=
  ∃ user : UserName, state.tokenStatus token = .valid user ∧ user ∈ state.readersOf doc

structure DocSettings where
  /-- Those who have no password cannot log in. -/
  passwordOf : UserName → Option Password
  /-- The name and the password in a request, if it has them. -/
  loginOf : Request → Option (UserName × Password)
  /-- The token that came with a request. -/
  tokenOf : Request → Token
  initial : DocState

/-- What the actions do, and who may do them. A user who may read a document may also share it.

Two results are for the server to choose: which unused token `login` issues, and when an action is
`denied`. The model does not say that the choice is independent of secrets
(`login_may_return_content`), nor that a permitted action succeeds. -/
inductive DocStep (settings : DocSettings) :
    (stateBefore : DocState) → (action : DocAction) → (result : DocResult) →
    (stateAfter : DocState) → Prop
  | login {state : DocState} {user : UserName} {password : Password} {newToken : Token} :
      settings.passwordOf user = some password →
      state.tokenStatus newToken = .unused →
      DocStep settings state (.login user password) (.issued newToken)
        { state with tokens := state.tokens.insert newToken (.valid user) }
  | logout {state : DocState} {token : Token} {user : UserName} :
      state.tokenStatus token = .valid user →
      DocStep settings state (.logout token) .done
        { state with tokens := state.tokens.insert token .revoked }
  | read {state : DocState} {token : Token} {doc : DocName} :
      MayRead state token doc →
      DocStep settings state (.read token doc) (.content (state.content doc)) state
  | share {state : DocState} {token : Token} {doc : DocName} {user : UserName} :
      MayRead state token doc →
      DocStep settings state (.share token doc user) .done
        { state with readers := state.readers.insert doc (user :: state.readersOf doc) }
  | unshare {state : DocState} {token : Token} {doc : DocName} {user : UserName} :
      MayRead state token doc →
      DocStep settings state (.unshare token doc user) .done
        { state with readers :=
            state.readers.insert doc ((state.readersOf doc).filter (· ≠ user)) }
  | denied {state : DocState} {action : DocAction} :
      DocStep settings state action .denied state

/-- How the state may change without a request. -/
abbrev Environment : Type := (stateBefore : DocState) → (stateAfter : DocState) → Prop

/-- The application, with any procedures. Only requests change its state, unless an environment is
given. -/
abbrev docApp (settings : DocSettings)
    (procedureOf : Request → Procedure DocAction DocResult)
    (environment : Environment := fun _ _ => False) : App where
  State := DocState
  Action := DocAction
  Result := DocResult
  initial := settings.initial
  step := DocStep settings
  procedure := procedureOf
  environment := environment

/-- The action uses the token, or the name and password, that came with the request. -/
def UsesRequestCredentials (settings : DocSettings) (request : Request) : DocAction → Prop
  | .login user password => settings.loginOf request = some (user, password)
  | .logout token => token = settings.tokenOf request
  | .read token _ => token = settings.tokenOf request
  | .share token _ _ => token = settings.tokenOf request
  | .unshare token _ _ => token = settings.tokenOf request

/-! ## What one action does to tokens -/

section step
variable {settings : DocSettings} {before after : DocState}
  {action : DocAction} {result : DocResult}

theorem DocState.tokenStatus_insert (state : DocState) (token token' : Token)
    (status : TokenStatus) :
    ({ state with tokens := state.tokens.insert token status } : DocState).tokenStatus token' =
      if token = token' then status else state.tokenStatus token' := by
  unfold DocState.tokenStatus
  rw [GMap.lookup_insert_eq_iff]
  split <;> rfl

/-- Only a login with the right password makes a token valid. -/
theorem DocStep.valid {token : Token} {user : UserName}
    (step : DocStep settings before action result after)
    (isValid : after.tokenStatus token = .valid user) :
    before.tokenStatus token = .valid user ∨
      ∃ password : Password, settings.passwordOf user = some password ∧
        action = .login user password ∧ result = .issued token := by
  cases step with
  | login right _ =>
    rw [DocState.tokenStatus_insert] at isValid
    split at isValid
    · next ht => cases ht; cases isValid; exact .inr ⟨_, right, rfl, rfl⟩
    · exact .inl isValid
  | logout _ =>
    rw [DocState.tokenStatus_insert] at isValid
    split at isValid
    · cases isValid
    · exact .inl isValid
  | _ => exact .inl isValid

theorem DocStep.revokes {token : Token}
    (step : DocStep settings before (.logout token) .done after) :
    after.tokenStatus token = .revoked := by
  cases step with
  | logout _ => rw [DocState.tokenStatus_insert, ite_eq_left rfl]

/-- A revoked token stays revoked. -/
theorem DocStep.revoked {token : Token} (step : DocStep settings before action result after)
    (h : before.tokenStatus token = .revoked) : after.tokenStatus token = .revoked := by
  cases step with
  | login _ unused =>
    rw [DocState.tokenStatus_insert]
    split
    · next ht => subst ht; rw [unused] at h; cases h
    · exact h
  | logout _ => rw [DocState.tokenStatus_insert]; split <;> trivial
  | _ => exact h

theorem DocStep.read_revoked {token : Token} {doc : DocName}
    (step : DocStep settings before (.read token doc) result after)
    (h : before.tokenStatus token = .revoked) : result = .denied := by
  cases step with
  | read may => obtain ⟨_, valid, _⟩ := may; rw [h] at valid; cases valid
  | denied => rfl

theorem DocStep.read_content {token : Token} {doc : DocName} {bytes : Bytes}
    (step : DocStep settings before (.read token doc) (.content bytes) after) :
    MayRead before token doc ∧ bytes = before.content doc := by
  cases step with
  | read may => exact ⟨may, rfl⟩

end step

/-! ## Theorems, whatever else changes the state

These are what the theorems assume of the changes without a request. An assumption about another
program is to be checked like a specification: no proof looks at that program. -/

/-- No change without a request makes a token valid. -/
def IssuesNoToken (environment : Environment) : Prop :=
  ∀ (stateBefore stateAfter : DocState) (token : Token) (user : UserName),
    environment stateBefore stateAfter →
    stateAfter.tokenStatus token = .valid user → stateBefore.tokenStatus token = .valid user

/-- After a change without a request, the server still knows which tokens it has revoked. It is not
enough that the change makes no token valid: `login` may issue a token that the server has forgotten
again (`forgetting_undoes_logout` in Wandler/Examples/DocsEnvironment.lean). -/
def KeepsLogouts (environment : Environment) : Prop :=
  ∀ (stateBefore stateAfter : DocState) (token : Token),
    environment stateBefore stateAfter →
    stateBefore.tokenStatus token = .revoked → stateAfter.tokenStatus token = .revoked

/-- No change without a request lets a user read a document. -/
def GivesNoPermission (environment : Environment) : Prop :=
  ∀ (stateBefore stateAfter : DocState) (doc : DocName) (user : UserName),
    environment stateBefore stateAfter →
    user ∈ stateAfter.readersOf doc → user ∈ stateBefore.readersOf doc

/-- No change without a request changes a document. -/
def KeepsContents (environment : Environment) : Prop :=
  ∀ (stateBefore stateAfter : DocState) (doc : DocName),
    environment stateBefore stateAfter → stateAfter.content doc = stateBefore.content doc

/-- Authentication: a valid token was valid from the start, or was issued to a login with the
right password. -/
theorem valid_token_was_issued_environment {environment : Environment}
    (issues : IssuesNoToken environment)
    {settings : DocSettings} {procedureOf : Request → Procedure DocAction DocResult}
    {trace : List (TraceItem (docApp settings procedureOf environment))}
    {state : DocState} {pending : (docApp settings procedureOf environment).Pending}
    (run : (docApp settings procedureOf environment).Run trace state pending)
    (token : Token) (user : UserName) (isValid : state.tokenStatus token = .valid user) :
    settings.initial.tokenStatus token = .valid user ∨
    ∃ (requestId : ReqId) (password : Password) (stateBefore : DocState),
      settings.passwordOf user = some password ∧
      .action requestId (.login user password) (.issued token) stateBefore ∈ trace := by
  induction trace using snocInduction generalizing state pending with
  | nil =>
    generalize hU : ([] : List (TraceItem (docApp settings procedureOf environment))) = U at run
    cases run with
    | start => exact .inl isValid
    | _ => simp at hU
  | snoc trace item ih =>
    obtain ⟨before, _, run, moves⟩ := run.snoc
    have old (h : DocState.tokenStatus before token = .valid user) :
        settings.initial.tokenStatus token = .valid user ∨ ∃ requestId password stateBefore,
          settings.passwordOf user = some password ∧
          .action requestId (.login user password) (.issued token) stateBefore ∈ trace ++ [item] :=
      (ih run h).imp id fun ⟨i, p, s, right, h⟩ => ⟨i, p, s, right, List.mem_append_left _ h⟩
    cases item with
    | http _ => cases moves; exact old isValid
    | action i a x _ =>
      obtain ⟨rfl, step⟩ := moves
      rcases DocStep.valid step isValid with h | ⟨p, right, rfl, rfl⟩
      · exact old h
      · exact .inr ⟨i, p, _, right, List.mem_append_right _ (List.mem_singleton.2 rfl)⟩
    | environment _ _ =>
      obtain ⟨rfl, rfl, change⟩ := moves
      exact old (issues _ _ _ _ change isValid)

/-- Authorization: a read that succeeded had the permission at that moment, and got the content that
the document had at that moment. It holds whatever else changes the state. -/
theorem read_authorized_environment {environment : Environment}
    {settings : DocSettings} {procedureOf : Request → Procedure DocAction DocResult}
    {earlier later : List (TraceItem (docApp settings procedureOf environment))}
    {finalState : DocState} {pending : (docApp settings procedureOf environment).Pending}
    {requestId : ReqId} {token : Token} {doc : DocName} {bytes : Bytes}
    {stateBefore : DocState}
    (run : (docApp settings procedureOf environment).Run
      (earlier ++ .action requestId (.read token doc) (.content bytes) stateBefore :: later)
      finalState pending) :
    MayRead stateBefore token doc ∧ bytes = stateBefore.content doc := by
  obtain ⟨_, _, _, _, _, step⟩ := run.at_action
  exact DocStep.read_content step

/-- Revocation: after a logout, a read with the same token is denied, whatever happens between
them. -/
theorem no_read_after_logout_environment {environment : Environment}
    (keeps : KeepsLogouts environment)
    {settings : DocSettings} {procedureOf : Request → Procedure DocAction DocResult}
    {beforeLogout between later : List (TraceItem (docApp settings procedureOf environment))}
    {finalState : DocState} {pending : (docApp settings procedureOf environment).Pending}
    {logoutId readId : ReqId} {token : Token}
    {doc : DocName} {result : DocResult} {stateAtLogout stateAtRead : DocState}
    (run : (docApp settings procedureOf environment).Run
      (beforeLogout ++ .action logoutId (.logout token) .done stateAtLogout :: between ++
        .action readId (.read token doc) result stateAtRead :: later)
      finalState pending) :
    result = .denied := by
  obtain ⟨_, _, _, run, _, step⟩ := run.at_action
  refine DocStep.read_revoked step ?_
  rw [List.append_cons beforeLogout] at run
  refine run.stable (fun state : DocState => state.tokenStatus token = .revoked)
    (fun _ _ _ _ step => DocStep.revoked step) (fun _ _ run => ?_) fun _ _ => keeps _ _ _
  obtain ⟨_, _, _, -, step⟩ := run.snoc
  exact DocStep.revokes step

/-- Revocation, as the user sees it: once the response to the logout has left, a request that
arrives later cannot read with the token. -/
theorem no_read_after_logout_response_environment {environment : Environment}
    (keeps : KeepsLogouts environment)
    {settings : DocSettings} {procedureOf : Request → Procedure DocAction DocResult}
    {beforeResponse between afterArrival later :
      List (TraceItem (docApp settings procedureOf environment))}
    {trace : List (TraceItem (docApp settings procedureOf environment))}
    {finalState : DocState} {pending : (docApp settings procedureOf environment).Pending}
    (run : (docApp settings procedureOf environment).Run trace finalState pending)
    (wf : Wf (httpEvents trace))
    {logoutId readId : ReqId} {readRequest : Request} {response : Response} {token : Token}
    {doc : DocName} {result : DocResult} {stateAtLogout stateAtRead : DocState}
    (order : trace = beforeResponse ++ .http (.resp logoutId response) :: between ++
      .http (.req readId readRequest) :: afterArrival ++
      .action readId (.read token doc) result stateAtRead :: later)
    (loggedOut : .action logoutId (.logout token) .done stateAtLogout ∈ trace) :
    result = .denied := by
  subst order
  simp only [List.append_assoc, List.cons_append] at run wf loggedOut
  have inBefore : .action logoutId (.logout token) .done stateAtLogout ∈ beforeResponse := by
    rcases List.mem_append.1 loggedOut with h | h
    · exact h
    · rcases List.mem_cons.1 h with h | h
      · cases h
      · exact absurd h (run.no_action_after_response wf _ _ _)
  obtain ⟨before, rest, rfl⟩ := List.append_of_mem inBefore
  exact no_read_after_logout_environment keeps (beforeLogout := before) (logoutId := logoutId)
    (later := later) (between := rest ++ .http (.resp logoutId response) :: between ++
      .http (.req readId readRequest) :: afterArrival) (by simpa using run)

/-! ## Theorems, when only requests change the state -/

/-- Authentication: a valid token was valid from the start, or was issued to a login with the
right password. -/
theorem valid_token_was_issued
    {settings : DocSettings} {procedureOf : Request → Procedure DocAction DocResult}
    {trace : List (TraceItem (docApp settings procedureOf))}
    {state : DocState} {pending : (docApp settings procedureOf).Pending}
    (run : (docApp settings procedureOf).Run trace state pending)
    (token : Token) (user : UserName) (isValid : state.tokenStatus token = .valid user) :
    settings.initial.tokenStatus token = .valid user ∨
    ∃ (requestId : ReqId) (password : Password) (stateBefore : DocState),
      settings.passwordOf user = some password ∧
      .action requestId (.login user password) (.issued token) stateBefore ∈ trace :=
  valid_token_was_issued_environment (fun _ _ _ _ change => change.elim) run token user isValid

/-- Authorization: a read that succeeded had the permission at that moment, and got the content that
the document had at that moment. -/
theorem read_authorized
    {settings : DocSettings} {procedureOf : Request → Procedure DocAction DocResult}
    {earlier later : List (TraceItem (docApp settings procedureOf))}
    {finalState : DocState} {pending : (docApp settings procedureOf).Pending}
    {requestId : ReqId} {token : Token} {doc : DocName} {bytes : Bytes}
    {stateBefore : DocState}
    (run : (docApp settings procedureOf).Run
      (earlier ++ .action requestId (.read token doc) (.content bytes) stateBefore :: later)
      finalState pending) :
    MayRead stateBefore token doc ∧ bytes = stateBefore.content doc :=
  read_authorized_environment run

/-- Revocation: after a logout, a read with the same token is denied, whatever happens between
them. -/
theorem no_read_after_logout
    {settings : DocSettings} {procedureOf : Request → Procedure DocAction DocResult}
    {beforeLogout between later : List (TraceItem (docApp settings procedureOf))}
    {finalState : DocState} {pending : (docApp settings procedureOf).Pending}
    {logoutId readId : ReqId} {token : Token}
    {doc : DocName} {result : DocResult} {stateAtLogout stateAtRead : DocState}
    (run : (docApp settings procedureOf).Run
      (beforeLogout ++ .action logoutId (.logout token) .done stateAtLogout :: between ++
        .action readId (.read token doc) result stateAtRead :: later)
      finalState pending) :
    result = .denied :=
  no_read_after_logout_environment (fun _ _ _ change => change.elim) run

/-- Revocation, as the user sees it: once the response to the logout has left, a request that
arrives later cannot read with the token. -/
theorem no_read_after_logout_response
    {settings : DocSettings} {procedureOf : Request → Procedure DocAction DocResult}
    {beforeResponse between afterArrival later : List (TraceItem (docApp settings procedureOf))}
    {trace : List (TraceItem (docApp settings procedureOf))}
    {finalState : DocState} {pending : (docApp settings procedureOf).Pending}
    (run : (docApp settings procedureOf).Run trace finalState pending)
    (wf : Wf (httpEvents trace))
    {logoutId readId : ReqId} {readRequest : Request} {response : Response} {token : Token}
    {doc : DocName} {result : DocResult} {stateAtLogout stateAtRead : DocState}
    (order : trace = beforeResponse ++ .http (.resp logoutId response) :: between ++
      .http (.req readId readRequest) :: afterArrival ++
      .action readId (.read token doc) result stateAtRead :: later)
    (loggedOut : .action logoutId (.logout token) .done stateAtLogout ∈ trace) :
    result = .denied :=
  no_read_after_logout_response_environment (fun _ _ _ change => change.elim) run wf order
    loggedOut

/-- A way out: the model lets `login` issue any unused token, even one that is the content of
somebody's document. That tokens do not depend on secrets is not in the model. -/
theorem login_may_return_content {settings : DocSettings} (state : DocState) (user : UserName)
    {password : Password} (right : settings.passwordOf user = some password)
    (secretDoc : DocName) (isUnused : state.tokenStatus (state.content secretDoc) = .unused) :
    ∃ stateAfter : DocState,
      DocStep settings state (.login user password) (.issued (state.content secretDoc)) stateAfter :=
  ⟨_, .login right isUnused⟩

/-! ## The procedures

`docProcedure` is what `ServeHTTP` in examples/docs/docs.go does with a request. Every request that
gets to act performs one action. -/

/-- A login is a `POST` to `/login/{user}` with the password as the body. -/
def loginOf (request : Request) : Option (UserName × Password) :=
  match request.pathSegments with
  | some [first, user] =>
    if request.method = ascii "POST" ∧ first = ascii "login" ∧ user ≠ [] then some (user, request.body)
    else none
  | _ => none

def tokenOf (request : Request) : Token := request.cookie (ascii "token")

def forbidden : Response := { status := 403, body := ascii "Forbidden\n" }

def readProcedure (token : Token) (doc : DocName) : Procedure DocAction DocResult :=
  .perform (.read token doc) fun
    | .content bytes => .respond { status := 200, body := bytes }
    | _ => .respond forbidden

def logoutProcedure (token : Token) : Procedure DocAction DocResult :=
  .perform (.logout token) fun
    | .done => .respond { status := 200, body := ascii "Logged out\n" }
    | _ => .respond forbidden

def loggedIn (token : Token) : Response :=
  { status := 200
    fields := [⟨ascii "set-cookie", ascii "token=" ++ token ++
      ascii "; Path=/; HttpOnly; SameSite=Strict"⟩]
    body := ascii "Logged in\n" }

def loginProcedure (user : UserName) (password : Password) : Procedure DocAction DocResult :=
  .perform (.login user password) fun
    | .issued token => .respond (loggedIn token)
    | _ => .respond forbidden

def shareProcedure (token : Token) (doc : DocName) (user : UserName) :
    Procedure DocAction DocResult :=
  .perform (.share token doc user) fun
    | .done => .respond { status := 200, body := ascii "Shared\n" }
    | _ => .respond forbidden

def unshareProcedure (token : Token) (doc : DocName) (user : UserName) :
    Procedure DocAction DocResult :=
  .perform (.unshare token doc user) fun
    | .done => .respond { status := 200, body := ascii "Unshared\n" }
    | _ => .respond forbidden

def badName : Response := { status := 400, body := ascii "Bad user name\n" }

/-- What a `share` of the user that the body names does. It is the only request whose text is kept as a key, so the text
has to be a name (`IsName`): 1 to 64 letters, digits, `-` and `_`. -/
def shareNamedProcedure (token : Token) (doc : DocName) (user : UserName) :
    Procedure DocAction DocResult :=
  if IsName user then shareProcedure token doc user else .respond badName

/-- A request without a token does nothing. -/
def withToken (request : Request) (procedure : Token → Procedure DocAction DocResult) :
    Procedure DocAction DocResult :=
  if tokenOf request = [] then .respond forbidden else procedure (tokenOf request)

/-- The routes that `New` in examples/docs/docs.go adds, and what each does. -/
def docRoutes : List (Route (RouteProcedure DocAction DocResult)) :=
  [ { method := ascii "POST"
      pattern := [.constant (ascii "login"), .named (ascii "user")]
      handler := fun request values =>
        loginProcedure (segmentOf values (ascii "user")) request.body },
    { method := ascii "POST"
      pattern := [.constant (ascii "logout")]
      handler := fun request _ => withToken request logoutProcedure },
    { method := ascii "GET"
      pattern := [.constant (ascii "docs"), .named (ascii "doc")]
      handler := fun request values => withToken request fun token =>
        readProcedure token (segmentOf values (ascii "doc")) },
    { method := ascii "POST"
      pattern := [.constant (ascii "share"), .named (ascii "doc")]
      handler := fun request values => withToken request fun token =>
        shareNamedProcedure token (segmentOf values (ascii "doc")) request.body },
    { method := ascii "POST"
      pattern := [.constant (ascii "unshare"), .named (ascii "doc")]
      handler := fun request values => withToken request fun token =>
        unshareProcedure token (segmentOf values (ascii "doc")) request.body } ]

def docProcedure : Request → Procedure DocAction DocResult := routedProcedure docRoutes

/-- The cases of what a request does, with the segments of its path. -/
inductive DocRequest (request : Request) : Procedure DocAction DocResult → Prop
  | login {user : UserName} : request.method = ascii "POST" →
      request.pathSegments = some [ascii "login", user] → user ≠ [] →
      DocRequest request (loginProcedure user request.body)
  | logout : request.method = ascii "POST" → request.pathSegments = some [ascii "logout"] →
      DocRequest request (withToken request logoutProcedure)
  | read {doc : DocName} : request.method = ascii "GET" →
      request.pathSegments = some [ascii "docs", doc] →
      DocRequest request (withToken request (readProcedure · doc))
  | share {doc : DocName} : request.method = ascii "POST" →
      request.pathSegments = some [ascii "share", doc] →
      DocRequest request (withToken request (shareNamedProcedure · doc request.body))
  | unshare {doc : DocName} : request.method = ascii "POST" →
      request.pathSegments = some [ascii "unshare", doc] →
      DocRequest request (withToken request (unshareProcedure · doc request.body))
  | none {response : Response} : IsMuxResponse response → DocRequest request (.respond response)

theorem docProcedure_cases (request : Request) : DocRequest request (docProcedure request) := by
  unfold docProcedure
  rcases routedProcedure_cases docRoutes request with
    ⟨route, mem, values, ⟨method, segments, path, hmatch, rfl⟩, does⟩ | ⟨response, own, does⟩
  · rw [does]
    simp only [docRoutes, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    · obtain ⟨user, rfl, nonempty, value⟩ := Pattern.matches_constant_named hmatch
      dsimp only; rw [value]
      exact .login method path nonempty
    · obtain rfl := Pattern.matches_constant hmatch
      exact .logout method path
    all_goals
      obtain ⟨doc, rfl, -, value⟩ := Pattern.matches_constant_named hmatch
      dsimp only; rw [value]
    · exact .read method path
    · exact .share method path
    · exact .unshare method path
  · rw [does]; exact .none own

theorem readProcedure_uses (settings : DocSettings) (request : Request) (doc : DocName) :
    (readProcedure (settings.tokenOf request) doc).AllActions
      (UsesRequestCredentials settings request) :=
  ⟨rfl, fun result => by cases result <;> trivial⟩

theorem logoutProcedure_uses (settings : DocSettings) (request : Request) :
    (logoutProcedure (settings.tokenOf request)).AllActions
      (UsesRequestCredentials settings request) :=
  ⟨rfl, fun result => by cases result <;> trivial⟩

/-- Whatever a request does, it does with the credentials that came with it. -/
theorem docProcedure_uses (settings : DocSettings) (request : Request)
    (login : settings.loginOf = loginOf) (token : settings.tokenOf = tokenOf) :
    (docProcedure request).AllActions (UsesRequestCredentials settings request) := by
  have one {action : DocAction} {next : DocResult → Procedure DocAction DocResult}
      (uses : UsesRequestCredentials settings request action)
      (last : ∀ result, ∃ response, next result = .respond response) :
      (Procedure.perform action next).AllActions (UsesRequestCredentials settings request) :=
    ⟨uses, fun result => by obtain ⟨_, h⟩ := last result; rw [h]; trivial⟩
  have token : tokenOf request = settings.tokenOf request := by rw [token]
  have cases := docProcedure_cases request
  generalize docProcedure request = procedure at cases ⊢
  cases cases with
  | login post path nonempty =>
    refine one ((congrFun login request).trans ?_) fun result => by cases result <;> exact ⟨_, rfl⟩
    rw [loginOf, path]
    exact ite_eq_left ⟨post, rfl, nonempty⟩
  | none _ => trivial
  | share _ _ =>
    unfold withToken shareNamedProcedure
    split
    · trivial
    split
    · exact one token fun result => by cases result <;> exact ⟨_, rfl⟩
    · trivial
  | _ =>
    unfold withToken
    split
    · trivial
    · exact one token fun result => by cases result <;> exact ⟨_, rfl⟩

/-! ## A run

It has a logout between a read and its response, and a second read after it. It shows that the
model can move, and what the theorems do not say: the document leaves after the logout. -/

section run
variable (settings : DocSettings) (procedureOf : Request → Procedure DocAction DocResult)
  (token : Token) (alice : UserName) (plan : DocName)
  (readRequest logoutRequest : Request) (readId logoutId lateId : ReqId)

def exampleTrace : List (TraceItem (docApp settings procedureOf)) :=
  [ .http (.req readId readRequest),
    .http (.req logoutId logoutRequest),
    .action readId (.read token plan) (.content (settings.initial.content plan)) settings.initial,
    .action logoutId (.logout token) .done settings.initial,
    .http (.resp logoutId { status := 200, body := ascii "Logged out\n" }),
    .http (.resp readId { status := 200, body := settings.initial.content plan }),
    .http (.req lateId readRequest),
    .action lateId (.read token plan) .denied
      { settings.initial with tokens := settings.initial.tokens.insert token .revoked },
    .http (.resp lateId forbidden) ]

theorem exampleTrace_runs
    (isValid : settings.initial.tokenStatus token = .valid alice)
    (isReader : alice ∈ settings.initial.readersOf plan)
    (reads : procedureOf readRequest = readProcedure token plan)
    (logsOut : procedureOf logoutRequest = logoutProcedure token)
    (differ : readId ≠ logoutId) :
    ∃ (state : DocState) (pending : (docApp settings procedureOf).Pending),
      (docApp settings procedureOf).Run
        (exampleTrace settings procedureOf token plan readRequest logoutRequest
          readId logoutId lateId) state pending := by
  have reads : (docApp settings procedureOf).procedure readRequest = _ := reads
  have logsOut : (docApp settings procedureOf).procedure logoutRequest = _ := logsOut
  have r0 := App.Run.start (A := docApp settings procedureOf)
  have r1 := App.Run.requestArrives readId readRequest r0
  have r2 := App.Run.requestArrives logoutId logoutRequest r1
  rw [reads, logsOut] at r2
  have r3 := r2.actionHappens (requestId := readId)
    (by simp only [App.Pending.set, differ, reduceIte]; rfl)
    (DocStep.read ⟨alice, isValid, isReader⟩)
  have r4 := r3.actionHappens (requestId := logoutId)
    (by simp only [App.Pending.set, differ.symm, reduceIte]; rfl) (DocStep.logout isValid)
  have r5 := r4.responseLeaves (requestId := logoutId)
    (by simp only [App.Pending.set, reduceIte]; rfl)
  have r6 := r5.responseLeaves (requestId := readId)
    (by simp only [App.Pending.set, differ, reduceIte]; rfl)
  have r7 := App.Run.requestArrives lateId readRequest r6
  rw [reads] at r7
  have r8 := r7.actionHappens (requestId := lateId)
    (by simp only [App.Pending.set, reduceIte]; rfl) DocStep.denied
  exact ⟨_, _, r8.responseLeaves (requestId := lateId)
    (by simp only [App.Pending.set, reduceIte])⟩

end run

end Wandler.Docs
