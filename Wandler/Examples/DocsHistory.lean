/-
What a client can see of the document app: theorems about the HTTP histories that the model
produces. They do not mention actions or states. As in `Docs.lean`, those named `_environment` are
for an application whose state other things change too.
-/
module

public import Wandler.Examples.Docs

@[expose] public section

noncomputable section

namespace Wandler.Docs

open Perennial

/-! ## What a response says of the actions behind it -/

section responses
variable {possible : DocAction → DocResult → Prop} {request : Request} {response : Response}

/-- The bodies that do not come from a document. -/
def fixedBodies : List Bytes :=
  [ascii "Forbidden\n", ascii "Logged in\n", ascii "Logged out\n", ascii "Shared\n",
    ascii "Unshared\n", ascii "Bad user name\n", ascii "Bad Request\n", ascii "Not Found\n",
    ascii "Method Not Allowed\n"]

theorem muxResponse_fixed (own : IsMuxResponse response) :
    response.status ≠ 200 ∧ response.body ∈ fixedBodies := by
  simp only [IsMuxResponse, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at own
  rcases own with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h'] <;> decide

/-- A procedure with one action gives its response to the result of the action. -/
theorem reaches_one {action : DocAction} {next : DocResult → Procedure DocAction DocResult}
    (reaches : (Procedure.perform action next).Reaches possible response)
    (last : ∀ result, ∃ response, next result = .respond response) :
    ∃ result, possible action result ∧ next result = .respond response := by
  rcases Procedure.Follows.head reaches with h | ⟨result, hp, h⟩
  · cases h
  · obtain ⟨r, hr⟩ := last result
    rw [hr] at h
    exact ⟨result, hp, hr.trans (Procedure.Follows.of_respond h).symm⟩

theorem readProcedure_reaches {token : Token} {doc : DocName}
    (reaches : (readProcedure token doc).Reaches possible response) :
    response = forbidden ∨ ∃ bytes, possible (.read token doc) (.content bytes) ∧
      response = { status := 200, body := bytes } := by
  obtain ⟨result, hp, h⟩ := reaches_one reaches fun result => by cases result <;> exact ⟨_, rfl⟩
  cases result <;> cases h
  case content bytes => exact .inr ⟨bytes, hp, rfl⟩
  all_goals exact .inl rfl

/-- A body is one of the fixed ones, or the content of a document that the request read. -/
theorem body_explained (reaches : (docProcedure request).Reaches possible response) :
    response.body ∈ fixedBodies ∨ ∃ doc bytes,
      possible (.read (tokenOf request) doc) (.content bytes) ∧ response.body = bytes := by
  have fixed {action : DocAction} {next : DocResult → Procedure DocAction DocResult}
      (reaches : (Procedure.perform action next).Reaches possible response)
      (last : ∀ result, ∃ response, next result = .respond response ∧
        response.body ∈ fixedBodies) : response.body ∈ fixedBodies := by
    obtain ⟨result, -, h⟩ := reaches_one reaches fun result => (last result).imp fun _ => And.left
    obtain ⟨r, hr, hb⟩ := last result
    rw [hr] at h; cases h; exact hb
  have refused (h : response = forbidden) : response.body ∈ fixedBodies := by
    rw [h]; simp [fixedBodies, forbidden]
  have cases := docProcedure_cases request
  generalize docProcedure request = procedure at cases reaches
  cases cases with
  | none own => cases Procedure.Follows.of_respond reaches; exact .inl (muxResponse_fixed own).2
  | login _ _ _ =>
    refine .inl (fixed reaches fun result => ?_)
    cases result <;> exact ⟨_, rfl, by simp [fixedBodies, forbidden, loggedIn]⟩
  | read _ _ =>
    unfold withToken at reaches
    split at reaches
    · cases Procedure.Follows.of_respond reaches; exact .inl (refused rfl)
    rcases readProcedure_reaches reaches with h | ⟨bytes, hp, rfl⟩
    · exact .inl (refused h)
    · exact .inr ⟨_, _, hp, rfl⟩
  | share _ _ =>
    unfold withToken shareNamedProcedure at reaches
    split at reaches
    · cases Procedure.Follows.of_respond reaches; exact .inl (refused rfl)
    split at reaches
    · refine .inl (fixed reaches fun result => ?_)
      cases result <;> exact ⟨_, rfl, by simp [fixedBodies, forbidden]⟩
    · cases Procedure.Follows.of_respond reaches
      exact .inl (by simp [fixedBodies, badName])
  | _ =>
    unfold withToken at reaches
    split at reaches
    · cases Procedure.Follows.of_respond reaches; exact .inl (refused rfl)
    refine .inl (fixed reaches fun result => ?_)
    cases result <;> exact ⟨_, rfl, by simp [fixedBodies, forbidden]⟩

theorem loginOf_some {user : UserName} {password : Password}
    (h : loginOf request = some (user, password)) : request.method = ascii "POST" ∧
      request.pathSegments = some [ascii "login", user] ∧ request.body = password := by
  unfold loginOf at h
  split at h
  · next path =>
    split at h
    · next asks => cases h; obtain ⟨post, rfl, -⟩ := asks; exact ⟨post, path, rfl⟩
    · cases h
  · cases h

/-- A GET request that succeeded read a document. -/
theorem get_explained (get : request.method = ascii "GET")
    (reaches : (docProcedure request).Reaches possible response) (ok : response.status = 200) :
    ∃ doc bytes, possible (.read (tokenOf request) doc) (.content bytes) := by
  have cases := docProcedure_cases request
  generalize docProcedure request = procedure at cases reaches
  cases cases with
  | none own => cases Procedure.Follows.of_respond reaches; exact absurd ok (muxResponse_fixed own).1
  | read _ _ =>
    unfold withToken at reaches
    split at reaches
    · cases Procedure.Follows.of_respond reaches; cases ok
    rcases readProcedure_reaches reaches with rfl | ⟨bytes, hp, rfl⟩
    · cases ok
    · exact ⟨_, _, hp⟩
  | login post _ _ | logout post _ | share post _ | unshare post _ =>
    exact absurd (get.symm.trans post) (by decide)

/-- A logout request that succeeded revoked its token. -/
theorem logout_explained (path : request.pathSegments = some [ascii "logout"])
    (reaches : (docProcedure request).Reaches possible response) (ok : response.status = 200) :
    possible (.logout (tokenOf request)) .done := by
  have cases := docProcedure_cases request
  generalize docProcedure request = procedure at cases reaches
  cases cases with
  | none own => cases Procedure.Follows.of_respond reaches; exact absurd ok (muxResponse_fixed own).1
  | logout _ _ =>
    unfold withToken at reaches
    split at reaches
    · cases Procedure.Follows.of_respond reaches; cases ok
    obtain ⟨result, hp, h⟩ := reaches_one reaches fun result => by cases result <;> exact ⟨_, rfl⟩
    cases result <;> cases h <;> first | exact hp | cases ok
  | login _ path' _ | read _ path' | share _ path' | unshare _ path' =>
    rw [path] at path'; simp at path'

end responses

/-! ## Who has seen a document -/

section runs
variable {settings : DocSettings} {environment : Environment}

/-- A user who could read `doc` from the start has logged in. -/
def ReaderLoggedIn (settings : DocSettings) (doc : DocName)
    (trace : List (TraceItem (docApp settings docProcedure environment))) : Prop :=
  ∃ (requestId : ReqId) (user : UserName) (password : Password) (result : DocResult)
    (stateBefore : DocState),
    user ∈ settings.initial.readersOf doc ∧ settings.passwordOf user = some password ∧
    .action requestId (.login user password) result stateBefore ∈ trace

/-- What holds until then: nobody has got a permission for `doc`, and no reader has a token. -/
structure Closed (settings : DocSettings) (doc : DocName) (state : DocState) : Prop where
  readers : ∀ user ∈ state.readersOf doc, user ∈ settings.initial.readersOf doc
  tokens : ∀ token user, state.tokenStatus token = .valid user →
    user ∉ settings.initial.readersOf doc

theorem Closed.not_mayRead {doc : DocName} {state : DocState} (closed : Closed settings doc state)
    (token : Token) : ¬ MayRead state token doc :=
  fun ⟨user, valid, reader⟩ => closed.tokens token user valid (closed.readers user reader)

theorem DocState.readersOf_insert (state : DocState) (doc doc' : DocName) (users : List UserName) :
    ({ state with readers := state.readers.insert doc users } : DocState).readersOf doc' =
      if doc = doc' then users else state.readersOf doc' := by
  unfold DocState.readersOf
  rw [GMap.lookup_insert_eq_iff]
  split <;> rfl

theorem Closed.step {doc : DocName} {before after : DocState} {action : DocAction}
    {result : DocResult} (closed : Closed settings doc before)
    (step : DocStep settings before action result after) :
    Closed settings doc after ∨ ∃ user password, user ∈ settings.initial.readersOf doc ∧
      settings.passwordOf user = some password ∧ action = .login user password := by
  have tokens : (∀ token user, after.tokenStatus token = .valid user →
        user ∉ settings.initial.readersOf doc) ∨ ∃ user password,
      user ∈ settings.initial.readersOf doc ∧ settings.passwordOf user = some password ∧
        action = .login user password := by
    by_cases h : ∃ user password, user ∈ settings.initial.readersOf doc ∧
        settings.passwordOf user = some password ∧ action = .login user password
    · exact .inr h
    refine .inl fun token user valid reader => ?_
    rcases step.valid valid with old | ⟨password, right, rfl, -⟩
    · exact closed.tokens _ _ old reader
    · exact h ⟨user, password, reader, right, rfl⟩
  refine tokens.imp (fun tokens => ⟨fun user reader => ?_, tokens⟩) id
  cases step with
  | share may =>
    rw [DocState.readersOf_insert] at reader
    split at reader
    · next h => subst h; exact absurd may (closed.not_mayRead _)
    · exact closed.readers user reader
  | unshare may =>
    rw [DocState.readersOf_insert] at reader
    split at reader
    · next h => subst h; exact absurd may (closed.not_mayRead _)
    · exact closed.readers user reader
  | _ => exact closed.readers user reader

theorem Closed.environmentActs {doc : DocName} {before after : DocState}
    (issues : IssuesNoToken environment) (gives : GivesNoPermission environment)
    (closed : Closed settings doc before) (change : environment before after) :
    Closed settings doc after where
  readers user reader := closed.readers user (gives _ _ _ _ change reader)
  tokens token user valid := closed.tokens token user (issues _ _ _ _ change valid)

theorem closed_or_loggedIn_environment (issues : IssuesNoToken environment)
    (gives : GivesNoPermission environment) (noTokens : ∀ token user,
      settings.initial.tokenStatus token ≠ .valid user) (doc : DocName)
    {trace : List (TraceItem (docApp settings docProcedure environment))} {state : DocState}
    {pending : (docApp settings docProcedure environment).Pending}
    (run : (docApp settings docProcedure environment).Run trace state pending) :
    Closed settings doc state ∨ ReaderLoggedIn settings doc trace := by
  induction trace using snocInduction generalizing state pending with
  | nil =>
    generalize hU : ([] : List (TraceItem (docApp settings docProcedure environment))) = U at run
    cases run with
    | start => exact .inl ⟨fun _ h => h, fun token user h => absurd h (noTokens token user)⟩
    | _ => simp at hU
  | snoc trace item ih =>
    obtain ⟨before, _, run, moves⟩ := run.snoc
    rcases ih run with closed | ⟨i, u, p, x, s, reader, right, h⟩
    · cases item with
      | http _ => cases moves; exact .inl closed
      | action i a x _ =>
        obtain ⟨rfl, step⟩ := moves
        refine (closed.step step).imp id fun ⟨u, p, reader, right, h⟩ => ?_
        subst h
        exact ⟨i, u, p, x, _, reader, right, List.mem_append_right _ (List.mem_singleton.2 rfl)⟩
      | environment _ _ =>
        obtain ⟨rfl, rfl, change⟩ := moves
        exact .inl (closed.environmentActs issues gives change)
    · exact .inr ⟨i, u, p, x, s, reader, right, List.mem_append_left _ h⟩

theorem closed_or_loggedIn (noTokens : ∀ token user,
      settings.initial.tokenStatus token ≠ .valid user) (doc : DocName)
    {trace : List (TraceItem (docApp settings docProcedure))} {state : DocState}
    {pending : (docApp settings docProcedure).Pending}
    (run : (docApp settings docProcedure).Run trace state pending) :
    Closed settings doc state ∨ ReaderLoggedIn settings doc trace :=
  closed_or_loggedIn_environment (fun _ _ _ _ change => change.elim)
    (fun _ _ _ _ change => change.elim) noTokens doc run

theorem content_initial_environment (keeps : KeepsContents environment)
    {trace : List (TraceItem (docApp settings docProcedure environment))}
    {state : DocState} {pending : (docApp settings docProcedure environment).Pending}
    (run : (docApp settings docProcedure environment).Run trace state pending) (doc : DocName) :
    state.content doc = settings.initial.content doc := by
  refine App.Run.stable (trace := []) (fun state : DocState =>
    state.content doc = settings.initial.content doc) (fun _ _ _ _ step h => ?_)
    (fun _ _ run => ?_) run fun _ _ change h => (keeps _ _ doc change).trans h
  · cases step <;> exact h
  · generalize hU : ([] : List (TraceItem (docApp settings docProcedure environment))) = U at run
    cases run with
    | start => rfl
    | _ => simp at hU

theorem content_initial {trace : List (TraceItem (docApp settings docProcedure))}
    {state : DocState} {pending : (docApp settings docProcedure).Pending}
    (run : (docApp settings docProcedure).Run trace state pending) (doc : DocName) :
    state.content doc = settings.initial.content doc :=
  content_initial_environment (fun _ _ _ change => change.elim) run doc

/-- Before the content of a document leaves, one who could read it from the start logs in with the
right password. -/
theorem document_needs_login_environment (issues : IssuesNoToken environment)
    (gives : GivesNoPermission environment) (keeps : KeepsContents environment)
    (login : settings.loginOf = loginOf) (token : settings.tokenOf = tokenOf)
    (noTokens : ∀ token user, settings.initial.tokenStatus token ≠ .valid user)
    {before after : List Event} {requestId : ReqId} {response : Response}
    (produces : (docApp settings docProcedure environment).Produces
      (before ++ .resp requestId response :: after))
    (notFixed : response.body ∉ fixedBodies) (notRefused : ∀ why, response ≠ .refusal why) :
    ∃ doc, response.body = settings.initial.content doc ∧
      ∃ (loginId : ReqId) (loginRequest : Request) (user : UserName) (password : Password),
        user ∈ settings.initial.readersOf doc ∧ settings.passwordOf user = some password ∧
        .req loginId loginRequest ∈ before ∧ loginOf loginRequest = some (user, password) := by
  obtain ⟨trace, state, pending, run, order⟩ := produces
  obtain ⟨earlier, later, rfl, rfl, -⟩ := httpEvents_split order
  rw [List.append_cons] at run
  obtain ⟨_, _, run⟩ := run.prefix
  rcases run.response_explained requestId response
      (mem_httpEvents.2 (List.mem_append_right _ (List.mem_singleton.2 rfl))) with
    ⟨why, -, refused⟩ | ⟨request, -, reaches⟩
  · exact absurd refused (notRefused why)
  rcases body_explained reaches with fixed | ⟨doc, bytes, ⟨stateAtRead, read⟩, shown⟩
  · exact absurd fixed notFixed
  have read : .action requestId (.read (tokenOf request) doc) (.content bytes) stateAtRead
      ∈ earlier := by simpa using read
  obtain ⟨_, _, run⟩ := run.prefix
  obtain ⟨beforeRead, afterRead, rfl⟩ := List.append_of_mem read
  obtain ⟨_, _, _, runBefore, -, step⟩ := run.at_action
  obtain ⟨may, rfl⟩ := DocStep.read_content step
  refine ⟨doc, shown.trans (content_initial_environment keeps runBefore doc), ?_⟩
  rcases closed_or_loggedIn_environment issues gives noTokens doc runBefore with
    closed | ⟨i, user, password, _, _, reader, right, h⟩
  · exact absurd may (closed.not_mayRead _)
  obtain ⟨loginRequest, arrived, uses⟩ := runBefore.action_allowed
    (fun request => docProcedure_uses settings request login token) h
  refine ⟨i, loginRequest, user, password, reader, right, ?_, login ▸ uses⟩
  rw [httpEvents_append]
  exact List.mem_append_left _ arrived

/-- Before the content of a document leaves, one who could read it from the start logs in with the
right password. -/
theorem document_needs_login (login : settings.loginOf = loginOf) (token : settings.tokenOf = tokenOf)
    (noTokens : ∀ token user, settings.initial.tokenStatus token ≠ .valid user)
    {before after : List Event} {requestId : ReqId} {response : Response}
    (produces : (docApp settings docProcedure).Produces
      (before ++ .resp requestId response :: after))
    (notFixed : response.body ∉ fixedBodies) (notRefused : ∀ why, response ≠ .refusal why) :
    ∃ doc, response.body = settings.initial.content doc ∧
      ∃ (loginId : ReqId) (loginRequest : Request) (user : UserName) (password : Password),
        user ∈ settings.initial.readersOf doc ∧ settings.passwordOf user = some password ∧
        .req loginId loginRequest ∈ before ∧ loginOf loginRequest = some (user, password) :=
  document_needs_login_environment (fun _ _ _ _ change => change.elim)
    (fun _ _ _ _ change => change.elim) (fun _ _ _ change => change.elim)
    login token noTokens produces notFixed notRefused

/-! ## What a logout does -/

/-- Once the response to a logout has left, a GET request that arrives later with the same token does
not succeed. -/
theorem no_get_after_logout_environment (keeps : KeepsLogouts environment)
    {beforeResponse between afterArrival later : List Event}
    {logoutId getId : ReqId} {logout get : Request} {loggedOut response : Response}
    (produces : (docApp settings docProcedure environment).Produces
      (beforeResponse ++ .resp logoutId loggedOut :: (between ++ .req getId get :: (afterArrival ++
        .resp getId response :: later))))
    (wf : Wf (beforeResponse ++ .resp logoutId loggedOut :: (between ++ .req getId get ::
      (afterArrival ++ .resp getId response :: later))))
    (asked : .req logoutId logout ∈ beforeResponse)
    (isLogout : logout.method = ascii "POST" ∧ logout.pathSegments = some [ascii "logout"])
    (succeeded : loggedOut.status = 200)
    (isGet : get.method = ascii "GET") (sameToken : tokenOf get = tokenOf logout) :
    response.status ≠ 200 := by
  intro ok
  obtain ⟨trace, state, pending, run, order⟩ := produces
  rw [← order] at wf
  obtain ⟨t1, rest, rfl, rfl, order'⟩ := httpEvents_split order
  obtain ⟨t2, t3, rfl, -, sent⟩ := httpEvents_split order'
  have inTrace {event : Event} (h : event ∈ httpEvents t1 ∨ event ∈ httpEvents t3) :
      event ∈ httpEvents
        (t1 ++ .http (.resp logoutId loggedOut) :: (t2 ++ .http (.req getId get) :: t3)) := by
    simp only [mem_httpEvents] at h ⊢
    rcases h with h | h <;> simp [h]
  have getArrived : .req getId get ∈ httpEvents
      (t1 ++ .http (.resp logoutId loggedOut) :: (t2 ++ .http (.req getId get) :: t3)) :=
    mem_httpEvents.2 (by simp)
  -- the logout acted
  obtain ⟨_, revoked⟩ : ∃ s, .action logoutId (.logout (tokenOf logout)) .done s ∈
      t1 ++ .http (.resp logoutId loggedOut) :: (t2 ++ .http (.req getId get) :: t3) := by
    rcases run.response_explained logoutId loggedOut (mem_httpEvents.2 (by simp)) with
      ⟨why, bad, -⟩ | ⟨request, arrived, reaches⟩
    · exact absurd bad (not_bad_of_req wf (inTrace (.inl asked)) why)
    · obtain rfl := req_unique wf (inTrace (.inl asked)) arrived
      exact logout_explained isLogout.2 reaches succeeded
  -- the read acted, after its request arrived
  obtain ⟨doc, bytes, stateAtRead, read⟩ : ∃ doc bytes s,
      .action getId (.read (tokenOf get) doc) (.content bytes) s ∈
        t1 ++ .http (.resp logoutId loggedOut) :: (t2 ++ .http (.req getId get) :: t3) := by
    rcases run.response_explained getId response
        (inTrace (.inr (sent ▸ List.mem_append_right _ List.mem_cons_self))) with
      ⟨why, bad, -⟩ | ⟨request, arrived, reaches⟩
    · exact absurd bad (not_bad_of_req wf getArrived why)
    · obtain rfl := req_unique wf getArrived arrived
      exact get_explained isGet reaches ok
  rw [show t1 ++ .http (.resp logoutId loggedOut) :: (t2 ++ .http (.req getId get) :: t3) =
    (t1 ++ .http (.resp logoutId loggedOut) :: t2) ++ .http (.req getId get) :: t3 by simp]
    at run wf read revoked
  have notBefore := run.no_action_before_request wf (.read (tokenOf get) doc) (.content bytes)
    stateAtRead
  have read : .action getId (.read (tokenOf get) doc) (.content bytes) stateAtRead ∈ t3 := by
    rcases List.mem_append.1 read with h | h
    · exact absurd h notBefore
    · rcases List.mem_cons.1 h with h | h
      · cases h
      · exact h
  obtain ⟨t4, t5, rfl⟩ := List.append_of_mem read
  rw [sameToken] at run wf revoked
  have denied := no_read_after_logout_response_environment keeps run wf (later := t5)
    (beforeResponse := t1) (between := t2) (afterArrival := t4)
    (by simp only [List.append_assoc, List.cons_append]; rfl) revoked
  cases denied

/-- Once the response to a logout has left, a GET request that arrives later with the same token does
not succeed. -/
theorem no_get_after_logout
    {beforeResponse between afterArrival later : List Event}
    {logoutId getId : ReqId} {logout get : Request} {loggedOut response : Response}
    (produces : (docApp settings docProcedure).Produces
      (beforeResponse ++ .resp logoutId loggedOut :: (between ++ .req getId get :: (afterArrival ++
        .resp getId response :: later))))
    (wf : Wf (beforeResponse ++ .resp logoutId loggedOut :: (between ++ .req getId get ::
      (afterArrival ++ .resp getId response :: later))))
    (asked : .req logoutId logout ∈ beforeResponse)
    (isLogout : logout.method = ascii "POST" ∧ logout.pathSegments = some [ascii "logout"])
    (succeeded : loggedOut.status = 200)
    (isGet : get.method = ascii "GET") (sameToken : tokenOf get = tokenOf logout) :
    response.status ≠ 200 :=
  no_get_after_logout_environment (fun _ _ _ change => change.elim) produces wf asked isLogout
    succeeded isGet sameToken

end runs

end Wandler.Docs
